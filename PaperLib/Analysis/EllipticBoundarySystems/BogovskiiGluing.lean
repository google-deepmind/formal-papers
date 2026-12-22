/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev

import PaperLib.Analysis.EllipticBoundarySystems.BogovskiiKernel
import PaperLib.Analysis.EllipticBoundarySystems.BogovskiiStar
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.Wkp.Extension
import TauCeti.Analysis.Sobolev.Wkp.Multiplication
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

/-!
# Global Bogovskii Divergence Right-Inverse on Connected Bounded Lipschitz Domains

Glues the local star-shaped Bogovskii operators from `BogovskiiStar` across a finite star-shaped
open cover of a connected bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), using:

1. A finite cover of `closure Ω` by Lipschitz boundary chart cylinders and interior balls whose
   intersections with `Ω` are star-shaped with respect to open balls.
2. Smooth partition-of-unity localization operators `L²(Ω) → L²(W_j ∩ Ω)` and
   `W^{k,2}_0(Ω) → W^{k,2}_0(W_j ∩ Ω)`.
3. A connectedness-graph mass-transfer family of test functions adjusting each localized piece to
   mean zero without altering the global sum on `Ω`.
4. Zero-extension of the local `H¹₀` and `H^{k+1}₀` Bogovskii solutions back to `Ω`.

## Main declarations

* `TauCeti.PDE.exists_bogovskii_boundedLipschitz`: compatible global `L²₀(Ω) →L[ℝ] H¹₀(Ω; ℝ^d)`
  divergence right-inverse with `W^{k,2}_0(Ω) ∩ L²₀(Ω) → H^{k+1}_0(Ω; ℝ^d)` regularity.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Manifold NNReal Real

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Section 1: Finite Star-Shaped Open Cover of a Bounded Lipschitz Domain -/

section StarShapedCover

variable {d : ℕ}

private lemma isStarShapedWrtBall_ball (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    IsStarShapedWrtBall (ball x₀ r) x₀ (r / 2) := by
  refine isStarShapedWrtBall_iff.mpr ⟨by linarith, ball_subset_ball (by linarith),
    fun y hy z hz t ht ↦ ?_⟩
  exact convex_ball x₀ r hy (ball_subset_ball (by linarith) hz)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

private lemma exists_starShaped_nhds_lipschitzChart {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set (EuclideanSpace ℝ (Fin d))} {L : ℝ≥0}
    {e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : e x₀ = 0)
    (hchart : Ω.IsLipschitzChartWith L e φ a b) :
    ∃ (W : Opens (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d)) (ρ : ℝ),
      x₀ ∈ W ∧ IsStarShapedWrtBall ((W : Set (EuclideanSpace ℝ (Fin d))) ∩ Ω) c ρ := by
  have ha : 0 < a := hchart.toIsLipschitzChart.height_pos
  have hb : 0 < b := hchart.toIsLipschitzChart.radius_pos
  have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  let b' : ℝ := min b (a / (8 * ((L : ℝ) + 1)))
  have hb' : 0 < b' := lt_min hb (div_pos ha (by positivity))
  have hb'_le : b' ≤ b := min_le_left _ _
  have hb'_bound : b' ≤ a / (8 * ((L : ℝ) + 1)) := min_le_right _ _
  let W : Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨e ⁻¹' TauCeti.normalCylinder a b', (TauCeti.isOpen_normalCylinder a b').preimage e.continuous⟩
  let c' : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((3 / 4 : ℝ) * a, (0 : E))
  let c : EuclideanSpace ℝ (Fin d) := e.symm c'
  let ρ : ℝ := min (b' / 2) (a / (8 * ((L : ℝ) + 1)))
  have hρ : 0 < ρ := lt_min (by linarith) (div_pos ha (by positivity))
  have hρ_b : ρ ≤ b' / 2 := min_le_left _ _
  have hρ_a : ρ ≤ a / (8 * ((L : ℝ) + 1)) := min_le_right _ _
  have hρ_a8 : ρ ≤ a / 8 := by
    refine hρ_a.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [L.coe_nonneg]
  have hLρ : (L : ℝ) * ρ ≤ a / 8 := by
    calc (L : ℝ) * ρ
        ≤ (L : ℝ) * (a / (8 * ((L : ℝ) + 1))) := mul_le_mul_of_nonneg_left hρ_a L.coe_nonneg
      _ = ((L : ℝ) / ((L : ℝ) + 1)) * (a / 8) := by field_simp
      _ ≤ 1 * (a / 8) := by
        gcongr
        exact (div_le_one hL1).2 (by linarith)
      _ = a / 8 := one_mul _
  have hLb' : (L : ℝ) * b' ≤ a / 8 := by
    calc (L : ℝ) * b'
        ≤ (L : ℝ) * (a / (8 * ((L : ℝ) + 1))) := mul_le_mul_of_nonneg_left hb'_bound L.coe_nonneg
      _ = ((L : ℝ) / ((L : ℝ) + 1)) * (a / 8) := by field_simp
      _ ≤ 1 * (a / 8) := by
        gcongr
        exact (div_le_one hL1).2 (by linarith)
      _ = a / 8 := one_mul _
  have hball_coords : ∀ z ∈ ball c ρ,
      (5 / 8 : ℝ) * a < (e z).fst ∧ (e z).fst < (7 / 8 : ℝ) * a ∧ ‖(e z).snd‖ < b' / 2 := by
    intro z hz
    have hdist : ‖e z - c'‖ < ρ := by
      rw [← dist_eq_norm]
      have : dist (e z) (e c) = dist z c := e.isometry.dist_eq z c
      simpa [c, Metric.mem_ball] using this.trans_lt hz
    have hsq : ‖e z - c'‖ ^ 2 = ‖(e z - c').fst‖ ^ 2 + ‖(e z - c').snd‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 (e z - c')
    have hfst_le : ‖(e z - c').fst‖ ≤ ‖e z - c'‖ := by
      nlinarith [sq_nonneg ‖(e z - c').snd‖, norm_nonneg (e z - c'), norm_nonneg (e z - c').fst]
    have hsnd_le : ‖(e z - c').snd‖ ≤ ‖e z - c'‖ := by
      nlinarith [sq_nonneg ‖(e z - c').fst‖, norm_nonneg (e z - c'), norm_nonneg (e z - c').snd]
    have hfst : |(e z).fst - (3 / 4 : ℝ) * a| < ρ := by
      simpa [c', Real.norm_eq_abs] using hfst_le.trans_lt hdist
    have hsnd : ‖(e z).snd‖ < ρ := by
      simpa [c'] using hsnd_le.trans_lt hdist
    rw [abs_lt] at hfst
    exact ⟨by linarith, by linarith, hsnd.trans_le hρ_b⟩
  have hball_sub : ball c ρ ⊆ (W : Set (EuclideanSpace ℝ (Fin d))) ∩ Ω := by
    intro z hz
    obtain ⟨hfst1, hfst2, hsnd⟩ := hball_coords z hz
    have hzW : e z ∈ TauCeti.normalCylinder a b' := by
      rw [TauCeti.mem_normalCylinder]
      exact ⟨by linarith, by linarith, by linarith⟩
    have hzC : e z ∈ TauCeti.normalCylinder a b := TauCeti.normalCylinder_mono le_rfl hb'_le hzW
    have hφz : |φ (e z).snd| ≤ a / 8 := by
      have hlip := hchart.lipschitzWith.dist_le_mul (e z).snd 0
      rw [hchart.apply_zero, Real.dist_eq, sub_zero, dist_zero_right] at hlip
      have hlt : ‖(e z).snd‖ ≤ ρ := by
        have hdist : ‖e z - c'‖ < ρ := by
          rw [← dist_eq_norm]
          simpa [c, Metric.mem_ball] using (e.isometry.dist_eq z c).trans_lt hz
        have hsq := WithLp.prod_norm_sq_eq_of_L2 (e z - c')
        have hsnd_le : ‖(e z - c').snd‖ ≤ ‖e z - c'‖ := by
          nlinarith [sq_nonneg ‖(e z - c').fst‖, norm_nonneg (e z - c'), norm_nonneg (e z - c').snd]
        simpa [c'] using (hsnd_le.trans_lt hdist).le
      exact hlip.trans ((mul_le_mul_of_nonneg_left hlt L.coe_nonneg).trans hLρ)
    have hφ_lt : φ (e z).snd < (e z).fst := by linarith [(abs_le.mp hφz).2]
    exact ⟨hzW, (hchart.mem_iff hzC).2 hφ_lt⟩
  refine ⟨W, c, ρ, ?_, isStarShapedWrtBall_iff.mpr ⟨hρ, hball_sub, ?_⟩⟩
  · change e x₀ ∈ TauCeti.normalCylinder a b'
    rw [hx₀]
    exact TauCeti.zero_mem_normalCylinder ha hb'
  · intro y hy z hz t ht
    obtain ⟨hyW, hyΩ⟩ := hy
    obtain ⟨hfst1, hfst2, hsnd_u⟩ := hball_coords z hz
    have hvC' : e y ∈ TauCeti.normalCylinder a b' := hyW
    have hvC : e y ∈ TauCeti.normalCylinder a b := TauCeti.normalCylinder_mono le_rfl hb'_le hvC'
    rw [TauCeti.mem_normalCylinder] at hvC'
    obtain ⟨hv1, hv2, hvsnd⟩ := hvC'
    have hv_gt : φ (e y).snd < (e y).fst := (hchart.mem_iff hvC).1 hyΩ
    have hline : e ((1 - t) • y + t • z) = (1 - t) • e y + t • e z := by
      have h1 : (1 - t) • y + t • z = AffineMap.lineMap y z t := by
        rw [AffineMap.lineMap_apply_module, add_comm]
      have h2 : (1 - t) • e y + t • e z = AffineMap.lineMap (e y) (e z) t := by
        rw [AffineMap.lineMap_apply_module, add_comm]
      rw [h1, h2]
      exact e.toAffineMap.apply_lineMap y z t
    have hw_fst : (e ((1 - t) • y + t • z)).fst = (1 - t) * (e y).fst + t * (e z).fst := by
      rw [hline]; simp [smul_eq_mul]
    have hw_snd : (e ((1 - t) • y + t • z)).snd = (1 - t) • (e y).snd + t • (e z).snd := by
      rw [hline]; rfl
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hwW : e ((1 - t) • y + t • z) ∈ TauCeti.normalCylinder a b' := by
      rw [TauCeti.mem_normalCylinder, hw_fst, hw_snd]
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      calc ‖(1 - t) • (e y).snd + t • (e z).snd‖
          ≤ ‖(1 - t) • (e y).snd‖ + ‖t • (e z).snd‖ := norm_add_le _ _
        _ = (1 - t) * ‖(e y).snd‖ + t * ‖(e z).snd‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht0]
        _ < b' := by
            have hzu : ‖(e z).snd‖ < b' := by linarith
            rcases eq_or_lt_of_le ht0 with rfl | ht_pos
            · simpa using hvsnd
            · nlinarith
    have hwC : e ((1 - t) • y + t • z) ∈ TauCeti.normalCylinder a b :=
      TauCeti.normalCylinder_mono le_rfl hb'_le hwW
    refine ⟨hwW, (hchart.mem_iff hwC).2 ?_⟩
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simpa [hw_fst, hw_snd] using hv_gt
    · have hφv : φ (e y).snd ≤ a / 8 := by
        have hlip := hchart.lipschitzWith.dist_le_mul (e y).snd 0
        rw [hchart.apply_zero, Real.dist_eq, sub_zero, dist_zero_right] at hlip
        have habs : |φ (e y).snd| ≤ a / 8 :=
          hlip.trans ((mul_le_mul_of_nonneg_left hvsnd.le L.coe_nonneg).trans hLb')
        exact (abs_le.mp habs).2
      have hdiff_snd : (e ((1 - t) • y + t • z)).snd - (e y).snd = t • ((e z).snd - (e y).snd) := by
        rw [hw_snd, sub_smul, one_smul, smul_sub]; abel
      have hnorm_diff : ‖(e ((1 - t) • y + t • z)).snd - (e y).snd‖ ≤ t * (3 / 2 * b') := by
        rw [hdiff_snd, norm_smul, Real.norm_of_nonneg ht0]
        refine mul_le_mul_of_nonneg_left ?_ ht0
        calc ‖(e z).snd - (e y).snd‖
            ≤ ‖(e z).snd‖ + ‖(e y).snd‖ := norm_sub_le _ _
          _ ≤ b' / 2 + b' := add_le_add hsnd_u.le hvsnd.le
          _ = 3 / 2 * b' := by ring
      have hφ_diff : φ (e ((1 - t) • y + t • z)).snd - φ (e y).snd ≤ (3 / 16 : ℝ) * t * a := by
        have hlip := hchart.lipschitzWith.dist_le_mul (e ((1 - t) • y + t • z)).snd (e y).snd
        rw [Real.dist_eq, dist_eq_norm] at hlip
        calc φ (e ((1 - t) • y + t • z)).snd - φ (e y).snd
            ≤ |φ (e ((1 - t) • y + t • z)).snd - φ (e y).snd| := le_abs_self _
          _ ≤ (L : ℝ) * ‖(e ((1 - t) • y + t • z)).snd - (e y).snd‖ := hlip
          _ ≤ (L : ℝ) * (t * (3 / 2 * b')) :=
              mul_le_mul_of_nonneg_left hnorm_diff L.coe_nonneg
          _ = (3 / 2 : ℝ) * t * ((L : ℝ) * b') := by ring
          _ ≤ (3 / 2 : ℝ) * t * (a / 8) := by nlinarith
          _ = (3 / 16 : ℝ) * t * a := by ring
      rw [hw_fst]
      nlinarith

private lemma exists_finite_starShaped_cover (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ (N : ℕ) (W : Fin N → Opens (EuclideanSpace ℝ (Fin d))),
      0 < N ∧
      closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
        ⋃ j : Fin N, (W j : Set (EuclideanSpace ℝ (Fin d))) ∧
      ∀ j : Fin N, ∃ c r,
        IsStarShapedWrtBall (((W j ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) :
          Set (EuclideanSpace ℝ (Fin d)))) c r := by
  classical
  have hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1
  obtain ⟨L, hLD, _⟩ := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  have hAt : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomainAtWith
        (E := EuclideanSpace ℝ (Fin (d - 1))) L x :=
    ((Set.isLipschitzDomainWith_image_iff (euclideanSplitEquiv hd).toAffineIsometryEquiv).mp hLD).2
  have hbdry_ex : ∀ x : frontier (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∃ (W : Opens (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d)) (ρ : ℝ),
        (x : EuclideanSpace ℝ (Fin d)) ∈ W ∧
        IsStarShapedWrtBall ((W : Set (EuclideanSpace ℝ (Fin d))) ∩ Ω) c ρ := by
    intro x
    obtain ⟨e, φ, a, b, hx0, hchart⟩ :=
        (Set.isLipschitzDomainAtWith_iff _ L x.val).mp (hAt x.val x.property)
    exact exists_starShaped_nhds_lipschitzChart hx0 hchart
  choose Wb cb ρb hWb_mem hWb_star using hbdry_ex
  have hKbdry : IsCompact (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isCompact_of_isClosed_isBounded isClosed_frontier (hbdd.closure.subset frontier_subset_closure)
  obtain ⟨t₁, ht₁⟩ := hKbdry.elim_finite_subcover
    (fun x : frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) ↦
      (Wb x : Set (EuclideanSpace ℝ (Fin d))))
    (fun x ↦ (Wb x).isOpen) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hWb_mem ⟨x, hx⟩⟩)
  let K : Set (EuclideanSpace ℝ (Fin d)) :=
    closure (Ω : Set (EuclideanSpace ℝ (Fin d))) \
      ⋃ x ∈ t₁, (Wb x : Set (EuclideanSpace ℝ (Fin d)))
  have hK_cpt : IsCompact K :=
    isCompact_of_isClosed_isBounded
      (isClosed_closure.sdiff (isOpen_biUnion fun x _ ↦ (Wb x).isOpen))
      (hbdd.closure.subset sdiff_subset)
  have hK_sub : K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    intro y hy
    by_contra hyΩ
    have hyfr : y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
      refine ⟨hy.1, ?_⟩
      rwa [Ω.isOpen.interior_eq]
    exact hy.2 (ht₁ hyfr)
  have hint_ex : ∀ y : K, ∃ r : ℝ, 0 < r ∧
      ball (y : EuclideanSpace ℝ (Fin d)) r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    fun y ↦ Metric.isOpen_iff.mp Ω.isOpen y.val (hK_sub y.property)
  choose ri hri_pos hri_sub using hint_ex
  obtain ⟨t₂, ht₂⟩ := hK_cpt.elim_finite_subcover
    (fun y : K ↦ ball (y : EuclideanSpace ℝ (Fin d)) (ri y))
    (fun _ ↦ isOpen_ball) (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (hri_pos ⟨y, hy⟩)⟩)
  let e₁ : Fin t₁.card ≃ t₁ := t₁.equivFin.symm
  let e₂ : Fin t₂.card ≃ t₂ := t₂.equivFin.symm
  let W : Fin (t₁.card + t₂.card) → Opens (EuclideanSpace ℝ (Fin d)) :=
    Fin.addCases (fun i ↦ Wb (e₁ i).val)
      (fun j ↦ ⟨ball (e₂ j).val.val (ri (e₂ j).val), isOpen_ball⟩)
  have hcover : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      ⋃ k, (W k : Set (EuclideanSpace ℝ (Fin d))) := by
    intro y hy
    by_cases hy₁ : y ∈ ⋃ x ∈ t₁, (Wb x : Set (EuclideanSpace ℝ (Fin d)))
    · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp hy₁
      refine mem_iUnion.mpr ⟨Fin.castAdd t₂.card (e₁.symm ⟨x, hx⟩), ?_⟩
      simpa [W, Fin.addCases_left, e₁] using hyx
    · obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (ht₂ ⟨hy, hy₁⟩)
      refine mem_iUnion.mpr ⟨Fin.natAdd t₁.card (e₂.symm ⟨z, hz⟩), ?_⟩
      simpa [W, Fin.addCases_right, e₂] using hyz
  have hN : 0 < t₁.card + t₂.card := by
    obtain ⟨x₀, hx₀⟩ := hconn.nonempty
    obtain ⟨k, _⟩ := mem_iUnion.mp (hcover (subset_closure hx₀))
    exact Nat.pos_of_ne_zero (fun h0 ↦ Fin.elim0 (h0 ▸ k))
  refine ⟨t₁.card + t₂.card, W, hN, hcover, fun k ↦ ?_⟩
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp only [W, Fin.addCases_left]
    exact ⟨cb (e₁ i).val, ρb (e₁ i).val, hWb_star (e₁ i).val⟩
  · simp only [W, Fin.addCases_right]
    have hinter : (ball (e₂ j).val.val (ri (e₂ j).val) ∩ (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
        ball (e₂ j).val.val (ri (e₂ j).val) := inter_eq_left.mpr (hri_sub (e₂ j).val)
    change ∃ c r, IsStarShapedWrtBall
      (ball (e₂ j).val.val (ri (e₂ j).val) ∩ (Ω : Set (EuclideanSpace ℝ (Fin d)))) c r
    rw [hinter]
    exact ⟨(e₂ j).val.val, ri (e₂ j).val / 2, isStarShapedWrtBall_ball _ (hri_pos (e₂ j).val)⟩

end StarShapedCover

/-! ### Section 2: Smooth Localization Operators on `W^{k,2}_0` and `L²` -/

section SmoothLocalization

variable {d : ℕ}

private lemma exists_bound_iteratedFDeriv_on_bounded
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j ≤ k, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ‖iteratedFDeriv ℝ j ψ x‖ ≤ M := by
  have hK : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  have hj : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖iteratedFDeriv ℝ j ψ x‖ ≤ C := by
    intro j
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      (hψ.continuous_iteratedFDeriv (m := j) (by simp)).continuousOn
    exact ⟨max C 0, le_max_right _ _, fun x hx ↦ (hC x hx).trans (le_max_left _ _)⟩
  choose C hC0 hC using hj
  refine ⟨∑ j ∈ Finset.range (k + 1), C j, Finset.sum_nonneg fun j _ ↦ hC0 j, fun j hj x hx ↦ ?_⟩
  exact (hC j x (subset_closure hx)).trans
    (Finset.single_le_sum (fun m _ ↦ hC0 m) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

private def locTest {Ω W : Opens (EuclideanSpace ℝ (Fin d))}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_supp : tsupport ψ ⊆ (W : Set (EuclideanSpace ℝ (Fin d)))) :
    𝓓(Ω, ℝ) →ₗ[ℝ] 𝓓(W ⊓ Ω, ℝ) where
  toFun φ :=
    ⟨fun x ↦ ψ x * φ x, hψ.mul φ.contDiff, φ.hasCompactSupport.mul_left,
      subset_inter ((tsupport_mul_subset_left (f := ψ) (g := φ)).trans hψ_supp)
        ((tsupport_mul_subset_right (f := ψ) (g := φ)).trans φ.tsupport_subset)⟩
  map_add' φ₁ φ₂ := by ext x; simp [mul_add]
  map_smul' c φ := by ext x; simp [smul_eq_mul]; ring

private lemma monoCLM_locTest {Ω W : Opens (EuclideanSpace ℝ (Fin d))}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_supp : tsupport ψ ⊆ (W : Set (EuclideanSpace ℝ (Fin d)))) (φ : 𝓓(Ω, ℝ)) :
    (TestFunction.monoCLM ℝ (locTest hψ hψ_supp φ) : 𝓓(Ω, ℝ)) =
      TestFunction.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ) hψ φ := by
  ext x
  rw [TestFunction.monoCLM_apply]
  have hsub : (W ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) ≤ Ω := inf_le_right
  simp [hsub, locTest, TestFunction.bilinLeftCLM_apply, smul_eq_mul, mul_comm]

private lemma norm_wkp_locTest_le {Ω W : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_supp : tsupport ψ ⊆ (W : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    ∃ C : ℝ, ∀ φ : 𝓓(Ω, ℝ),
      ‖Wkp.ofTestFunctionₗ (mu := volume) (Omega := W ⊓ Ω) (p := 2) k (locTest hψ hψ_supp φ)‖ ≤
        C * ‖Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) k φ‖ := by
  obtain ⟨M, _, hM⟩ := exists_bound_iteratedFDeriv_on_bounded hbdd hψ k
  refine ⟨2 ^ (k + 1) * M, fun φ ↦ ?_⟩
  rw [← Wkp.norm_ofTestFunctionₗ_monoCLM (inf_le_right : W ⊓ Ω ≤ Ω) k (locTest hψ hψ_supp φ),
    monoCLM_locTest hψ hψ_supp φ]
  exact Wkp.norm_ofTestFunctionₗ_bilinLeftCLM_le k hψ hM φ

private def locWkp0L {Ω W : Opens (EuclideanSpace ℝ (Fin d))}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_supp : tsupport ψ ⊆ (W : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    Wkp0 volume Ω 2 k →L[ℝ] Wkp0 volume (W ⊓ Ω) 2 k := by
  have : CompleteSpace (Wkp0 volume (W ⊓ Ω) 2 k) :=
    (wkp0Submodule volume (W ⊓ Ω) 2 k).isClosed.completeSpace_coe
  exact ((Wkp0.ofTestFunctionₗ (mu := volume) (Omega := W ⊓ Ω) (p := 2) k).comp
    (locTest hψ hψ_supp)).extendOfNorm (Wkp0.ofTestFunctionₗ k)

private lemma locWkp0L_ofTestFunctionₗ {Ω W : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_supp : tsupport ψ ⊆ (W : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) (φ : 𝓓(Ω, ℝ)) :
    locWkp0L hψ hψ_supp k (Wkp0.ofTestFunctionₗ k φ) =
      Wkp0.ofTestFunctionₗ k (locTest hψ hψ_supp φ) := by
  have : CompleteSpace (Wkp0 volume (W ⊓ Ω) 2 k) :=
    (wkp0Submodule volume (W ⊓ Ω) 2 k).isClosed.completeSpace_coe
  obtain ⟨C, hC⟩ := norm_wkp_locTest_le hbdd hψ hψ_supp k
  exact LinearMap.extendOfNorm_eq (Wkp0.denseRange_ofTestFunctionₗ k)
    ⟨C, fun f ↦ by
      simpa only [LinearMap.comp_apply, ← Submodule.norm_coe, Wkp0.coe_ofTestFunctionₗ] using
        hC f⟩ φ

private def locL2L {Ω W : Opens (EuclideanSpace ℝ (Fin d))}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_supp : tsupport ψ ⊆ (W : Set (EuclideanSpace ℝ (Fin d)))) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict
        ((W ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))) :=
  ((testFunctionLpₗ volume (W ⊓ Ω) 2).comp (locTest hψ hψ_supp)).extendOfNorm
    (testFunctionLpₗ volume Ω 2)

private lemma locL2L_testFunctionLp {Ω W : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_supp : tsupport ψ ⊆ (W : Set (EuclideanSpace ℝ (Fin d)))) (φ : 𝓓(Ω, ℝ)) :
    locL2L hψ hψ_supp (testFunctionLp 2 φ) = testFunctionLp 2 (locTest hψ hψ_supp φ) := by
  obtain ⟨C, hC⟩ := norm_wkp_locTest_le hbdd hψ hψ_supp 0
  rw [← testFunctionLpₗ_apply (q := 2) (phi := φ),
    ← testFunctionLpₗ_apply (q := 2) (phi := locTest hψ hψ_supp φ)]
  change locL2L hψ hψ_supp (testFunctionLpₗ volume Ω 2 φ) =
    ((testFunctionLpₗ volume (W ⊓ Ω) 2).comp (locTest hψ hψ_supp)) φ
  exact LinearMap.extendOfNorm_eq (denseRange_testFunctionLpₗ Ω)
    ⟨C, fun f ↦ by
      have hL : ‖testFunctionLpₗ volume (W ⊓ Ω) 2 (locTest hψ hψ_supp f)‖ =
          ‖Wkp.ofTestFunctionₗ (mu := volume) (Omega := W ⊓ Ω) (p := 2) 0
            (locTest hψ hψ_supp f)‖ := by
        rw [testFunctionLpₗ_apply, ← Wkp.value_zero (Wkp.ofTestFunctionₗ 0 _),
          Wkp.value_ofTestFunctionₗ]
      have hR : ‖testFunctionLpₗ volume Ω 2 f‖ =
          ‖Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 0 f‖ := by
        rw [testFunctionLpₗ_apply, ← Wkp.value_zero (Wkp.ofTestFunctionₗ 0 f),
          Wkp.value_ofTestFunctionₗ]
      rw [LinearMap.comp_apply, hL, hR]
      exact hC f⟩ φ

private lemma value_locWkp0L {Ω W : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_supp : tsupport ψ ⊆ (W : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    (g : Wkp0 volume Ω 2 k) :
    Wkp.value k (locWkp0L hψ hψ_supp k g : Wkp volume (W ⊓ Ω) 2 k) =
      locL2L hψ hψ_supp (Wkp.value k (g : Wkp volume Ω 2 k)) := by
  let fL : Wkp0 volume Ω 2 k →
      Lp ℝ 2 (volume.restrict
        ((W ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Wkp.valueL k).comp ((wkp0Submodule volume (W ⊓ Ω) 2 k).toSubmodule.subtypeL.comp
      (locWkp0L hψ hψ_supp k))
  let fR : Wkp0 volume Ω 2 k →
      Lp ℝ 2 (volume.restrict
        ((W ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))) :=
    (locL2L hψ hψ_supp).comp
      ((Wkp.valueL k).comp (wkp0Submodule volume Ω 2 k).toSubmodule.subtypeL)
  have hfL : Continuous fL :=
    ((Wkp.valueL k).comp ((wkp0Submodule volume (W ⊓ Ω) 2 k).toSubmodule.subtypeL.comp
      (locWkp0L hψ hψ_supp k))).continuous
  have hfR : Continuous fR :=
    ((locL2L hψ hψ_supp).comp
      ((Wkp.valueL k).comp (wkp0Submodule volume Ω 2 k).toSubmodule.subtypeL)).continuous
  have heq : fL = fR := by
    refine (Wkp0.denseRange_ofTestFunctionₗ k).equalizer hfL hfR ?_
    funext φ
    simp only [fL, fR, Function.comp_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, Wkp.valueL_apply]
    rw [locWkp0L_ofTestFunctionₗ hbdd hψ hψ_supp k φ, Wkp0.coe_ofTestFunctionₗ,
      Wkp0.coe_ofTestFunctionₗ, Wkp.value_ofTestFunctionₗ, Wkp.value_ofTestFunctionₗ,
      locL2L_testFunctionLp hbdd hψ hψ_supp φ]
  simpa only [fL, fR, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    Wkp.valueL_apply] using congrFun heq g

private lemma extendByZeroLpₗᵢ_testFunctionLp {U Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hsub : U ≤ Ω) (φ : 𝓓(U, ℝ)) :
    extendByZeroLpₗᵢ ℝ volume U.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hsub) (testFunctionLp 2 φ) =
      testFunctionLp (mu := volume) (Omega := Ω) 2 (TestFunction.monoCLM ℝ φ) :=
  extendByZeroLpₗᵢ_eq_of_ae_eq ℝ U.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hsub)
    ((subset_tsupport _).trans φ.tsupport_subset) (testFunctionLp_apply_ae 2 φ) <| by
      filter_upwards [testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2
        (TestFunction.monoCLM ℝ φ)] with x hx
      rw [hx, TestFunction.monoCLM_apply]
      simp [hsub]

private lemma testFunction_finset_sum_apply {ι : Type*} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (s : Finset ι) (f : ι → 𝓓(Ω, ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    (∑ j ∈ s, f j : 𝓓(Ω, ℝ)) x = ∑ j ∈ s, f j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]

private lemma sum_extendByZero_locL2L {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {W : Fin N → Opens (EuclideanSpace ℝ (Fin d))}
    {θ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hθ_smooth : ∀ j, ContDiff ℝ ∞ (θ j))
    (hθ_supp : ∀ j, tsupport (θ j) ⊆ (W j : Set (EuclideanSpace ℝ (Fin d))))
    (hθ_sum : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ∑ j : Fin N, θ j x = 1)
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∑ j : Fin N, extendByZeroLpₗᵢ ℝ volume (W j ⊓ Ω).isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr inf_le_right)
      (locL2L (hθ_smooth j) (hθ_supp j) g) = g := by
  let S : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ∑ j : Fin N,
      (extendByZeroLpₗᵢ ℝ volume (W j ⊓ Ω).isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr inf_le_right)).toContinuousLinearMap.comp
        (locL2L (hθ_smooth j) (hθ_supp j))
  have hS : (S : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) → _) = id := by
    refine (denseRange_testFunctionLpₗ Ω).equalizer S.continuous continuous_id ?_
    funext φ
    simp only [S, Function.comp_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, id_eq,
      testFunctionLpₗ_apply]
    have hterm : ∀ j : Fin N,
        extendByZeroLpₗᵢ ℝ volume (W j ⊓ Ω).isOpen.measurableSet.nullMeasurableSet
          (SetLike.coe_subset_coe.mpr inf_le_right)
          (locL2L (hθ_smooth j) (hθ_supp j) (testFunctionLp 2 φ)) =
        testFunctionLpₗ volume Ω 2
          (TestFunction.monoCLM ℝ (locTest (hθ_smooth j) (hθ_supp j) φ)) := by
      intro j
      rw [locL2L_testFunctionLp hbdd (hθ_smooth j) (hθ_supp j) φ,
        extendByZeroLpₗᵢ_testFunctionLp inf_le_right, testFunctionLpₗ_apply]
    simp_rw [hterm]
    rw [← map_sum (testFunctionLpₗ volume Ω 2), testFunctionLpₗ_apply]
    congr 1
    ext x
    rw [testFunction_finset_sum_apply]
    have hpt : ∀ j : Fin N,
        (TestFunction.monoCLM ℝ (locTest (hθ_smooth j) (hθ_supp j) φ) : 𝓓(Ω, ℝ)) x =
          θ j x * φ x := by
      intro j
      rw [TestFunction.monoCLM_apply]
      have hsub : (W j ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) ≤ Ω := inf_le_right
      simp [hsub, locTest]
    simp_rw [hpt, ← Finset.sum_mul]
    by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))
    · rw [hθ_sum x (subset_closure hx), one_mul]
    · have hφ0 : φ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (φ.tsupport_subset hmem)
      rw [hφ0, mul_zero]
  simpa only [S, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, id_eq] using congrFun hS g

end SmoothLocalization

/-! ### Section 3: Connectedness Nerve Graph and Mass-Transfer Test Functions -/

section MassTransfer

variable {d : ℕ}

private lemma reflTransGen_adj {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {U : Fin N → Opens (EuclideanSpace ℝ (Fin d))}
    (hU_le : ∀ j, U j ≤ Ω)
    (hU_ne : ∀ j, ((U j : Set (EuclideanSpace ℝ (Fin d)))).Nonempty)
    (hΩ_cover : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      ⋃ j : Fin N, (U j : Set (EuclideanSpace ℝ (Fin d))))
    (a b : Fin N) :
    Relation.ReflTransGen
      (fun i j : Fin N ↦
        ((U i : Set (EuclideanSpace ℝ (Fin d))) ∩
          (U j : Set (EuclideanSpace ℝ (Fin d)))).Nonempty) a b := by
  let Adj : Fin N → Fin N → Prop := fun i j ↦
    ((U i : Set (EuclideanSpace ℝ (Fin d))) ∩ (U j : Set (EuclideanSpace ℝ (Fin d)))).Nonempty
  let S : Set (Fin N) := {j | Relation.ReflTransGen Adj a j}
  let A : Set (EuclideanSpace ℝ (Fin d)) := ⋃ j ∈ S, (U j : Set (EuclideanSpace ℝ (Fin d)))
  let B : Set (EuclideanSpace ℝ (Fin d)) := ⋃ j ∈ Sᶜ, (U j : Set (EuclideanSpace ℝ (Fin d)))
  have hA : IsOpen A := isOpen_biUnion fun j _ ↦ (U j).isOpen
  have hB : IsOpen B := isOpen_biUnion fun j _ ↦ (U j).isOpen
  have hAB : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ A ∪ B := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hΩ_cover hx)
    by_cases hjs : j ∈ S
    · exact Or.inl (mem_iUnion₂.mpr ⟨j, hjs, hj⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨j, hjs, hj⟩)
  have hAne : ((Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ A).Nonempty := by
    obtain ⟨x, hx⟩ := hU_ne a
    exact ⟨x, hU_le a hx, mem_iUnion₂.mpr ⟨a, Relation.ReflTransGen.refl, hx⟩⟩
  have hdisj : ¬ ((Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ (A ∩ B)).Nonempty := by
    rintro ⟨x, _, hxA, hxB⟩
    obtain ⟨i, hiS, hxi⟩ := mem_iUnion₂.mp hxA
    obtain ⟨j, hjS, hxj⟩ := mem_iUnion₂.mp hxB
    exact hjS (Relation.ReflTransGen.tail hiS ⟨x, hxi, hxj⟩)
  by_contra hbS
  have hBne : ((Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ B).Nonempty := by
    obtain ⟨y, hy⟩ := hU_ne b
    exact ⟨y, hU_le b hy, mem_iUnion₂.mpr ⟨b, hbS, hy⟩⟩
  exact hdisj (hconn.isPreconnected A B hA hB hAB hAne hBne)

private lemma exists_unit_testFunction {V : Opens (EuclideanSpace ℝ (Fin d))}
    (hV : (V : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ∃ η : 𝓓(V, ℝ), ∫ x : EuclideanSpace ℝ (Fin d), η x = 1 := by
  obtain ⟨x₀, hx₀⟩ := hV
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp V.isOpen x₀ hx₀
  let b : ContDiffBump x₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩
  refine ⟨⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, ?_⟩,
    b.integral_normed⟩
  rw [b.tsupport_normed_eq]
  exact (closedBall_subset_ball (by change r / 2 < r; linarith)).trans hball

private def singleTest {N : ℕ} {U : Fin N → Opens (EuclideanSpace ℝ (Fin d))}
    (i : Fin N) (f : 𝓓(U i, ℝ)) (j : Fin N) : 𝓓(U j, ℝ) :=
  if h : j = i then h ▸ f else 0

private lemma monoCLM_singleTest {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {U : Fin N → Opens (EuclideanSpace ℝ (Fin d))} (i : Fin N) (f : 𝓓(U i, ℝ)) (j : Fin N) :
    (TestFunction.monoCLM ℝ (singleTest i f j) : 𝓓(Ω, ℝ)) =
      if j = i then (TestFunction.monoCLM ℝ f : 𝓓(Ω, ℝ)) else 0 := by
  by_cases h : j = i
  · subst h; simp [singleTest]
  · simp [singleTest, h]

private lemma integral_singleTest {N : ℕ} {U : Fin N → Opens (EuclideanSpace ℝ (Fin d))}
    (i : Fin N) (f : 𝓓(U i, ℝ)) (j : Fin N) :
    (∫ x : EuclideanSpace ℝ (Fin d), singleTest i f j x) =
      if j = i then ∫ x : EuclideanSpace ℝ (Fin d), f x else 0 := by
  by_cases h : j = i
  · subst h; simp [singleTest]
  · simp [singleTest, h]

private lemma monoCLM_monoCLM {V₁ V₂ V₃ : Opens (EuclideanSpace ℝ (Fin d))}
    (h₁₂ : V₁ ≤ V₂) (h₂₃ : V₂ ≤ V₃) (f : 𝓓(V₁, ℝ)) :
    (TestFunction.monoCLM ℝ (TestFunction.monoCLM ℝ f : 𝓓(V₂, ℝ)) : 𝓓(V₃, ℝ)) =
      TestFunction.monoCLM ℝ f := by
  ext x
  simp [TestFunction.monoCLM_apply, h₁₂, h₂₃, h₁₂.trans h₂₃]

private lemma integral_monoCLM {V₁ V₂ : Opens (EuclideanSpace ℝ (Fin d))} (h₁₂ : V₁ ≤ V₂)
    (f : 𝓓(V₁, ℝ)) :
    ∫ x : EuclideanSpace ℝ (Fin d), (TestFunction.monoCLM ℝ f : 𝓓(V₂, ℝ)) x =
      ∫ x : EuclideanSpace ℝ (Fin d), f x := by
  congr 1
  ext x
  rw [TestFunction.monoCLM_apply]
  simp [h₁₂]

private lemma exists_massTransfer_testFunctions {N : ℕ} (hN : 0 < N)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {U : Fin N → Opens (EuclideanSpace ℝ (Fin d))}
    (hU_le : ∀ j, U j ≤ Ω)
    (hU_ne : ∀ j, ((U j : Set (EuclideanSpace ℝ (Fin d)))).Nonempty)
    (hΩ_cover : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ ⋃ j : Fin N, (U j : Set _)) :
    let r : Fin N := ⟨0, hN⟩
    ∃ ψ : Fin N → ∀ j : Fin N, 𝓓(U j, ℝ),
      (∀ m : Fin N, (∑ j : Fin N, (TestFunction.monoCLM ℝ (ψ m j) : 𝓓(Ω, ℝ))) = 0) ∧
      (∀ m j : Fin N, ∫ x : EuclideanSpace ℝ (Fin d), ψ m j x =
        (if j = r then (1 : ℝ) else 0) - (if j = m then (1 : ℝ) else 0)) := by
  classical
  let r : Fin N := ⟨0, hN⟩
  have hfor : ∀ m : Fin N, ∃ ψ : ∀ j : Fin N, 𝓓(U j, ℝ),
      (∑ j : Fin N, (TestFunction.monoCLM ℝ (ψ j) : 𝓓(Ω, ℝ))) = 0 ∧
      ∀ j : Fin N, ∫ x : EuclideanSpace ℝ (Fin d), ψ j x =
        (if j = r then (1 : ℝ) else 0) - (if j = m then (1 : ℝ) else 0) := by
    intro m
    have hpath := reflTransGen_adj hconn hU_le hU_ne hΩ_cover m r
    induction hpath using Relation.ReflTransGen.head_induction_on with
    | refl =>
      refine ⟨fun _ ↦ 0, by simp, fun j ↦ by simp⟩
    | @head a b hab _ ih =>
      obtain ⟨ψb, hψb_sum, hψb_int⟩ := ih
      obtain ⟨η, hη⟩ := exists_unit_testFunction (V := U a ⊓ U b) hab
      let ηa : 𝓓(U a, ℝ) := TestFunction.monoCLM ℝ η
      let ηb : 𝓓(U b, ℝ) := TestFunction.monoCLM ℝ η
      refine ⟨fun j ↦ ψb j + singleTest b ηb j - singleTest a ηa j, ?_, fun j ↦ ?_⟩
      · simp only [map_sub, map_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hψb_sum,
          zero_add, monoCLM_singleTest, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [monoCLM_monoCLM (inf_le_right : U a ⊓ U b ≤ U b) (hU_le b),
          monoCLM_monoCLM (inf_le_left : U a ⊓ U b ≤ U a) (hU_le a), sub_self]
      · have hint1 : Integrable (fun x ↦ (ψb j : _ → ℝ) x) volume :=
          (ψb j).continuous.integrable_of_hasCompactSupport (ψb j).hasCompactSupport
        have hint2 : Integrable (fun x ↦ (singleTest b ηb j : _ → ℝ) x) volume :=
          (singleTest b ηb j).continuous.integrable_of_hasCompactSupport
            (singleTest b ηb j).hasCompactSupport
        have hint12 : Integrable (fun x ↦ (ψb j : _ → ℝ) x + (singleTest b ηb j : _ → ℝ) x)
            volume := hint1.add hint2
        have hint3 : Integrable (fun x ↦ (singleTest a ηa j : _ → ℝ) x) volume :=
          (singleTest a ηa j).continuous.integrable_of_hasCompactSupport
            (singleTest a ηa j).hasCompactSupport
        have hcoe : (fun x ↦ (ψb j + singleTest b ηb j - singleTest a ηa j : 𝓓(U j, ℝ)) x) =
            (fun x ↦ ((ψb j : _ → ℝ) x + (singleTest b ηb j : _ → ℝ) x) -
              (singleTest a ηa j : _ → ℝ) x) := rfl
        rw [hcoe, integral_sub hint12 hint3, integral_add hint1 hint2,
          hψb_int j, integral_singleTest, integral_singleTest,
          integral_monoCLM (inf_le_right : U a ⊓ U b ≤ U b),
          integral_monoCLM (inf_le_left : U a ⊓ U b ≤ U a), hη]
        ring
  choose ψ hψ_sum hψ_int using hfor
  exact ⟨ψ, hψ_sum, hψ_int⟩

end MassTransfer

/-! ### Section 4: Vector Zero-Extension, Compatibility, and Global Gluing -/

section GlobalGluing

variable {d : ℕ}

private def piLpVecMapL {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) :
    PiLp 2 (fun _ : Fin d ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin d ↦ Y) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 (fun i : Fin d ↦ T (u i))
      map_add' := fun u v ↦ PiLp.ext fun i ↦ map_add T (u i) (v i)
      map_smul' := fun c u ↦ PiLp.ext fun i ↦ map_smul T c (u i) }
    ‖T‖ fun u ↦ le_of_sq_le_sq (by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (u i)) 2).trans_eq (mul_pow _ _ 2))
      (mul_nonneg (norm_nonneg T) (norm_nonneg u))

private def extVecH10 {U Ω : Opens (EuclideanSpace ℝ (Fin d))} (hsub : U ≤ Ω) :
    SobolevH10Vec U →L[ℝ] SobolevH10Vec Ω :=
  piLpVecMapL (W1p0.extendByZeroL hsub)

private def extVecH0k {U Ω : Opens (EuclideanSpace ℝ (Fin d))} (hsub : U ≤ Ω) (k : ℕ) :
    SobolevH0kVec U k →L[ℝ] SobolevH0kVec Ω k :=
  piLpVecMapL (Wkp0.extendByZeroₗᵢ hsub k).toContinuousLinearMap

private lemma extVecH10_apply {U Ω : Opens (EuclideanSpace ℝ (Fin d))} (hsub : U ≤ Ω)
    (u : SobolevH10Vec U) (i : Fin d) :
    extVecH10 hsub u i = W1p0.extendByZeroL hsub (u i) := rfl

private lemma extVecH0k_apply {U Ω : Opens (EuclideanSpace ℝ (Fin d))} (hsub : U ≤ Ω) (k : ℕ)
    (u : SobolevH0kVec U k) (i : Fin d) :
    extVecH0k hsub k u i = Wkp0.extendByZeroₗᵢ hsub k (u i) := rfl

private lemma w1pPartialDerivL_extendByZeroL {U Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hsub : U ≤ Ω) (i : Fin d) (u : W1p0 volume U 2) :
    w1pPartialDerivL i (W1p0.extendByZeroL hsub u : W1p volume Ω 2) =
      extendByZeroLpₗᵢ ℝ volume U.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hsub) (w1pPartialDerivL i (u : W1p volume U 2)) := by
  apply Lp.ext
  have hcomp := coeFn_extendByZeroLpₗᵢ_comp ℝ U.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hsub)
    (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪v, EuclideanSpace.single i (1 : ℝ)⟫_ℝ)
    (inner_zero_left _) (w1pPartialDerivL_apply_ae i (u : W1p volume U 2))
  filter_upwards [w1pPartialDerivL_apply_ae i (W1p0.extendByZeroL hsub u : W1p volume Ω 2),
    hcomp] with x hx1 hx2
  rw [hx1, W1p0.gradient_extendByZeroL hsub u, hx2]

private lemma sobolevDivH10L_extVecH10 {U Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hsub : U ≤ Ω) (u : SobolevH10Vec U) :
    sobolevDivH10L (extVecH10 hsub u) =
      extendByZeroLpₗᵢ ℝ volume U.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hsub) (sobolevDivH10L u) := by
  let E : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) →ₗᵢ[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    extendByZeroLpₗᵢ ℝ volume U.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hsub)
  have h1 : sobolevDivH10L (extVecH10 hsub u) =
      ∑ i : Fin d, w1pPartialDerivL i (W1p0.extendByZeroL hsub (u i) : W1p volume Ω 2) := by
    simp only [sobolevDivH10L_apply, sobolevDivL_apply, sobolevH10VecInclL_apply, extVecH10_apply]
  have h2 : sobolevDivH10L u = ∑ i : Fin d, w1pPartialDerivL i (u i : W1p volume U 2) := by
    simp only [sobolevDivH10L_apply, sobolevDivL_apply, sobolevH10VecInclL_apply]
  have hsum : E (∑ i : Fin d, w1pPartialDerivL i (u i : W1p volume U 2)) =
      ∑ i : Fin d, E (w1pPartialDerivL i (u i : W1p volume U 2)) :=
    map_sum E.toLinearMap _ _
  rw [h1, h2]
  exact (Finset.sum_congr rfl fun i _ ↦ w1pPartialDerivL_extendByZeroL hsub i (u i)).trans hsum.symm

private lemma wkp0CastLEL_extendByZeroₗᵢ_eq {U Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hsub : U ≤ Ω) (k : ℕ) {v : Wkp0 volume U 2 (k + 1)} {w : W1p0 volume U 2}
    (hvw : (wkp0CastLEL (show 1 ≤ k + 1 by omega) v : Wkp volume U 2 1) =
      (w : W1p volume U 2)) :
    (wkp0CastLEL (show 1 ≤ k + 1 by omega)
        (Wkp0.extendByZeroₗᵢ hsub (k + 1) v) : Wkp volume Ω 2 1) =
      (W1p0.extendByZeroL hsub w : W1p volume Ω 2) := by
  have hv : Wkp.value (k + 1) (v : Wkp volume U 2 (k + 1)) = W1p.value (w : W1p volume U 2) := by
    have h1 : Wkp.value 1 (wkp0CastLEL (show 1 ≤ k + 1 by omega) v : Wkp volume U 2 1) =
        Wkp.value (k + 1) (v : Wkp volume U 2 (k + 1)) := by
      rw [coe_wkp0CastLEL, value_wkpCastLEL]
    have h2 : Wkp.value 1 (w : W1p volume U 2) = W1p.value (w : W1p volume U 2) :=
      Wkp.value_one (w : W1p volume U 2)
    exact h1.symm.trans ((congrArg (Wkp.value 1) hvw).trans h2)
  apply W1p.ext_value
  calc W1p.value (wkp0CastLEL (show 1 ≤ k + 1 by omega)
          (Wkp0.extendByZeroₗᵢ hsub (k + 1) v) : Wkp volume Ω 2 1)
      = Wkp.value 1 (wkp0CastLEL (show 1 ≤ k + 1 by omega)
          (Wkp0.extendByZeroₗᵢ hsub (k + 1) v) : Wkp volume Ω 2 1) :=
          (Wkp.value_one _).symm
    _ = Wkp.value (k + 1) (Wkp0.extendByZeroₗᵢ hsub (k + 1) v : Wkp volume Ω 2 (k + 1)) := by
          rw [coe_wkp0CastLEL, value_wkpCastLEL]
    _ = extendByZeroLpₗᵢ ℝ volume U.isOpen.measurableSet.nullMeasurableSet
          (SetLike.coe_subset_coe.mpr hsub)
          (Wkp.value (k + 1) (v : Wkp volume U 2 (k + 1))) :=
          Wkp0.value_extendByZeroₗᵢ hsub (k + 1) v
    _ = extendByZeroLpₗᵢ ℝ volume U.isOpen.measurableSet.nullMeasurableSet
          (SetLike.coe_subset_coe.mpr hsub)
          (W1p.value (w : W1p volume U 2)) := congrArg _ hv
    _ = W1p.value (W1p0.extendByZeroL hsub w : W1p volume Ω 2) :=
          (W1p0.value_extendByZeroL hsub w).symm

private def intL2L (U : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (U : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] ℝ := by
  have : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa using hfin⟩
  exact innerSL ℝ (Lp.const 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) (1 : ℝ))

private lemma intL2L_apply (U : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (U : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (f : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))) :
    intL2L U hfin f =
      ∫ x in (U : Set (EuclideanSpace ℝ (Fin d))), (f : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  have : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa using hfin⟩
  simp only [intL2L, innerSL_apply_apply]
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2
    (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) (1 : ℝ)] with x hx
  rw [hx]; simp [RCLike.inner_apply]

private lemma intL2L_extendByZero {U Ω : Opens (EuclideanSpace ℝ (Fin d))} (hsub : U ≤ Ω)
    (hfinU : volume (U : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hfinΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (f : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))) :
    intL2L Ω hfinΩ
        (extendByZeroLpₗᵢ ℝ volume U.isOpen.measurableSet.nullMeasurableSet
          (SetLike.coe_subset_coe.mpr hsub) f) =
      intL2L U hfinU f := by
  rw [intL2L_apply, intL2L_apply,
    integral_congr_ae (coeFn_extendByZeroLpₗᵢ ℝ U.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hsub) f),
    setIntegral_indicator U.isOpen.measurableSet,
    inter_eq_self_of_subset_right (SetLike.coe_subset_coe.mpr hsub)]

private lemma intL2L_testFunctionLp (U : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (U : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (φ : 𝓓(U, ℝ)) :
    intL2L U hfin (testFunctionLp 2 φ) = ∫ x : EuclideanSpace ℝ (Fin d), φ x := by
  rw [intL2L_apply, integral_congr_ae (testFunctionLp_apply_ae 2 φ)]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (φ.tsupport_subset hmem)

private lemma piLp_finset_sum_apply {ι : Type*} {X : Type*} [AddCommGroup X]
    (s : Finset ι) (f : ι → PiLp 2 (fun _ : Fin d ↦ X)) (i : Fin d) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, (f j) i := by
  change (WithLp.ofLp (∑ j ∈ s, f j)) i = ∑ j ∈ s, (WithLp.ofLp (f j)) i
  rw [WithLp.ofLp_sum, Finset.sum_apply]

private def gluedMassL {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {W : Fin N → Opens (EuclideanSpace ℝ (Fin d))}
    {ρ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_smooth : ∀ j, ContDiff ℝ ∞ (ρ j))
    (hρ_supp : ∀ j, tsupport (ρ j) ⊆ (W j : Set (EuclideanSpace ℝ (Fin d))))
    (hfinU : ∀ j, volume ((W j ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (m : Fin N) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] ℝ :=
  (intL2L (W m ⊓ Ω) (hfinU m)).comp (locL2L (hρ_smooth m) (hρ_supp m))

private def gluedPieceL2 {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {W : Fin N → Opens (EuclideanSpace ℝ (Fin d))}
    {ρ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_smooth : ∀ j, ContDiff ℝ ∞ (ρ j))
    (hρ_supp : ∀ j, tsupport (ρ j) ⊆ (W j : Set (EuclideanSpace ℝ (Fin d))))
    (hfinU : ∀ j, volume ((W j ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (ψ : Fin N → ∀ j : Fin N, 𝓓(W j ⊓ Ω, ℝ)) (j : Fin N) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict
        ((W j ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))) :=
  locL2L (hρ_smooth j) (hρ_supp j) +
    ∑ m : Fin N, (gluedMassL hρ_smooth hρ_supp hfinU m).smulRight (testFunctionLp 2 (ψ m j))

private def gluedPieceWkp0 {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {W : Fin N → Opens (EuclideanSpace ℝ (Fin d))}
    {ρ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_smooth : ∀ j, ContDiff ℝ ∞ (ρ j))
    (hρ_supp : ∀ j, tsupport (ρ j) ⊆ (W j : Set (EuclideanSpace ℝ (Fin d))))
    (hfinU : ∀ j, volume ((W j ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (ψ : Fin N → ∀ j : Fin N, 𝓓(W j ⊓ Ω, ℝ)) (k : ℕ) (j : Fin N) :
    Wkp0 volume Ω 2 k →L[ℝ] Wkp0 volume (W j ⊓ Ω) 2 k :=
  locWkp0L (hρ_smooth j) (hρ_supp j) k +
    ∑ m : Fin N,
      ((gluedMassL hρ_smooth hρ_supp hfinU m).comp
        ((Wkp.valueL k).comp (wkp0Submodule volume Ω 2 k).toSubmodule.subtypeL)).smulRight
        (Wkp0.ofTestFunctionₗ k (ψ m j))

private lemma sum_gluedMassL {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {W : Fin N → Opens (EuclideanSpace ℝ (Fin d))}
    {ρ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_smooth : ∀ j, ContDiff ℝ ∞ (ρ j))
    (hρ_supp : ∀ j, tsupport (ρ j) ⊆ (W j : Set (EuclideanSpace ℝ (Fin d))))
    (hρ_sum : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ∑ j : Fin N, ρ j x = 1)
    (hfinU : ∀ j, volume ((W j ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∑ m : Fin N, gluedMassL hρ_smooth hρ_supp hfinU m g = intL2L Ω hbdd.measure_lt_top g := by
  conv_rhs => rw [← sum_extendByZero_locL2L hbdd hρ_smooth hρ_supp hρ_sum g]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  exact (intL2L_extendByZero (inf_le_right : W m ⊓ Ω ≤ Ω) (hfinU m) hbdd.measure_lt_top _).symm

private lemma sum_extendByZero_gluedPieceL2 {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {W : Fin N → Opens (EuclideanSpace ℝ (Fin d))}
    {ρ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_smooth : ∀ j, ContDiff ℝ ∞ (ρ j))
    (hρ_supp : ∀ j, tsupport (ρ j) ⊆ (W j : Set (EuclideanSpace ℝ (Fin d))))
    (hρ_sum : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ∑ j : Fin N, ρ j x = 1)
    (hfinU : ∀ j, volume ((W j ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    {ψ : Fin N → ∀ j : Fin N, 𝓓(W j ⊓ Ω, ℝ)}
    (hψ_sum : ∀ m : Fin N, (∑ j : Fin N, (TestFunction.monoCLM ℝ (ψ m j) : 𝓓(Ω, ℝ))) = 0)
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∑ j : Fin N,
      extendByZeroLpₗᵢ ℝ volume (W j ⊓ Ω).isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr inf_le_right)
        (gluedPieceL2 hρ_smooth hρ_supp hfinU ψ j g) = g := by
  have hsplit : ∀ j : Fin N,
      extendByZeroLpₗᵢ ℝ volume (W j ⊓ Ω).isOpen.measurableSet.nullMeasurableSet
          (SetLike.coe_subset_coe.mpr inf_le_right)
          (gluedPieceL2 hρ_smooth hρ_supp hfinU ψ j g) =
        extendByZeroLpₗᵢ ℝ volume (W j ⊓ Ω).isOpen.measurableSet.nullMeasurableSet
          (SetLike.coe_subset_coe.mpr inf_le_right)
          (locL2L (hρ_smooth j) (hρ_supp j) g) +
        ∑ m : Fin N, gluedMassL hρ_smooth hρ_supp hfinU m g •
          extendByZeroLpₗᵢ ℝ volume (W j ⊓ Ω).isOpen.measurableSet.nullMeasurableSet
            (SetLike.coe_subset_coe.mpr inf_le_right) (testFunctionLp 2 (ψ m j)) := by
    intro j
    simp only [gluedPieceL2, add_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, map_add, map_sum, map_smul]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, sum_extendByZero_locL2L hbdd hρ_smooth hρ_supp hρ_sum g,
    Finset.sum_comm]
  have hzero : ∀ m : Fin N,
      ∑ j : Fin N, gluedMassL hρ_smooth hρ_supp hfinU m g •
        extendByZeroLpₗᵢ ℝ volume (W j ⊓ Ω).isOpen.measurableSet.nullMeasurableSet
          (SetLike.coe_subset_coe.mpr inf_le_right) (testFunctionLp 2 (ψ m j)) = 0 := by
    intro m
    rw [← Finset.smul_sum]
    have htest : ∑ j : Fin N,
        extendByZeroLpₗᵢ ℝ volume (W j ⊓ Ω).isOpen.measurableSet.nullMeasurableSet
          (SetLike.coe_subset_coe.mpr inf_le_right) (testFunctionLp 2 (ψ m j)) = 0 := by
      have h1 : ∀ j : Fin N,
          extendByZeroLpₗᵢ ℝ volume (W j ⊓ Ω).isOpen.measurableSet.nullMeasurableSet
            (SetLike.coe_subset_coe.mpr inf_le_right) (testFunctionLp 2 (ψ m j)) =
          testFunctionLpₗ volume Ω 2 (TestFunction.monoCLM ℝ (ψ m j)) := fun j ↦ by
        rw [extendByZeroLpₗᵢ_testFunctionLp (inf_le_right : W j ⊓ Ω ≤ Ω), testFunctionLpₗ_apply]
      simp_rw [h1]
      rw [← map_sum (testFunctionLpₗ volume Ω 2), hψ_sum m, map_zero]
    rw [htest, smul_zero]
  simp [hzero]

private lemma gluedPieceL2_zeroMean {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {W : Fin N → Opens (EuclideanSpace ℝ (Fin d))}
    {ρ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_smooth : ∀ j, ContDiff ℝ ∞ (ρ j))
    (hρ_supp : ∀ j, tsupport (ρ j) ⊆ (W j : Set (EuclideanSpace ℝ (Fin d))))
    (hρ_sum : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ∑ j : Fin N, ρ j x = 1)
    (hfinU : ∀ j, volume ((W j ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    {r : Fin N} {ψ : Fin N → ∀ j : Fin N, 𝓓(W j ⊓ Ω, ℝ)}
    (hψ_int : ∀ m j : Fin N, ∫ x : EuclideanSpace ℝ (Fin d), ψ m j x =
      (if j = r then (1 : ℝ) else 0) - (if j = m then (1 : ℝ) else 0))
    {g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hg0 : intL2L Ω hbdd.measure_lt_top g = 0) (j : Fin N) :
    ∫ x in ((W j ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))),
      (gluedPieceL2 hρ_smooth hρ_supp hfinU ψ j g : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
  classical
  rw [← intL2L_apply (W j ⊓ Ω) (hfinU j)]
  simp only [gluedPieceL2, add_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_sum, map_smul, smul_eq_mul,
    intL2L_testFunctionLp, hψ_int]
  change gluedMassL hρ_smooth hρ_supp hfinU j g + ∑ m : Fin N,
    gluedMassL hρ_smooth hρ_supp hfinU m g *
      ((if j = r then (1 : ℝ) else 0) - (if j = m then (1 : ℝ) else 0)) = 0
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_gluedMassL hbdd hρ_smooth hρ_supp hρ_sum hfinU g, hg0, zero_mul, zero_sub]
  have hdiag : ∑ m : Fin N,
      gluedMassL hρ_smooth hρ_supp hfinU m g * (if j = m then (1 : ℝ) else 0) =
      gluedMassL hρ_smooth hρ_supp hfinU j g := by
    have : ∀ m : Fin N,
        gluedMassL hρ_smooth hρ_supp hfinU m g * (if j = m then (1 : ℝ) else 0) =
          if m = j then gluedMassL hρ_smooth hρ_supp hfinU m g else 0 := fun m ↦ by
      by_cases hm : m = j
      · subst hm; simp
      · simp [hm, Ne.symm hm]
    simp_rw [this]
    simp
  rw [hdiag, add_neg_cancel]

private lemma value_gluedPieceWkp0 {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {W : Fin N → Opens (EuclideanSpace ℝ (Fin d))}
    {ρ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_smooth : ∀ j, ContDiff ℝ ∞ (ρ j))
    (hρ_supp : ∀ j, tsupport (ρ j) ⊆ (W j : Set (EuclideanSpace ℝ (Fin d))))
    (hfinU : ∀ j, volume ((W j ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (ψ : Fin N → ∀ j : Fin N, 𝓓(W j ⊓ Ω, ℝ)) (k : ℕ) (j : Fin N)
    (g : Wkp0 volume Ω 2 k) :
    Wkp.value k (gluedPieceWkp0 hρ_smooth hρ_supp hfinU ψ k j g : Wkp volume (W j ⊓ Ω) 2 k) =
      gluedPieceL2 hρ_smooth hρ_supp hfinU ψ j (Wkp.value k (g : Wkp volume Ω 2 k)) := by
  rw [← Wkp.valueL_apply]
  simp only [gluedPieceWkp0, gluedPieceL2, add_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul_of_tower, map_add, map_sum, map_smul,
    Wkp0.coe_ofTestFunctionₗ, Wkp.valueL_apply, Wkp.value_ofTestFunctionₗ]
  rw [value_locWkp0L hbdd (hρ_smooth j) (hρ_supp j) k g]

private lemma exists_partition_of_unity_closure {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {W : Fin N → Opens (EuclideanSpace ℝ (Fin d))}
    (hcover : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      ⋃ j : Fin N, (W j : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ ρ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ j, ContDiff ℝ ∞ (ρ j)) ∧
      (∀ j, tsupport (ρ j) ⊆ (W j : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ∑ j : Fin N, ρ j x = 1) := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ, EuclideanSpace ℝ (Fin d)) isClosed_closure
    (fun j : Fin N ↦ (W j : Set (EuclideanSpace ℝ (Fin d)))) (fun j ↦ (W j).isOpen) hcover
  refine ⟨fun j ↦ ρ j, fun j ↦ (ρ j).contMDiff.contDiff, fun j ↦ hρ j, fun x hx ↦ ?_⟩
  rw [← ρ.sum_eq_one hx, finsum_eq_sum_of_fintype]

private def gluedB {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {W : Fin N → Opens (EuclideanSpace ℝ (Fin d))}
    {ρ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_smooth : ∀ j, ContDiff ℝ ∞ (ρ j))
    (hρ_supp : ∀ j, tsupport (ρ j) ⊆ (W j : Set (EuclideanSpace ℝ (Fin d))))
    (hfinU : ∀ j, volume ((W j ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (ψ : Fin N → ∀ j : Fin N, 𝓓(W j ⊓ Ω, ℝ))
    (B0 : ∀ j : Fin N,
      Lp ℝ 2 (volume.restrict ((W j ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] SobolevH10Vec (W j ⊓ Ω)) :
    l2ZeroMeanSubmodule Ω →L[ℝ] SobolevH10Vec Ω :=
  (∑ j : Fin N,
      (extVecH10 (inf_le_right : W j ⊓ Ω ≤ Ω)).comp
        ((B0 j).comp (gluedPieceL2 hρ_smooth hρ_supp hfinU ψ j))).comp
    (l2ZeroMeanSubmodule Ω).subtypeL

private def gluedBk {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {W : Fin N → Opens (EuclideanSpace ℝ (Fin d))}
    {ρ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_smooth : ∀ j, ContDiff ℝ ∞ (ρ j))
    (hρ_supp : ∀ j, tsupport (ρ j) ⊆ (W j : Set (EuclideanSpace ℝ (Fin d))))
    (hfinU : ∀ j, volume ((W j ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (ψ : Fin N → ∀ j : Fin N, 𝓓(W j ⊓ Ω, ℝ))
    (Bk : ∀ (j : Fin N) (k : ℕ),
      Wkp0 volume (W j ⊓ Ω) 2 k →L[ℝ] SobolevH0kVec (W j ⊓ Ω) (k + 1))
    (k : ℕ) : Wkp0 volume Ω 2 k →L[ℝ] SobolevH0kVec Ω (k + 1) :=
  ∑ j : Fin N,
    (extVecH0k (inf_le_right : W j ⊓ Ω ≤ Ω) (k + 1)).comp
      ((Bk j k).comp (gluedPieceWkp0 hρ_smooth hρ_supp hfinU ψ k j))

private lemma sobolevDivH10L_gluedB {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {W : Fin N → Opens (EuclideanSpace ℝ (Fin d))}
    {ρ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_smooth : ∀ j, ContDiff ℝ ∞ (ρ j))
    (hρ_supp : ∀ j, tsupport (ρ j) ⊆ (W j : Set (EuclideanSpace ℝ (Fin d))))
    (hρ_sum : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ∑ j : Fin N, ρ j x = 1)
    (hfinU : ∀ j, volume ((W j ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    {r : Fin N} {ψ : Fin N → ∀ j : Fin N, 𝓓(W j ⊓ Ω, ℝ)}
    (hψ_sum : ∀ m : Fin N, ∑ j : Fin N, TestFunction.monoCLM ℝ (ψ m j) = (0 : 𝓓(Ω, ℝ)))
    (hψ_int : ∀ m j : Fin N, ∫ x : EuclideanSpace ℝ (Fin d), ψ m j x =
      (if j = r then (1 : ℝ) else 0) - (if j = m then (1 : ℝ) else 0))
    (B0 : ∀ j : Fin N,
      Lp ℝ 2 (volume.restrict ((W j ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] SobolevH10Vec (W j ⊓ Ω))
    (hB0_div : ∀ (j : Fin N)
      (f : Lp ℝ 2 (volume.restrict ((W j ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))))),
      ∫ x in ((W j ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))),
          (f : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 →
        sobolevDivH10L (B0 j f) = f)
    (g : l2ZeroMeanSubmodule Ω) :
    sobolevDivH10L (gluedB hρ_smooth hρ_supp hfinU ψ B0 g) =
      (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) := by
  have hg0 : intL2L Ω hbdd.measure_lt_top
      (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) = 0 := by
    rw [intL2L_apply]
    exact (mem_l2ZeroMeanSubmodule_iff_of_measure_lt_top hbdd.measure_lt_top g.val).mp g.property
  simp only [gluedB, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    FunLike.coe_sum, Finset.sum_apply, map_sum]
  have hterm : ∀ j : Fin N,
      sobolevDivH10L (extVecH10 (inf_le_right : W j ⊓ Ω ≤ Ω)
          (B0 j (gluedPieceL2 hρ_smooth hρ_supp hfinU ψ j g.val))) =
        extendByZeroLpₗᵢ ℝ volume (W j ⊓ Ω).isOpen.measurableSet.nullMeasurableSet
          (SetLike.coe_subset_coe.mpr inf_le_right)
          (gluedPieceL2 hρ_smooth hρ_supp hfinU ψ j g.val) := fun j ↦ by
    rw [sobolevDivH10L_extVecH10 (inf_le_right : W j ⊓ Ω ≤ Ω),
      hB0_div j _ (gluedPieceL2_zeroMean hbdd hρ_smooth hρ_supp hρ_sum hfinU hψ_int hg0 j)]
  simp_rw [hterm]
  exact sum_extendByZero_gluedPieceL2 hbdd hρ_smooth hρ_supp hρ_sum hfinU hψ_sum g.val

private lemma gluedBk_apply_coord {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {W : Fin N → Opens (EuclideanSpace ℝ (Fin d))}
    {ρ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_smooth : ∀ j, ContDiff ℝ ∞ (ρ j))
    (hρ_supp : ∀ j, tsupport (ρ j) ⊆ (W j : Set (EuclideanSpace ℝ (Fin d))))
    (hfinU : ∀ j, volume ((W j ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (ψ : Fin N → ∀ j : Fin N, 𝓓(W j ⊓ Ω, ℝ))
    (Bk : ∀ (j : Fin N) (k : ℕ),
      Wkp0 volume (W j ⊓ Ω) 2 k →L[ℝ] SobolevH0kVec (W j ⊓ Ω) (k + 1))
    (k : ℕ) (g : Wkp0 volume Ω 2 k) (i : Fin d) :
    (wkp0CastLEL (show 1 ≤ k + 1 by omega)
        (gluedBk hρ_smooth hρ_supp hfinU ψ Bk k g i) : Wkp volume Ω 2 1) =
      ∑ j : Fin N, (wkp0CastLEL (show 1 ≤ k + 1 by omega)
        (Wkp0.extendByZeroₗᵢ (inf_le_right : W j ⊓ Ω ≤ Ω) (k + 1)
          (Bk j k (gluedPieceWkp0 hρ_smooth hρ_supp hfinU ψ k j g) i)) :
        Wkp volume Ω 2 1) := by
  simp only [gluedBk, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply]
  rw [piLp_finset_sum_apply, map_sum, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [extVecH0k_apply]

private lemma w1p0_coe_sum {ι : Type*} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (s : Finset ι) (f : ι → W1p0 volume Ω 2) :
    ((∑ j ∈ s, f j : W1p0 volume Ω 2) : W1p volume Ω 2) = ∑ j ∈ s, (f j : W1p volume Ω 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add, ih]

private lemma gluedB_apply_coord {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {W : Fin N → Opens (EuclideanSpace ℝ (Fin d))}
    {ρ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_smooth : ∀ j, ContDiff ℝ ∞ (ρ j))
    (hρ_supp : ∀ j, tsupport (ρ j) ⊆ (W j : Set (EuclideanSpace ℝ (Fin d))))
    (hfinU : ∀ j, volume ((W j ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (ψ : Fin N → ∀ j : Fin N, 𝓓(W j ⊓ Ω, ℝ))
    (B0 : ∀ j : Fin N,
      Lp ℝ 2 (volume.restrict ((W j ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] SobolevH10Vec (W j ⊓ Ω))
    (g : l2ZeroMeanSubmodule Ω) (i : Fin d) :
    (gluedB hρ_smooth hρ_supp hfinU ψ B0 g i : W1p volume Ω 2) =
      ∑ j : Fin N, (W1p0.extendByZeroL (inf_le_right : W j ⊓ Ω ≤ Ω)
        (B0 j (gluedPieceL2 hρ_smooth hρ_supp hfinU ψ j g.val) i) : W1p volume Ω 2) := by
  have h1 : gluedB hρ_smooth hρ_supp hfinU ψ B0 g i =
      ∑ j : Fin N, W1p0.extendByZeroL (inf_le_right : W j ⊓ Ω ≤ Ω)
        (B0 j (gluedPieceL2 hρ_smooth hρ_supp hfinU ψ j g.val) i) := by
    simp only [gluedB, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      FunLike.coe_sum, Finset.sum_apply]
    rw [piLp_finset_sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ extVecH10_apply _ _ _
  rw [h1]
  exact w1p0_coe_sum _ _

private lemma gluedBk_compat {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {W : Fin N → Opens (EuclideanSpace ℝ (Fin d))}
    {ρ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_smooth : ∀ j, ContDiff ℝ ∞ (ρ j))
    (hρ_supp : ∀ j, tsupport (ρ j) ⊆ (W j : Set (EuclideanSpace ℝ (Fin d))))
    (hfinU : ∀ j, volume ((W j ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (ψ : Fin N → ∀ j : Fin N, 𝓓(W j ⊓ Ω, ℝ))
    (B0 : ∀ j : Fin N,
      Lp ℝ 2 (volume.restrict ((W j ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] SobolevH10Vec (W j ⊓ Ω))
    (Bk : ∀ (j : Fin N) (k : ℕ),
      Wkp0 volume (W j ⊓ Ω) 2 k →L[ℝ] SobolevH0kVec (W j ⊓ Ω) (k + 1))
    (hB_compat : ∀ (j : Fin N) (k : ℕ) (f : Wkp0 volume (W j ⊓ Ω) 2 k) (i : Fin d),
      (wkp0CastLEL (show 1 ≤ k + 1 by omega) (Bk j k f i) : Wkp volume (W j ⊓ Ω) 2 1) =
        (B0 j (Wkp.value k (f : Wkp volume (W j ⊓ Ω) 2 k)) i : W1p volume (W j ⊓ Ω) 2))
    (k : ℕ) (g : Wkp0 volume Ω 2 k)
    (hg : Wkp.value k (g : Wkp volume Ω 2 k) ∈ l2ZeroMeanSubmodule Ω) (i : Fin d) :
    (wkp0CastLEL (show 1 ≤ k + 1 by omega)
        (gluedBk hρ_smooth hρ_supp hfinU ψ Bk k g i) : Wkp volume Ω 2 1) =
      (gluedB hρ_smooth hρ_supp hfinU ψ B0 ⟨Wkp.value k (g : Wkp volume Ω 2 k), hg⟩ i :
        W1p volume Ω 2) := by
  rw [gluedBk_apply_coord, gluedB_apply_coord]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← value_gluedPieceWkp0 hbdd hρ_smooth hρ_supp hfinU ψ k j g]
  exact wkp0CastLEL_extendByZeroₗᵢ_eq (inf_le_right : W j ⊓ Ω ≤ Ω) k
    (hB_compat j k (gluedPieceWkp0 hρ_smooth hρ_supp hfinU ψ k j g) i)

private lemma exists_glued_cover_data (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ (N : ℕ) (W : Fin N → Opens (EuclideanSpace ℝ (Fin d)))
      (ρ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
      (r : Fin N) (ψ : Fin N → ∀ j : Fin N, 𝓓(W j ⊓ Ω, ℝ))
      (cU : Fin N → EuclideanSpace ℝ (Fin d)) (rU : Fin N → ℝ),
      (∀ j, ContDiff ℝ ∞ (ρ j)) ∧
      (∀ j, tsupport (ρ j) ⊆ (W j : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ∑ j : Fin N, ρ j x = 1) ∧
      (∀ j, Bornology.IsBounded ((W j ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d)))) ∧
      (∀ j, volume ((W j ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) < ⊤) ∧
      (∀ j, IsStarShapedWrtBall ((W j ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) (cU j) (rU j)) ∧
      (∀ m : Fin N, ∑ j : Fin N, TestFunction.monoCLM ℝ (ψ m j) = (0 : 𝓓(Ω, ℝ))) ∧
      (∀ m j : Fin N, ∫ x : EuclideanSpace ℝ (Fin d), ψ m j x =
        (if j = r then (1 : ℝ) else 0) - (if j = m then (1 : ℝ) else 0)) := by
  have hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1
  obtain ⟨N, W, hN, hcover, hstar_ex⟩ := exists_finite_starShaped_cover hd hΩ hconn
  have hU_le : ∀ j : Fin N, (W j ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) ≤ Ω :=
    fun _ ↦ inf_le_right
  have hbddU : ∀ j : Fin N,
      Bornology.IsBounded ((W j ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) :=
    fun j ↦ hbdd.subset (SetLike.coe_subset_coe.mpr (hU_le j))
  have hfinU : ∀ j : Fin N,
      volume ((W j ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
    fun j ↦ (hbddU j).measure_lt_top
  choose cU rU hstarU using hstar_ex
  have hU_ne : ∀ j : Fin N,
      ((W j ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
    fun j ↦ ⟨cU j, (hstarU j).ball_subset (mem_ball_self (hstarU j).pos)⟩
  have hΩ_cover : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      ⋃ j : Fin N, ((W j ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover (subset_closure hx))
    exact mem_iUnion.mpr ⟨j, hj, hx⟩
  obtain ⟨ρ, hρ_smooth, hρ_supp, hρ_sum⟩ := exists_partition_of_unity_closure hcover
  obtain ⟨ψ, hψ_sum, hψ_int⟩ :=
    exists_massTransfer_testFunctions hN hconn hU_le hU_ne hΩ_cover
  exact ⟨N, W, ρ, ⟨0, hN⟩, ψ, cU, rU, hρ_smooth, hρ_supp, hρ_sum, hbddU, hfinU, hstarU,
    hψ_sum, hψ_int⟩

/-- **Global Bogovskii divergence right-inverse on a connected bounded Lipschitz domain**:
glues star-shaped Bogovskii operators via a smooth partition of unity and connectedness-graph mass
transfer to obtain `B : L²₀(Ω) →L[ℝ] H¹₀(Ω; ℝ^d)` satisfying `div (B g) = g` and mapping
`W^{k,2}_0(Ω) ∩ L²₀(Ω)` boundedly into `H^{k+1}_0(Ω; ℝ^d)` compatibly for every `k : ℕ`. -/
theorem exists_bogovskii_boundedLipschitz (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ B : l2ZeroMeanSubmodule Ω →L[ℝ] SobolevH10Vec Ω,
      (∀ g : l2ZeroMeanSubmodule Ω,
        sobolevDivH10L (B g) =
          (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) ∧
      ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ (g : Wkp0 volume Ω 2 k)
          (hg : Wkp.value k (g : Wkp volume Ω 2 k) ∈ l2ZeroMeanSubmodule Ω),
          ∃ u : SobolevH0kVec Ω (k + 1),
            (∀ i : Fin d,
              (wkp0CastLEL (show 1 ≤ k + 1 by omega) (u i) : Wkp volume Ω 2 1) =
                (B ⟨Wkp.value k (g : Wkp volume Ω 2 k), hg⟩ i : W1p volume Ω 2)) ∧
            ‖u‖ ≤ C * ‖g‖ := by
  have hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1
  rcases exists_glued_cover_data hd hΩ hconn with
    ⟨N, W, ρ, r, ψ, cU, rU, hρ_smooth, hρ_supp, hρ_sum, hbddU, hfinU, hstarU, hψ_sum, hψ_int⟩
  choose B0 Bk hB0_div hB_compat using
    fun j : Fin N ↦ exists_bogovskii_starShaped hd (hbddU j) (hstarU j)
  refine ⟨gluedB hρ_smooth hρ_supp hfinU ψ B0,
    sobolevDivH10L_gluedB hbdd hρ_smooth hρ_supp hρ_sum hfinU hψ_sum hψ_int B0 hB0_div,
    fun k ↦ ⟨‖gluedBk hρ_smooth hρ_supp hfinU ψ Bk k‖ + 1, by positivity, fun g hg ↦
      ⟨gluedBk hρ_smooth hρ_supp hfinU ψ Bk k g,
        gluedBk_compat hbdd hρ_smooth hρ_supp hfinU ψ B0 Bk hB_compat k g hg,
        ((gluedBk hρ_smooth hρ_supp hfinU ψ Bk k).le_opNorm g).trans
          (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg g))⟩⟩⟩

end GlobalGluing

end TauCeti.PDE
