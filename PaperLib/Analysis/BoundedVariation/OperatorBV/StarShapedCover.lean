/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.BogovskiiKernel
public import PaperLib.Analysis.OperatorBV.OperatorSobolev

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Star-Shaped Covers, Korn Gluing, and Smooth Approximation in $W^{\mathbb{A}, p}$

This module provides three foundational tools for operator Sobolev spaces $W^{\mathbb{A}, p}$
under standard Lean axioms:

1. **Finite star-shaped open covers**
   (`PaperLib.OperatorBV.exists_finite_starShaped_cover_isBoundedLipschitzDomain`): every bounded
   Lipschitz domain $\Omega \subseteq \mathbb{R}^d$ ($d > 0$), without any connectedness assumption,
   admits a finite open cover by bounded subdomains $U_\nu \subseteq \Omega$, each star-shaped with
   respect to an open ball.
2. **Finite open-cover gluing for Korn embeddings**
   (`PaperLib.OperatorBV.wap_korn_embedding_of_finite_open_cover`): local $W^{\mathbb{A}, p}
   \hookrightarrow W^{1, p}$ bounds on a finite open cover glue via a smooth partition of unity to a
   global bound on $\Omega = \bigcup_\nu U_\nu$.
3. **Smooth compactly supported approximation on star-shaped domains**
   (`PaperLib.OperatorBV.exists_smooth_compactSupport_approx_starShaped`): on any bounded open set
   $U \subseteq \mathbb{R}^d$ star-shaped with respect to a ball and any $1 \le p < \infty$, every
   $u \in W^{\mathbb{A}, p}(U)$ is approximated in the $W^{\mathbb{A}, p}(U)$-norm by functions
   $v_n \in C^\infty_c(\mathbb{R}^d; V)$.

## Main declarations

* `PaperLib.OperatorBV.exists_finite_starShaped_cover_isBoundedLipschitzDomain`
* `PaperLib.OperatorBV.wap_korn_embedding_of_finite_open_cover`
* `PaperLib.OperatorBV.exists_smooth_compactSupport_approx_starShaped`

## References

* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace TauCeti
open TauCeti.PDE
open scoped ContDiff Convolution Distributions ENNReal InnerProductSpace Manifold NNReal Real
open scoped Topology

open OperatorBV

namespace PaperLib.OperatorBV

/-! ### Section 1: Finite Star-Shaped Open Cover of a Bounded Lipschitz Domain -/

section StarShapedCover

private lemma isStarShapedWrtBall_ball {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 < r) : IsStarShapedWrtBall (ball x₀ r) x₀ (r / 2) :=
  isStarShapedWrtBall_iff.mpr ⟨by linarith, ball_subset_ball (by linarith), fun _ hy _ hz _ ht ↦
    convex_ball x₀ r hy (ball_subset_ball (by linarith) hz)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 _)⟩

private lemma exists_starShaped_nhds_lipschitzChart {d : ℕ} {E : Type*} [NormedAddCommGroup E]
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
  let W : Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨e ⁻¹' TauCeti.normalCylinder a b', (TauCeti.isOpen_normalCylinder a b').preimage e.continuous⟩
  let c' : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((3 / 4 : ℝ) * a, (0 : E))
  let c : EuclideanSpace ℝ (Fin d) := e.symm c'
  let ρ : ℝ := min (b' / 2) (a / (8 * ((L : ℝ) + 1)))
  have hρ : 0 < ρ := lt_min (by linarith) (div_pos ha (by positivity))
  have hρ_b : ρ ≤ b' / 2 := min_le_left _ _
  have hρ_a : ρ ≤ a / (8 * ((L : ℝ) + 1)) := min_le_right _ _
  have hρ_a8 : ρ ≤ a / 8 := hρ_a.trans <| by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [L.coe_nonneg]
  have hLmul {t : ℝ} (ht : t ≤ a / (8 * ((L : ℝ) + 1))) : (L : ℝ) * t ≤ a / 8 := by
    calc (L : ℝ) * t ≤ (L : ℝ) * (a / (8 * ((L : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left ht L.coe_nonneg
      _ = ((L : ℝ) / ((L : ℝ) + 1)) * (a / 8) := by field_simp
      _ ≤ 1 * (a / 8) := by gcongr; exact (div_le_one hL1).2 (by linarith)
      _ = a / 8 := one_mul _
  have hLρ : (L : ℝ) * ρ ≤ a / 8 := hLmul hρ_a
  have hLb' : (L : ℝ) * b' ≤ a / 8 := hLmul (min_le_right _ _)
  have hball_coords : ∀ z ∈ ball c ρ,
      (5 / 8 : ℝ) * a < (e z).fst ∧ (e z).fst < (7 / 8 : ℝ) * a ∧ ‖(e z).snd‖ < ρ := by
    intro z hz
    have hdist : ‖e z - c'‖ < ρ := by
      rw [← dist_eq_norm]; simpa [c, Metric.mem_ball] using (e.isometry.dist_eq z c).trans_lt hz
    have hsq := WithLp.prod_norm_sq_eq_of_L2 (e z - c')
    have hfst : |(e z).fst - (3 / 4 : ℝ) * a| < ρ := by
      have hle : ‖(e z - c').fst‖ ≤ ‖e z - c'‖ := by
        nlinarith [sq_nonneg ‖(e z - c').snd‖, norm_nonneg (e z - c'), norm_nonneg (e z - c').fst]
      simpa [c', Real.norm_eq_abs] using hle.trans_lt hdist
    have hsnd : ‖(e z).snd‖ < ρ := by
      have hle : ‖(e z - c').snd‖ ≤ ‖e z - c'‖ := by
        nlinarith [sq_nonneg ‖(e z - c').fst‖, norm_nonneg (e z - c'), norm_nonneg (e z - c').snd]
      simpa [c'] using hle.trans_lt hdist
    rw [abs_lt] at hfst; exact ⟨by linarith, by linarith, hsnd⟩
  have hball_sub : ball c ρ ⊆ (W : Set (EuclideanSpace ℝ (Fin d))) ∩ Ω := by
    intro z hz
    obtain ⟨hfst1, hfst2, hsnd⟩ := hball_coords z hz
    have hzW : e z ∈ TauCeti.normalCylinder a b' :=
      (TauCeti.mem_normalCylinder).mpr ⟨by linarith, by linarith, by linarith⟩
    have hlip := hchart.lipschitzWith.dist_le_mul (e z).snd 0
    rw [hchart.apply_zero, Real.dist_eq, sub_zero, dist_zero_right] at hlip
    have hφz := hlip.trans ((mul_le_mul_of_nonneg_left hsnd.le L.coe_nonneg).trans hLρ)
    exact ⟨hzW, (hchart.mem_iff (TauCeti.normalCylinder_mono le_rfl hb'_le hzW)).2
      (by linarith [(abs_le.mp hφz).2])⟩
  refine ⟨W, c, ρ, by
      change e x₀ ∈ TauCeti.normalCylinder a b'
      rw [hx₀]; exact TauCeti.zero_mem_normalCylinder ha hb',
    isStarShapedWrtBall_iff.mpr ⟨hρ, hball_sub, fun y ⟨hyW, hyΩ⟩ z hz t ht ↦ ?_⟩⟩
  obtain ⟨hfst1, hfst2, hsnd_ρ⟩ := hball_coords z hz
  have hsnd_u : ‖(e z).snd‖ < b' / 2 := hsnd_ρ.trans_le hρ_b
  obtain ⟨hv1, hv2, hvsnd⟩ := (TauCeti.mem_normalCylinder).mp hyW
  have hv_gt : φ (e y).snd < (e y).fst :=
    (hchart.mem_iff (TauCeti.normalCylinder_mono le_rfl hb'_le hyW)).1 hyΩ
  have hline : e ((1 - t) • y + t • z) = (1 - t) • e y + t • e z := by
    simpa [AffineMap.lineMap_apply_module, add_comm] using e.toAffineMap.apply_lineMap y z t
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
        ≤ (1 - t) * ‖(e y).snd‖ + t * ‖(e z).snd‖ := by
          simpa [norm_smul, Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht0] using
            norm_add_le ((1 - t) • (e y).snd) (t • (e z).snd)
      _ < b' := by
          have hzu : ‖(e z).snd‖ < b' := by linarith
          rcases eq_or_lt_of_le ht0 with rfl | _
          · simpa using hvsnd
          · nlinarith
  refine ⟨hwW, (hchart.mem_iff (TauCeti.normalCylinder_mono le_rfl hb'_le hwW)).2 ?_⟩
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simpa [hw_fst, hw_snd] using hv_gt
  · have hφv : φ (e y).snd ≤ a / 8 := by
      have hlip := hchart.lipschitzWith.dist_le_mul (e y).snd 0
      rw [hchart.apply_zero, Real.dist_eq, sub_zero, dist_zero_right] at hlip
      exact (abs_le.mp (hlip.trans
        ((mul_le_mul_of_nonneg_left hvsnd.le L.coe_nonneg).trans hLb'))).2
    have hnorm_diff : ‖(e ((1 - t) • y + t • z)).snd - (e y).snd‖ ≤ t * (3 / 2 * b') := by
      rw [show (e ((1 - t) • y + t • z)).snd - (e y).snd = t • ((e z).snd - (e y).snd) by
            rw [hw_snd, sub_smul, one_smul, smul_sub]; abel,
        norm_smul, Real.norm_of_nonneg ht0]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) ht0
    have hφ_diff : φ (e ((1 - t) • y + t • z)).snd - φ (e y).snd ≤ (3 / 16 : ℝ) * t * a := by
      have hlip := hchart.lipschitzWith.dist_le_mul (e ((1 - t) • y + t • z)).snd (e y).snd
      rw [Real.dist_eq, dist_eq_norm] at hlip
      calc φ (e ((1 - t) • y + t • z)).snd - φ (e y).snd
          ≤ (L : ℝ) * ‖(e ((1 - t) • y + t • z)).snd - (e y).snd‖ := (le_abs_self _).trans hlip
        _ ≤ (L : ℝ) * (t * (3 / 2 * b')) := mul_le_mul_of_nonneg_left hnorm_diff L.coe_nonneg
        _ = (3 / 2 : ℝ) * t * ((L : ℝ) * b') := by ring
        _ ≤ (3 / 2 : ℝ) * t * (a / 8) := by nlinarith
        _ = (3 / 16 : ℝ) * t * a := by ring
    rw [hw_fst]; nlinarith

/-- **Finite star-shaped open cover of any bounded Lipschitz domain**: without any connectedness
assumption, every bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`) is a finite union of bounded open
subdomains `U ν ≤ Ω`, each star-shaped with respect to an open ball `ball (c ν) (r ν)`. -/
theorem exists_finite_starShaped_cover_isBoundedLipschitzDomain {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ (m : ℕ) (U : Fin m → Opens (EuclideanSpace ℝ (Fin d)))
      (c : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m → ℝ),
      (∀ ν, U ν ≤ Ω) ∧
      (Ω : Set (EuclideanSpace ℝ (Fin d))) = ⋃ ν : Fin m, (U ν : Set (EuclideanSpace ℝ (Fin d))) ∧
      (∀ ν, Bornology.IsBounded (U ν : Set (EuclideanSpace ℝ (Fin d)))) ∧
      ∀ ν, TauCeti.PDE.IsStarShapedWrtBall (U ν : Set (EuclideanSpace ℝ (Fin d))) (c ν) (r ν) := by
  classical
  have hbdd := (isBoundedLipschitzDomain_iff.mp hΩ).1
  obtain ⟨L, hLD, _⟩ := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  have hAt : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomainAtWith
        (E := EuclideanSpace ℝ (Fin (d - 1))) L x :=
    ((Set.isLipschitzDomainWith_image_iff (euclideanSplitEquiv hd).toAffineIsometryEquiv).mp hLD).2
  have hbdry_ex : ∀ x : frontier (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∃ (W : Opens (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d)) (ρ : ℝ),
        (x : EuclideanSpace ℝ (Fin d)) ∈ W ∧
        IsStarShapedWrtBall ((W : Set (EuclideanSpace ℝ (Fin d))) ∩ Ω) c ρ := fun x ↦ by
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
  have hK_cpt : IsCompact K := isCompact_of_isClosed_isBounded
    (isClosed_closure.sdiff (isOpen_biUnion fun x _ ↦ (Wb x).isOpen))
      (hbdd.closure.subset sdiff_subset)
  have hK_sub : K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) := fun y hy ↦ by
    by_contra hyΩ; exact hy.2 (ht₁ ⟨hy.1, by rwa [Ω.isOpen.interior_eq]⟩)
  choose ri hri_pos hri_sub using fun y : K ↦ Metric.isOpen_iff.mp Ω.isOpen y.val
      (hK_sub y.property)
  obtain ⟨t₂, ht₂⟩ := hK_cpt.elim_finite_subcover
    (fun y : K ↦ ball (y : EuclideanSpace ℝ (Fin d)) (ri y)) (fun _ ↦ isOpen_ball)
    (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (hri_pos ⟨y, hy⟩)⟩)
  let e₁ : Fin t₁.card ≃ t₁ := t₁.equivFin.symm
  let e₂ : Fin t₂.card ≃ t₂ := t₂.equivFin.symm
  let W : Fin (t₁.card + t₂.card) → Opens (EuclideanSpace ℝ (Fin d)) :=
    Fin.addCases (fun i ↦ Wb (e₁ i).val) (fun j ↦ ⟨ball (e₂ j).val.val (ri
        (e₂ j).val), isOpen_ball⟩)
  have hcover : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      ⋃ k, (W k : Set (EuclideanSpace ℝ (Fin d))) := fun y hy ↦ by
    by_cases hy₁ : y ∈ ⋃ x ∈ t₁, (Wb x : Set (EuclideanSpace ℝ (Fin d)))
    · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp hy₁
      exact mem_iUnion.mpr ⟨Fin.castAdd t₂.card (e₁.symm ⟨x, hx⟩), by
        simpa [W, Fin.addCases_left, e₁] using hyx⟩
    · obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (ht₂ ⟨hy, hy₁⟩)
      exact mem_iUnion.mpr ⟨Fin.natAdd t₁.card (e₂.symm ⟨z, hz⟩), by
        simpa [W, Fin.addCases_right, e₂] using hyz⟩
  refine ⟨t₁.card + t₂.card, fun k ↦ W k ⊓ Ω,
    Fin.addCases (fun i ↦ cb (e₁ i).val) (fun j ↦ (e₂ j).val.val),
    Fin.addCases (fun i ↦ ρb (e₁ i).val) (fun j ↦ ri (e₂ j).val / 2),
    fun _ ↦ inf_le_right, ?_, fun k ↦ hbdd.subset (inf_le_right : W k ⊓ Ω ≤ Ω), fun k ↦ ?_⟩
  · refine Subset.antisymm (fun y hy ↦ ?_) (iUnion_subset fun k ↦ (inf_le_right : W k ⊓ Ω ≤ Ω))
    obtain ⟨k, hyk⟩ := mem_iUnion.mp (hcover (subset_closure hy))
    exact mem_iUnion.mpr ⟨k, hyk, hy⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp only [W, Fin.addCases_left]; exact hWb_star (e₁ i).val
    · simp only [W, Fin.addCases_right]
      change IsStarShapedWrtBall
        (ball (e₂ j).val.val (ri (e₂ j).val) ∩ (Ω : Set (EuclideanSpace ℝ (Fin d))))
        (e₂ j).val.val (ri (e₂ j).val / 2)
      rw [inter_eq_left.mpr (hri_sub (e₂ j).val)]
      exact isStarShapedWrtBall_ball _ (hri_pos (e₂ j).val)

end StarShapedCover

/-! ### Section 2: Finite Open-Cover Gluing for Korn Embeddings -/

section KornGluing

private lemma wap_restrict_norm_le {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : E →L[ℝ] (V →L[ℝ] W)} {Ω U : Opens E} (hU : U ≤ Ω) {p : ℝ≥0∞}
    (u : WAp A volume Ω p) :
    ∃ u' : WAp A volume U p,
      (u' : E → V) =ᵐ[volume.restrict (U : Set E)] (u : E → V) ∧ ‖u'‖ ≤ ‖u‖ := by
  have hmeas : volume.restrict (U : Set E) ≤ volume.restrict (Ω : Set E) :=
    Measure.restrict_mono hU le_rfl
  have hg_mem : MemLp (u.weakDerivLp : E → W) p (volume.restrict (U : Set E)) :=
    (Lp.memLp u.weakDerivLp).mono_measure hmeas
  have hmem : MemWAp A volume U p (u : E → V) :=
    (memWAp_iff A volume U p (u : E → V)).mpr
      ⟨u.memLp.mono_measure hmeas, u.weakDerivLp,
        u.hasWeakFirstOrderDerivOn_weakDerivLp.mono hU, hg_mem⟩
  let u' : WAp A volume U p := WAp.ofFunction (u : E → V) hmem
  have hcoe : (u' : E → V) =ᵐ[volume.restrict (U : Set E)] (u : E → V) :=
    WAp.coeFn_ofFunction (u : E → V) hmem
  have hderiv : u'.weakDerivLp = hg_mem.toLp (u.weakDerivLp : E → W) :=
    u'.weakDerivLp_eq_of_hasWeakFirstOrderDerivOn
      ((u.hasWeakFirstOrderDerivOn_weakDerivLp.mono hU).congr_ae hcoe.symm EventuallyEq.rfl)
      hg_mem
  have hnorm_val : ‖u'.toLp‖ ≤ ‖u.toLp‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top u.toLp) ?_
    rw [eLpNorm_congr_ae hcoe]; exact eLpNorm_mono_measure _ hmeas
  have hnorm_der : ‖u'.weakDerivLp‖ ≤ ‖u.weakDerivLp‖ := by
    rw [hderiv, Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top u.weakDerivLp) ?_
    rw [eLpNorm_congr_ae hg_mem.coeFn_toLp]; exact eLpNorm_mono_measure _ hmeas
  exact ⟨u', hcoe, by rw [WAp.norm_def, WAp.norm_def]; exact add_le_add hnorm_val hnorm_der⟩

/-- **Finite open-cover gluing for Korn embeddings**: if every piece `U ν` of a finite open cover
of `Ω` admits a uniform linear Korn embedding `WAp A volume (U ν) p → W^{1,p}(U ν)`, then so does
`Ω`. -/
theorem wap_korn_embedding_of_finite_open_cover {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : E →L[ℝ] (V →L[ℝ] W)} {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {m : ℕ} (U : Fin m → Opens E)
    (hU_le : ∀ ν, U ν ≤ Ω)
    (hU_cov : (Ω : Set E) = ⋃ ν : Fin m, (U ν : Set E))
    (hKorn : ∀ ν : Fin m, ∃ C : ℝ, 0 < C ∧ ∀ u : WAp A volume (U ν) p,
      ∃ W_u : Fin (Module.finrank ℝ V) → TauCeti.W1p volume (U ν) p,
        (∀ j, (TauCeti.W1p.value (W_u j) : E → ℝ) =ᵐ[volume.restrict (U ν)]
          fun x ↦ ⟪stdOrthonormalBasis ℝ V j, u x⟫_ℝ) ∧
        ∀ j, ‖W_u j‖ ≤ C * ‖u‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : WAp A volume Ω p,
      ∃ W_u : Fin (Module.finrank ℝ V) → TauCeti.W1p volume Ω p,
        (∀ j, (TauCeti.W1p.value (W_u j) : E → ℝ) =ᵐ[volume.restrict Ω]
          fun x ↦ ⟪stdOrthonormalBasis ℝ V j, u x⟫_ℝ) ∧
        ∀ j, ‖W_u j‖ ≤ C * ‖u‖ := by
  classical
  let bV := stdOrthonormalBasis ℝ V
  choose Cloc hCloc_pos hCloc_est using hKorn
  refine ⟨1 + ∑ ν : Fin m, Cloc ν,
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun ν _ ↦ (hCloc_pos ν).le),
    fun u ↦ ?_⟩
  have hloc_ex (ν : Fin m) :
      ∃ W_loc : Fin (Module.finrank ℝ V) → TauCeti.W1p volume (U ν) p,
        (∀ j, (W1p.value (W_loc j) : E → ℝ) =ᵐ[volume.restrict (U ν)] fun x ↦ ⟪bV j, u x⟫_ℝ) ∧
        ∀ j, ‖W_loc j‖ ≤ Cloc ν * ‖u‖ := by
    obtain ⟨uν, huν_ae, huν_norm⟩ := wap_restrict_norm_le (hU_le ν) u
    obtain ⟨Wν, hWν_val, hWν_norm⟩ := hCloc_est ν uν
    exact ⟨Wν, fun j ↦ by filter_upwards [hWν_val j, huν_ae] with x h1 h2; rw [h1, h2],
      fun j ↦ (hWν_norm j).trans (mul_le_mul_of_nonneg_left huν_norm (hCloc_pos ν).le)⟩
  choose Wloc hWloc_val hWloc_norm using hloc_ex
  let D : Fin m → Set E := fun ν ↦ (U ν : Set E) \ ⋃ (μ : Fin m) (_ : μ < ν), (U μ : Set E)
  have hD_meas (ν : Fin m) : MeasurableSet (D ν) :=
    (U ν).isOpen.measurableSet.diff
      (MeasurableSet.iUnion fun μ ↦ MeasurableSet.iUnion fun _ ↦ (U μ).isOpen.measurableSet)
  have hD_sub (ν : Fin m) : D ν ⊆ (U ν : Set E) := sdiff_subset
  have hD_sub_Ω (ν : Fin m) : D ν ⊆ (Ω : Set E) := (hD_sub ν).trans (hU_le ν)
  have hD_disj : ∀ ⦃ν₁ ν₂ : Fin m⦄, ν₁ ≠ ν₂ → Disjoint (D ν₁) (D ν₂) := fun ν₁ ν₂ hne ↦
    Set.disjoint_left.mpr fun x h1 h2 ↦ by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact h2.2 (mem_iUnion₂.mpr ⟨ν₁, hlt, h1.1⟩)
      · exact h1.2 (mem_iUnion₂.mpr ⟨ν₂, hgt, h2.1⟩)
  have hD_cover : ∀ x ∈ (Ω : Set E), ∃ ν : Fin m, x ∈ D ν := fun x hx ↦ by
    have hex : (Finset.univ.filter fun ν : Fin m ↦ x ∈ (U ν : Set E)).Nonempty := by
      rw [hU_cov] at hx; obtain ⟨ν, hν⟩ := mem_iUnion.mp hx
      exact ⟨ν, Finset.mem_filter.mpr ⟨Finset.mem_univ ν, hν⟩⟩
    let ν₀ := (Finset.univ.filter fun ν : Fin m ↦ x ∈ (U ν : Set E)).min' hex
    refine ⟨ν₀, (Finset.mem_filter.mp (Finset.min'_mem _ hex)).2, fun hlt ↦ ?_⟩
    obtain ⟨μ, hμ_lt, hxμ⟩ := mem_iUnion₂.mp hlt
    exact not_lt_of_ge (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ μ, hxμ⟩)) hμ_lt
  have hcomp (j : Fin (Module.finrank ℝ V)) :
      ∃ Wj : TauCeti.W1p volume Ω p,
        (W1p.value Wj : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] (fun x ↦ ⟪bV j, u x⟫_ℝ) ∧
        ‖Wj‖ ≤ (1 + ∑ ν : Fin m, Cloc ν) * ‖u‖ := by
    let uj : E → ℝ := fun x ↦ ⟪bV j, u x⟫_ℝ
    have huj_mem : MemLp uj p (volume.restrict (Ω : Set E)) :=
      (innerSL ℝ (bV j)).comp_memLp u.toLp
    have huj_norm : ‖huj_mem.toLp uj‖ ≤ ‖u‖ := by
      refine le_trans ?_ (WAp.norm_toLp_le u)
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top u.toLp) ?_
      rw [eLpNorm_congr_ae huj_mem.coeFn_toLp]
      refine eLpNorm_mono huj_mem.aestronglyMeasurable fun x ↦ ?_
      simpa only [uj, Real.norm_eq_abs, bV.norm_eq_one, one_mul] using
        abs_real_inner_le_norm (bV j) (u x)
    let gloc : Fin m → E → E := fun ν ↦ (W1p.gradient (Wloc ν j) : E → E)
    have hoverlap (ν μ : Fin m) :
        gloc ν =ᵐ[volume.restrict ((U ν ⊓ U μ : Opens E) : Set E)] gloc μ := by
      have hν := ((W1p.hasWeakFDerivOn (Wloc ν j)).mono (inf_le_left : U ν ⊓ U μ ≤ U ν)).congr_ae
        ((hWloc_val ν j).filter_mono (ae_mono (Measure.restrict_mono inf_le_left le_rfl)))
      have hμ := ((W1p.hasWeakFDerivOn (Wloc μ j)).mono (inf_le_right : U ν ⊓ U μ ≤ U μ)).congr_ae
        ((hWloc_val μ j).filter_mono (ae_mono (Measure.restrict_mono inf_le_right le_rfl)))
      filter_upwards [hν.ae_eq hμ] with x hx
      exact (InnerProductSpace.toDual ℝ E).injective hx
    let g : E → E := fun x ↦ ∑ ν : Fin m, (D ν).indicator (gloc ν) x
    have hg_eq_loc (ν : Fin m) : g =ᵐ[volume.restrict (U ν : Set E)] gloc ν := by
      have hall : ∀ μ : Fin m, ∀ᵐ x ∂volume.restrict (U ν : Set E),
          x ∈ (U μ : Set E) → gloc μ x = gloc ν x := fun μ ↦ by
        have h := hoverlap μ ν
        rw [Filter.EventuallyEq, ae_restrict_iff' (U μ ⊓ U ν).isOpen.measurableSet] at h
        rw [ae_restrict_iff' (U ν).isOpen.measurableSet]
        filter_upwards [h] with x hx hxν hxμ; exact hx ⟨hxμ, hxν⟩
      filter_upwards [ae_restrict_mem (U ν).isOpen.measurableSet,
        Filter.eventually_all.mpr hall] with x hxν hμ
      obtain ⟨μ₀, hxμ₀⟩ := hD_cover x (hU_le ν hxν)
      have hsum : g x = gloc μ₀ x := by
        change ∑ μ : Fin m, (D μ).indicator (gloc μ) x = gloc μ₀ x
        rw [Finset.sum_eq_single μ₀]
        · exact Set.indicator_of_mem hxμ₀ _
        · intro μ _ hne
          exact Set.indicator_of_notMem (Set.disjoint_left.mp (hD_disj hne.symm) hxμ₀) _
        · intro h; exact absurd (Finset.mem_univ μ₀) h
      rw [hsum]; exact hμ μ₀ (hD_sub μ₀ hxμ₀)
    have hD_memLp (ν : Fin m) :
        MemLp ((D ν).indicator (gloc ν)) p (volume.restrict (Ω : Set E)) := by
      rw [memLp_indicator_iff_restrict (hD_meas ν).nullMeasurableSet,
        Measure.restrict_restrict_of_subset (hD_sub_Ω ν)]
      exact (Lp.memLp (W1p.gradient (Wloc ν j))).mono_measure
        (Measure.restrict_mono (hD_sub ν) le_rfl)
    have hD_norm_le (ν : Fin m) :
        ‖(hD_memLp ν).toLp ((D ν).indicator (gloc ν))‖ ≤ Cloc ν * ‖u‖ := by
      refine le_trans ?_ ((W1p.norm_gradient_le (Wloc ν j)).trans (hWloc_norm ν j))
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
      rw [eLpNorm_congr_ae (hD_memLp ν).coeFn_toLp,
        eLpNorm_indicator_eq_eLpNorm_restrict (hD_meas ν).nullMeasurableSet,
        Measure.restrict_restrict_of_subset (hD_sub_Ω ν)]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono (hD_sub ν) le_rfl)
    let gLp : Lp E p (volume.restrict (Ω : Set E)) :=
      ∑ ν : Fin m, (hD_memLp ν).toLp ((D ν).indicator (gloc ν))
    have hgLp_ae : (gLp : E → E) =ᵐ[volume.restrict (Ω : Set E)] g := by
      have hsum_ae (s : Finset (Fin m)) :
          ((∑ ν ∈ s, (hD_memLp ν).toLp ((D ν).indicator (gloc ν)) :
              Lp E p (volume.restrict (Ω : Set E))) : E → E) =ᵐ[volume.restrict (Ω : Set E)]
            fun x ↦ ∑ ν ∈ s, (D ν).indicator (gloc ν) x := by
        induction s using Finset.induction_on with
        | empty =>
          filter_upwards [Lp.coeFn_zero E p (volume.restrict (Ω : Set E))] with x hx
          simpa using hx
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add ((hD_memLp a).toLp ((D a).indicator (gloc a)))
            (∑ ν ∈ s, (hD_memLp ν).toLp ((D ν).indicator (gloc ν))),
            (hD_memLp a).coeFn_toLp, ih] with x h1 h2 h3
          rw [h1, Pi.add_apply, h2, h3, Finset.sum_insert ha]
      exact hsum_ae Finset.univ
    have hg_norm : ‖gLp‖ ≤ (∑ ν : Fin m, Cloc ν) * ‖u‖ := by
      rw [Finset.sum_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ ↦ hD_norm_le ν)
    have hweak : HasWeakFDerivOn volume Ω uj (fun x ↦ innerSL ℝ (g x)) := by
      have huj_loc : LocallyIntegrableOn uj Ω volume :=
        locallyIntegrableOn_of_locallyIntegrable_restrict (huj_mem.locallyIntegrable Fact.out)
      have hgv_loc (v : E) : LocallyIntegrableOn (fun x ↦ innerSL ℝ (g x) v) Ω volume :=
        locallyIntegrableOn_of_locallyIntegrable_restrict <|
          (((innerSLFlip ℝ v).comp_memLp gLp).ae_eq <| by
            filter_upwards [hgLp_ae] with x hx
            simp [hx, innerSL_apply_apply, innerSLFlip_apply_apply]).locallyIntegrable Fact.out
      refine TauCeti.hasWeakFDerivOn_iff.mpr fun v ↦
        TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr
          ⟨inferInstance, huj_loc, hgv_loc v, fun φ ↦ ?_⟩
      obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
        𝓘(ℝ, E) (isClosed_tsupport (φ : E → ℝ))
        (fun ν : Fin m ↦ (U ν : Set E)) (fun ν ↦ (U ν).isOpen)
        (by rw [← hU_cov]; exact φ.tsupport_subset)
      let φloc (ν : Fin m) : 𝓓(U ν, ℝ) :=
        ⟨fun x ↦ ρ ν x * φ x, (ρ ν).contMDiff.contDiff.mul φ.contDiff,
          φ.hasCompactSupport.mul_left,
          (tsupport_mul_subset_left (f := fun x ↦ ρ ν x) (g := φ)).trans (hρ ν)⟩
      have hsum_φ (x : E) : ∑ ν : Fin m, (φloc ν : E → ℝ) x = φ x := by
        change ∑ ν : Fin m, ρ ν x * φ x = φ x; rw [← Finset.sum_mul]
        by_cases hx : x ∈ tsupport (φ : E → ℝ)
        · rw [← finsum_eq_sum_of_fintype, ρ.sum_eq_one hx, one_mul]
        · simp [image_eq_zero_of_notMem_tsupport hx]
      have hsum_line (x : E) :
          ∑ ν : Fin m, lineDeriv ℝ (φloc ν : E → ℝ) x v = lineDeriv ℝ (φ : E → ℝ) x v := by
        have h := (HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin m)))
          fun ν _ ↦ ((φloc ν).contDiff.differentiable (by simp) x).hasFDerivAt).hasLineDerivAt v
        rw [show (fun y ↦ ∑ ν : Fin m, (φloc ν : E → ℝ) y) = (φ : E → ℝ) from funext hsum_φ] at h
        rw [h.lineDeriv, sum_apply]
        exact Finset.sum_congr rfl fun ν _ ↦
          ((φloc ν).contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
      have hloc_ibp (ν : Fin m) : ∫ x, lineDeriv ℝ (φloc ν : E → ℝ) x v • uj x =
          -∫ x, (φloc ν : E → ℝ) x • innerSL ℝ (g x) v := by
        have hwν : HasWeakLineDerivOn volume (U ν) uj (fun x ↦ innerSL ℝ (g x) v) v :=
          (((W1p.hasWeakFDerivOn (Wloc ν j)).hasWeakLineDerivOn v).congr_ae
            (hWloc_val ν j)).congr_ae_deriv <| by
              filter_upwards [hg_eq_loc ν] with x hx
              change innerSL ℝ (gloc ν x) v = innerSL ℝ (g x) v
              rw [hx]
        exact hwν.integral_lineDeriv_smul_eq_neg_integral_smul (φloc ν)
      calc ∫ x, lineDeriv ℝ (φ : E → ℝ) x v • uj x
          = ∫ x, ∑ ν : Fin m, lineDeriv ℝ (φloc ν : E → ℝ) x v • uj x := by
            congr 1 with x; rw [← hsum_line x, Finset.sum_smul]
        _ = ∑ ν : Fin m, ∫ x, lineDeriv ℝ (φloc ν : E → ℝ) x v • uj x :=
            integral_finsetSum Finset.univ fun ν _ ↦
              integrable_lineDeriv_smul_of_locallyIntegrableOn (huj_loc.mono_set (hU_le ν))
                (φloc ν) v
        _ = -∑ ν : Fin m, ∫ x, (φloc ν : E → ℝ) x • innerSL ℝ (g x) v := by
            rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun ν _ ↦ hloc_ibp ν
        _ = -∫ x, ∑ ν : Fin m, (φloc ν : E → ℝ) x • innerSL ℝ (g x) v := by
            rw [integral_finsetSum Finset.univ fun ν _ ↦
              (φloc ν).integrable_smul ((hgv_loc v).mono_set (hU_le ν))]
        _ = -∫ x, (φ : E → ℝ) x • innerSL ℝ (g x) v := by
            congr 1; congr 1 with x; rw [← hsum_φ x, Finset.sum_smul]
    let Wj : TauCeti.W1p volume Ω p := W1p.mk (huj_mem.toLp uj) gLp <|
      (hweak.congr_ae huj_mem.coeFn_toLp.symm).congr_ae_deriv
        (by filter_upwards [hgLp_ae] with x hx; rw [hx])
    refine ⟨Wj, by rw [W1p.value_mk]; exact huj_mem.coeFn_toLp, ?_⟩
    calc ‖Wj‖ ≤ ‖W1p.value Wj‖ + ‖W1p.gradient Wj‖ := W1p.norm_le_norm_value_add_norm_gradient Wj
      _ = ‖huj_mem.toLp uj‖ + ‖gLp‖ := by rw [W1p.value_mk, W1p.gradient_mk]
      _ ≤ ‖u‖ + (∑ ν : Fin m, Cloc ν) * ‖u‖ := add_le_add huj_norm hg_norm
      _ = (1 + ∑ ν : Fin m, Cloc ν) * ‖u‖ := by ring
  choose W_u hW_val hW_norm using hcomp
  exact ⟨W_u, hW_val, hW_norm⟩

end KornGluing

/-! ### Section 3: Smooth Compactly Supported Approximation on Star-Shaped Domains -/

section StarShapedApprox

private lemma starShaped_dilate_sub_mem {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ}
    (hstar : IsStarShapedWrtBall U x₀ r₀) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) (hy : ‖y‖ < (1 - lam) * r₀) :
    x₀ + lam • (x - y - x₀) ∈ U := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  let z : EuclideanSpace ℝ (Fin d) := x₀ - (lam / (1 - lam)) • y
  have hz : z ∈ ball x₀ r₀ := by
    rw [Metric.mem_ball, dist_eq_norm,
      show z - x₀ = -(lam / (1 - lam)) • y by simp [z, neg_smul],
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hlam0 h1lam)]
    have hlt := mul_lt_mul_of_pos_left hy (div_pos hlam0 h1lam)
    rw [show (lam / (1 - lam)) * ((1 - lam) * r₀) = lam * r₀ by field_simp [h1lam.ne']] at hlt
    exact hlt.trans (by nlinarith [hstar.pos])
  have hseg := hstar.seg_mem hx hz (show (1 - lam) ∈ Icc (0 : ℝ) 1 from ⟨h1lam.le, by linarith⟩)
  have hident : (1 - (1 - lam)) • x + (1 - lam) • z = x₀ + lam • (x - y - x₀) := by
    simp only [z, sub_sub_cancel, smul_sub, smul_smul, mul_div_cancel₀ lam h1lam.ne']; module
  rwa [← hident]

private lemma eLpNorm_comp_affineDilate {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    (x₀ : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) (p : ℝ≥0∞)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun x ↦ f (x₀ + lam • (x - x₀))) p volume =
      ENNReal.ofReal (lam⁻¹ ^ ((d : ℝ) / p.toReal)) * eLpNorm f p volume := by
  let f₁ : EuclideanSpace ℝ (Fin d) → F := f ∘ (· + x₀)
  have hf₁ : AEStronglyMeasurable f₁ volume :=
    hf.comp_measurePreserving (measurePreserving_add_right volume x₀)
  have hqmp : QuasiMeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ lam • y) volume volume :=
    ⟨by fun_prop, by
      rw [Measure.map_addHaar_smul volume hlam.ne']
      exact Measure.AbsolutelyContinuous.smul_left .rfl _⟩
  have hf₂ : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ f₁ (lam • y)) volume :=
    hf₁.comp_quasiMeasurePreserving hqmp
  have hsplit : (fun x ↦ f (x₀ + lam • (x - x₀))) = (fun y ↦ f₁ (lam • y)) ∘ (· - x₀) := by
    ext x; simp [f₁, add_comm]
  rw [hsplit, eLpNorm_comp_measurePreserving hf₂ (measurePreserving_sub_right volume x₀),
    show (fun y : EuclideanSpace ℝ (Fin d) ↦ f₁ (lam • y)) =
      (fun y ↦ f₁ ((lam⁻¹)⁻¹ • y)) from funext fun y ↦ by rw [inv_inv],
    Measure.eLpNorm_comp_inv_smul (μ := volume) f₁ (inv_ne_zero hlam.ne') p,
    abs_of_pos (inv_pos.mpr hlam), finrank_euclideanSpace_fin,
    eLpNorm_comp_measurePreserving hf (measurePreserving_add_right volume x₀)]

private lemma memLp_comp_affineDilate {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    (x₀ : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : MemLp f p volume) :
    MemLp (fun x ↦ f (x₀ + lam • (x - x₀))) p volume := by
  have h1 : MemLp (fun y ↦ f (x₀ + y)) p volume :=
    hf.comp_measurePreserving (measurePreserving_add_left volume x₀)
  have h2 : MemLp (fun y ↦ f (x₀ + lam • y)) p volume := by
    simpa using
      h1.comp_continuousLinearEquiv (ContinuousLinearEquiv.smulLeft (Units.mk0 lam hlam.ne'))
  exact h2.comp_measurePreserving (measurePreserving_sub_right volume x₀)

private lemma integral_comp_affineDilate {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (x₀ : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam)
    (f : EuclideanSpace ℝ (Fin d) → F) :
    ∫ x, f (x₀ + lam • (x - x₀)) ∂volume = (lam ^ d)⁻¹ • ∫ y, f y ∂volume := by
  calc ∫ x, f (x₀ + lam • (x - x₀)) ∂volume
      = ∫ x, f (x₀ + lam • x) ∂volume :=
        integral_sub_right_eq_self (fun z ↦ f (x₀ + lam • z)) x₀
    _ = (lam ^ d)⁻¹ • ∫ y, f (x₀ + y) ∂volume := by
        simpa [finrank_euclideanSpace_fin] using
          Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
            (fun y ↦ f (x₀ + y)) lam (hR := hlam.le)
    _ = (lam ^ d)⁻¹ • ∫ y, f y ∂volume := by rw [integral_add_left_eq_self f x₀]

private lemma eLpNorm_comp_affineDilate_sub_le_of_compactSupport {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] (x₀ : EuclideanSpace ℝ (Fin d)) {p : ℝ≥0∞}
    {h : EuclideanSpace ℝ (Fin d) → F} (hh_cpt : HasCompactSupport h) (hh_cont : Continuous h)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ lam in 𝓝[<] (1 : ℝ), eLpNorm (fun x ↦ h (x₀ + lam • (x - x₀)) - h x) p volume ≤ ε := by
  obtain ⟨R, hR⟩ := hh_cpt.isBounded.subset_closedBall x₀
  let R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hsupp_h : tsupport h ⊆ closedBall x₀ R' :=
    hR.trans (closedBall_subset_closedBall (le_max_left R 1))
  let B : Set (EuclideanSpace ℝ (Fin d)) := closedBall x₀ (2 * R')
  have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
  let Cvol : ℝ≥0∞ := (volume B) ^ (1 / p.toReal)
  have hCvol_ne : Cvol ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (isCompact_closedBall x₀ (2 * R')).measure_lt_top.ne
  obtain ⟨δ_real, hδ_pos, hδ_bound⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ * Cvol ≤ ε := by
    by_cases hC0 : Cvol = 0
    · exact ⟨1, zero_lt_one, by simp [hC0]⟩
    · obtain ⟨δ, _, hδ0, hδlt⟩ :=
        ENNReal.lt_iff_exists_real_btwn.mp (ENNReal.div_pos hε.ne' hCvol_ne)
      exact ⟨δ, ENNReal.ofReal_pos.mp hδ0,
        (ENNReal.le_div_iff_mul_le (Or.inl hC0) (Or.inl hCvol_ne)).mp hδlt.le⟩
  obtain ⟨γ, hγ_pos, hγ⟩ :=
    Metric.uniformContinuous_iff.mp (hh_cpt.uniformContinuous_of_continuous hh_cont) δ_real hδ_pos
  filter_upwards [Ioo_mem_nhdsLT (max_lt (show (1 / 2 : ℝ) < 1 by norm_num)
    (sub_lt_self 1 (div_pos hγ_pos (by positivity : (0 : ℝ) < 2 * R'))))] with lam hlam
  have hlam_half : (1 / 2 : ℝ) < lam := lt_of_le_of_lt (le_max_left _ _) hlam.1
  have hlam_pos : 0 < lam := by linarith
  have hlam_lt1 : lam < 1 := hlam.2
  have hlam_close : 1 - lam < γ / (2 * R') := by linarith [lt_of_le_of_lt (le_max_right _ _) hlam.1]
  have hbind : (fun x ↦ h (x₀ + lam • (x - x₀)) - h x) =
      B.indicator (fun x ↦ h (x₀ + lam • (x - x₀)) - h x) := by
    ext x; by_cases hx : x ∈ B
    · simp [hx]
    · simp only [hx, indicator_of_notMem, not_false_eq_true]
      have hx_gt : 2 * R' < dist x x₀ := by simpa [B, Metric.mem_closedBall, not_le] using hx
      have hx_not : x ∉ tsupport h := fun hm ↦ by
        have := hsupp_h hm; rw [Metric.mem_closedBall] at this; linarith
      have hlamx_not : x₀ + lam • (x - x₀) ∉ tsupport h := fun hm ↦ by
        have hle := hsupp_h hm; rw [Metric.mem_closedBall, dist_eq_norm] at hle
        rw [show x₀ + lam • (x - x₀) - x₀ = lam • (x - x₀) by abel,
          norm_smul, Real.norm_of_nonneg hlam_pos.le, ← dist_eq_norm] at hle
        nlinarith
      rw [image_eq_zero_of_notMem_tsupport hx_not,
        image_eq_zero_of_notMem_tsupport hlamx_not, sub_self]
  rw [hbind, eLpNorm_indicator_eq_eLpNorm_restrict hB_meas.nullMeasurableSet]
  refine (eLpNorm_le_of_ae_bound (μ := volume.restrict B) (p := p) (C := δ_real)
    (f := fun x ↦ h (x₀ + lam • (x - x₀)) - h x)
    ((hh_cont.comp (by fun_prop)).sub hh_cont).aestronglyMeasurable ?_).trans
    (by simpa [Measure.restrict_apply_univ, Cvol, one_div, mul_comm] using hδ_bound)
  filter_upwards [ae_restrict_mem hB_meas] with x hxB
  rw [Metric.mem_closedBall, dist_eq_norm] at hxB
  have hdist_x : dist (x₀ + lam • (x - x₀)) x < γ := by
    rw [dist_eq_norm, show x₀ + lam • (x - x₀) - x = (lam - 1) • (x - x₀) by module,
      norm_smul, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hlam_lt1), neg_sub]
    calc (1 - lam) * ‖x - x₀‖ ≤ (1 - lam) * (2 * R') :=
          mul_le_mul_of_nonneg_left hxB (sub_nonneg.mpr hlam_lt1.le)
      _ < (γ / (2 * R')) * (2 * R') := mul_lt_mul_of_pos_right hlam_close (by positivity)
      _ = γ := div_mul_cancel₀ γ (by positivity)
  simpa only [dist_eq_norm] using (hγ hdist_x).le

private lemma tendsto_eLpNorm_comp_affineDilate_sub {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (x₀ : EuclideanSpace ℝ (Fin d)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hptop : p ≠ (∞ : ℝ≥0∞)) {f : EuclideanSpace ℝ (Fin d) → F} (hf : MemLp f p volume) :
    Tendsto (fun lam : ℝ ↦ eLpNorm (fun x ↦ f (x₀ + lam • (x - x₀)) - f x) p volume)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hp1 : 1 ≤ p := Fact.out
  rw [ENNReal.tendsto_nhds_zero]; intro ε hε
  let M : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / p.toReal))
  let η : ℝ≥0∞ := min (ε / (3 * (M + 1))) 1
  have hM1_ne : M + 1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, by norm_num⟩
  have hη_pos : 0 < η :=
    lt_min (ENNReal.div_pos hε.ne' (ENNReal.mul_ne_top (by norm_num) hM1_ne)) zero_lt_one
  obtain ⟨h, hh_cpt, hh_dist, hh_cont, hh_mem⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le hptop hη_pos.ne'
  have hε3_pos : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
  have hMη : M * η + η ≤ ε / 3 := by
    rw [show M * η + η = (M + 1) * η by ring]
    calc (M + 1) * η ≤ (M + 1) * (ε / (3 * (M + 1))) := by gcongr; exact min_le_left _ _
      _ = ((M + 1) * ε) / ((M + 1) * 3) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_comm 3]
      _ = ε / 3 := ENNReal.mul_div_mul_left ε 3 (by positivity) hM1_ne
  filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num),
    eLpNorm_comp_affineDilate_sub_le_of_compactSupport x₀ hh_cpt hh_cont hε3_pos] with
      lam hlam hterm2
  have hlam_pos : 0 < lam := by linarith [hlam.1]
  let F₁ : EuclideanSpace ℝ (Fin d) → F := fun x ↦ f (x₀ + lam • (x - x₀)) - h (x₀ + lam • (x - x₀))
  let F₂ : EuclideanSpace ℝ (Fin d) → F := fun x ↦ h (x₀ + lam • (x - x₀)) - h x
  let F₃ : EuclideanSpace ℝ (Fin d) → F := fun x ↦ h x - f x
  have htri : eLpNorm (fun x ↦ f (x₀ + lam • (x - x₀)) - f x) p volume ≤
      eLpNorm F₁ p volume + eLpNorm F₂ p volume + eLpNorm F₃ p volume := by
    rw [show (fun x ↦ f (x₀ + lam • (x - x₀)) - f x) = F₁ + (F₂ + F₃) from
      funext fun _ ↦ by simp only [F₁, F₂, F₃, Pi.add_apply]; abel]
    exact (eLpNorm_add_le (f := F₁) (g := F₂ + F₃) hp1).trans
      ((add_le_add le_rfl (eLpNorm_add_le (f := F₂) (g := F₃) hp1)).trans_eq (add_assoc _ _ _).symm)
  have hterm1 : eLpNorm F₁ p volume ≤ M * η := by
    change eLpNorm (fun x ↦ (f - h) (x₀ + lam • (x - x₀))) p volume ≤ M * η
    rw [eLpNorm_comp_affineDilate x₀ hlam_pos p (hf.sub hh_mem).aestronglyMeasurable]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (by positivity) ?_ (by positivity))) hh_dist
    rw [inv_le_comm₀ hlam_pos (by norm_num)]; linarith [hlam.1]
  have hterm3 : eLpNorm F₃ p volume ≤ η := by
    rw [show F₃ = -(f - h) from funext fun _ ↦ by simp [F₃], eLpNorm_neg]; exact hh_dist
  refine (htri.trans (add_le_add (add_le_add hterm1 hterm2) hterm3)).trans ?_
  rw [show M * η + ε / 3 + η = (M * η + η) + ε / 3 by ring]
  exact ((add_le_add hMη le_rfl).trans (le_self_add (b := ε / 3))).trans_eq
    (by rw [← two_mul, ← add_one_mul, show (2 : ℝ≥0∞) + 1 = 3 by norm_num,
      ENNReal.mul_div_cancel (by norm_num) (by norm_num)])

private lemma hasWeakFirstOrderDerivOn_affineDilate {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)}
    {U : Opens (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)}
    {lam : ℝ} (hlam : 0 < lam)
    {u : EuclideanSpace ℝ (Fin d) → V} {g : EuclideanSpace ℝ (Fin d) → W}
    (hw : HasWeakFirstOrderDerivOn A volume U u g)
    (hu_loc : LocallyIntegrable (fun x ↦ (U : Set (EuclideanSpace ℝ (Fin d))).indicator u
      (x₀ + lam • (x - x₀))) volume)
    (hg_loc : LocallyIntegrable (fun x ↦ lam • (U : Set (EuclideanSpace ℝ (Fin d))).indicator g
      (x₀ + lam • (x - x₀))) volume) :
    let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ x₀ + lam • (x - x₀)
    let Ulam : Opens (EuclideanSpace ℝ (Fin d)) :=
      ⟨T ⁻¹' (U : Set _), U.isOpen.preimage (by fun_prop)⟩
    HasWeakFirstOrderDerivOn A volume Ulam
      (fun x ↦ (U : Set _).indicator u (T x))
      (fun x ↦ lam • (U : Set _).indicator g (T x)) := by
  intro T Ulam
  let Tinv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ x₀ + lam⁻¹ • (y - x₀)
  have hT_Tinv (y : EuclideanSpace ℝ (Fin d)) : T (Tinv y) = y := by
    simp [T, Tinv, smul_smul, mul_inv_cancel₀ hlam.ne']
  have hTinv_T (x : EuclideanSpace ℝ (Fin d)) : Tinv (T x) = x := by
    simp [T, Tinv, smul_smul, inv_mul_cancel₀ hlam.ne']
  let eHomeo : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    ⟨⟨Tinv, T, hT_Tinv, hTinv_T⟩, by fun_prop, by fun_prop⟩
  refine (hasWeakFirstOrderDerivOn_iff_testFunction (hu_loc.locallyIntegrableOn _)
    (hg_loc.locallyIntegrableOn _)).mpr fun φ ↦ ?_
  have hTinv_cd : ContDiff ℝ ∞ Tinv := by dsimp [Tinv]; fun_prop
  let ψ : 𝓓(U, W) :=
    ⟨fun y ↦ φ (Tinv y), φ.contDiff.comp hTinv_cd, φ.hasCompactSupport.comp_homeomorph eHomeo,
      fun y hy ↦ by
        have hUlam := φ.tsupport_subset
          (tsupport_comp_subset_preimage (φ : EuclideanSpace ℝ (Fin d) → W) eHomeo.continuous hy)
        simpa [Ulam, eHomeo, hT_Tinv] using hUlam⟩
  have hψ_coe (y : EuclideanSpace ℝ (Fin d)) : (ψ : EuclideanSpace ℝ (Fin d) → W) y = φ (Tinv y) :=
    rfl
  have hψ_firstOrder (y : EuclideanSpace ℝ (Fin d)) :
      firstOrderApply (adjointSymbolCLM A) ψ y =
        lam⁻¹ • firstOrderApply (adjointSymbolCLM A) φ (Tinv y) := by
    rw [firstOrderApply_def, firstOrderApply_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hTinv_fd : HasFDerivAt Tinv (lam⁻¹ • ContinuousLinearMap.id ℝ _) y := by
      simpa [Tinv] using (((hasFDerivAt_id y).sub_const x₀).const_smul lam⁻¹).const_add x₀
    have hcomp := (φ.contDiff.differentiable (by simp) (Tinv y)).hasFDerivAt.comp y hTinv_fd
    change adjointSymbolCLM A _ (fderiv ℝ ((φ : EuclideanSpace ℝ (Fin d) → W) ∘ Tinv) y _) = _
    rw [hcomp.fderiv]; simp [map_smul]
  have hweak_ψ : ∫ y, ⟪(U : Set _).indicator u y, firstOrderApply (adjointSymbolCLM A) ψ y⟫_ℝ =
      -∫ y, ⟪(U : Set _).indicator g y, ψ y⟫_ℝ := by
    have hind_u : u =ᵐ[volume.restrict (U : Set _)] (U : Set _).indicator u := by
      filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx; simp [hx]
    have hind_g : g =ᵐ[volume.restrict (U : Set _)] (U : Set _).indicator g := by
      filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx; simp [hx]
    exact (hw.congr_ae hind_u hind_g).integral_inner_firstOrderApply_eq_neg
      ⟨ψ, ψ.contDiff.of_le (by simp), ψ.hasCompactSupport, ψ.tsupport_subset⟩
  calc ∫ x, ⟪(U : Set _).indicator u (T x), firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ
      = ∫ x, ⟪(U : Set _).indicator u (T x),
          firstOrderApply (adjointSymbolCLM A) φ (Tinv (T x))⟫_ℝ := by congr 1 with x; rw [hTinv_T]
    _ = (lam ^ d)⁻¹ • ∫ y, ⟪(U : Set _).indicator u y,
          firstOrderApply (adjointSymbolCLM A) φ (Tinv y)⟫_ℝ :=
        integral_comp_affineDilate x₀ hlam
          (fun y ↦ ⟪(U : Set _).indicator u y, firstOrderApply (adjointSymbolCLM A) φ (Tinv y)⟫_ℝ)
    _ = (lam ^ d)⁻¹ * lam * ∫ y, ⟪(U : Set _).indicator u y,
          firstOrderApply (adjointSymbolCLM A) ψ y⟫_ℝ := by
        simp only [smul_eq_mul, mul_assoc]; congr 1; rw [← integral_const_mul]; congr 1 with y
        rw [hψ_firstOrder, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
    _ = -((lam ^ d)⁻¹ • ∫ y, ⟪lam • (U : Set _).indicator g y, ψ y⟫_ℝ) := by
        rw [hweak_ψ]; simp only [real_inner_smul_left, integral_const_mul, smul_eq_mul]; ring
    _ = -∫ x, ⟪lam • (U : Set _).indicator g (T x), φ x⟫_ℝ := by
        congr 1; simp_rw [hψ_coe]
        simpa only [T, hTinv_T] using (integral_comp_affineDilate x₀ hlam
          (fun y ↦ ⟪lam • (U : Set _).indicator g y, φ (Tinv y)⟫_ℝ)).symm

private lemma firstOrderApply_convolution_eq {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → V} {g : EuclideanSpace ℝ (Fin d) → W}
    (hw : HasWeakFirstOrderDerivOn A volume Ω u g)
    (hu : LocallyIntegrable u volume) (hg : LocallyIntegrable g volume)
    {k : EuclideanSpace ℝ (Fin d) → ℝ} (hk : ContDiff ℝ ∞ k) (hk_cpt : HasCompactSupport k)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ y ∈ tsupport k, x - y ∈ (Ω : Set _)) :
    firstOrderApply A (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x =
      (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x := by
  let bE := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
  rw [← convolution_flip (L := ContinuousLinearMap.lsmul ℝ ℝ) (f := k) (g := u),
    ← convolution_flip (L := ContinuousLinearMap.lsmul ℝ ℝ) (f := k) (g := g)]
  apply ext_inner_right ℝ; intro z
  have hfd (i) : fderiv ℝ (u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] k) x (bE i) =
      ∫ t, fderiv ℝ k (x - t) (bE i) • u t := by
    rw [hk_cpt.fderiv_convolution_right_apply (ContinuousLinearMap.lsmul ℝ ℝ).flip hu
      (hk.of_le (by simp)) x (bE i), convolution_def]; simp
  have hint_u (i) : Integrable (fun t ↦ fderiv ℝ k (x - t) (bE i) • u t) volume := by
    have hcont : Continuous ((fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (bE i)) ∘ fderiv ℝ k) :=
      (ContinuousLinearMap.apply ℝ ℝ (bE i)).continuous.comp (hk.continuous_fderiv (by simp))
    simpa [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply] using
      (((hk_cpt.fderiv ℝ).comp_left rfl).convolutionExists_right
        (ContinuousLinearMap.lsmul ℝ ℝ).flip hu hcont x).integrable
  have hint_g : Integrable (fun t ↦ k (x - t) • g t) volume := by
    simpa [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply] using
      (hk_cpt.convolutionExists_right
        (ContinuousLinearMap.lsmul ℝ ℝ).flip hg hk.continuous x).integrable
  let φ : 𝓓(Ω, W) :=
    ⟨fun t ↦ k (x - t) • z, (hk.comp (contDiff_const.sub contDiff_id)).smul contDiff_const,
      (hk_cpt.comp_homeomorph (Homeomorph.subLeft x)).smul_right,
      fun t ht ↦ by
        have h2 := tsupport_comp_subset_preimage k (f := (x - ·)) (by fun_prop)
          ((tsupport_smul_subset_left (f := fun s ↦ k (x - s)) (g := fun _ ↦ z)) ht)
        simpa using hx (x - t) h2⟩
  have hφ_firstOrder (t : EuclideanSpace ℝ (Fin d)) :
      firstOrderApply (adjointSymbolCLM A) φ t =
        -∑ i, fderiv ℝ k (x - t) (bE i) • adjointSymbolCLM A (bE i) z := by
    rw [firstOrderApply_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd : HasFDerivAt (fun s ↦ k (x - s) • z)
        ((fderiv ℝ k (x - t) ∘L (-ContinuousLinearMap.id ℝ _)).smulRight z) t :=
      ((hk.differentiable (by simp) (x - t)).hasFDerivAt.comp t
        ((hasFDerivAt_id t).const_sub x)).smul_const z
    change adjointSymbolCLM A (bE i) (fderiv ℝ (fun s ↦ k (x - s) • z) t (bE i)) = _
    rw [hd.fderiv]; simp [map_smul, map_neg]
  have hweak : ∫ t, ⟪u t, firstOrderApply (adjointSymbolCLM A) φ t⟫_ℝ = -∫ t, ⟪g t, φ t⟫_ℝ :=
    hw.integral_inner_firstOrderApply_eq_neg
      ⟨φ, φ.contDiff.of_le (by simp), φ.hasCompactSupport, φ.tsupport_subset⟩
  have hL_pt (i) (t : EuclideanSpace ℝ (Fin d)) :
      ((innerSLFlip ℝ z).comp (A (bE i))) (fderiv ℝ k (x - t) (bE i) • u t) =
        ⟪u t, fderiv ℝ k (x - t) (bE i) • adjointSymbolCLM A (bE i) z⟫_ℝ := by
    simp only [ContinuousLinearMap.comp_apply, innerSLFlip_apply_apply, map_smul, smul_eq_mul,
      real_inner_smul_right, adjointSymbolCLM_apply, inner_adjointSymbol_right]
  have hLHS : ⟪firstOrderApply A (u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] k) x, z⟫_ℝ =
      -∫ t, ⟪u t, firstOrderApply (adjointSymbolCLM A) φ t⟫_ℝ := by
    rw [firstOrderApply_def, sum_inner]
    have hsum : ∑ i, ⟪A (bE i) (fderiv ℝ (u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] k) x
        (bE i)), z⟫_ℝ =
          ∑ i, ∫ t, ⟪u t, fderiv ℝ k (x - t) (bE i) • adjointSymbolCLM A (bE i) z⟫_ℝ :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [hfd i]
        change ((innerSLFlip ℝ z).comp (A (bE i))) (∫ t, fderiv ℝ k (x - t) (bE i) • u t) = _
        rw [← ((innerSLFlip ℝ z).comp (A (bE i))).integral_comp_comm (hint_u i)]
        exact integral_congr_ae (.of_forall (hL_pt i))
    change ∑ i, ⟪A (bE i) (fderiv ℝ (u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] k) x
        (bE i)), z⟫_ℝ = _
    rw [hsum, ← integral_finsetSum Finset.univ fun i _ ↦
        (((innerSLFlip ℝ z).comp (A (bE i))).integrable_comp (hint_u i)).congr
          (.of_forall (hL_pt i)), ← integral_neg]
    congr 1 with t; rw [hφ_firstOrder, inner_neg_right, neg_neg, inner_sum]
  rw [hLHS, hweak, neg_neg, convolution_def]
  change ∫ t, ⟪g t, k (x - t) • z⟫_ℝ = (innerSLFlip ℝ z) (∫ t, k (x - t) • g t)
  rw [← (innerSLFlip ℝ z).integral_comp_comm hint_g]
  congr 1 with t; rw [map_smul, innerSLFlip_apply_apply, real_inner_smul_right, smul_eq_mul]

private lemma tendsto_eLpNorm_smul_affineDilate_sub {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (x₀ : EuclideanSpace ℝ (Fin d)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hptop : p ≠ (∞ : ℝ≥0∞)) {g₀ : EuclideanSpace ℝ (Fin d) → F} (hg₀ : MemLp g₀ p volume) :
    Tendsto (fun lam : ℝ ↦ eLpNorm (fun x ↦ lam • g₀ (x₀ + lam • (x - x₀)) - g₀ x) p volume)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hp1 : 1 ≤ p := Fact.out
  have hsmul : Tendsto (fun lam : ℝ ↦
      eLpNorm (fun x ↦ (lam - 1) • g₀ (x₀ + lam • (x - x₀))) p volume) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hconst : Tendsto (fun lam : ℝ ↦
        ‖lam - 1‖ₑ * (ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / p.toReal)) * eLpNorm g₀ p volume))
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun lam : ℝ ↦ ‖lam - 1‖ₑ) := by fun_prop
      have hc1 : Tendsto (fun lam : ℝ ↦ ‖lam - 1‖ₑ) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        simpa using (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa using ENNReal.Tendsto.mul_const hc1
        (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg₀.eLpNorm_ne_top))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconst
      (.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with lam hlam
    have hlam_pos : 0 < lam := by linarith [hlam.1]
    change eLpNorm ((lam - 1) • fun x ↦ g₀ (x₀ + lam • (x - x₀))) p volume ≤ _
    rw [eLpNorm_const_smul, eLpNorm_comp_affineDilate x₀ hlam_pos p hg₀.aestronglyMeasurable]
    gcongr; rw [inv_le_comm₀ hlam_pos (by norm_num)]; linarith [hlam.1]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hsmul.add (tendsto_eLpNorm_comp_affineDilate_sub x₀ hptop hg₀))
    (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with lam _
  rw [show (fun x ↦ lam • g₀ (x₀ + lam • (x - x₀)) - g₀ x) =
    (fun x ↦ (lam - 1) • g₀ (x₀ + lam • (x - x₀))) + (fun x ↦ g₀ (x₀ + lam • (x - x₀)) - g₀ x) from
    funext fun _ ↦ by simp only [Pi.add_apply]; module]
  exact eLpNorm_add_le hp1

private lemma eLpNorm_sub_restrict_le_of_halves {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {U : Set (EuclideanSpace ℝ (Fin d))} {p : ℝ≥0∞} (hp1 : 1 ≤ p) {ε : ℝ≥0∞}
    {a b c : EuclideanSpace ℝ (Fin d) → F} (hab : eLpNorm (a - b) p volume ≤ ε / 2)
    (hbc : eLpNorm (fun x ↦ b x - c x) p volume ≤ ε / 2) :
    eLpNorm (fun x ↦ a x - c x) p (volume.restrict U) ≤ ε := by
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
  rw [show (fun x ↦ a x - c x) = (a - b) + (fun x ↦ b x - c x) from
    funext fun _ ↦ by simp only [Pi.add_apply, Pi.sub_apply]; abel]
  exact (eLpNorm_add_le hp1).trans ((add_le_add hab hbc).trans (ENNReal.add_halves ε).le)

/-- **Smooth compactly supported approximation in $W^{\mathbb{A}, p}$ on star-shaped domains**:
for any bounded open set `U ⊆ ℝ^d` star-shaped with respect to an open ball `ball x₀ r₀` and any
`1 ≤ p < ∞`, every `u : WAp A volume U p` can be approximated in the `WAp` norm by functions
`v n ∈ C^∞_c(ℝ^d; V)`. -/
theorem exists_smooth_compactSupport_approx_starShaped {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)}
    {U : Opens (EuclideanSpace ℝ (Fin d))}
    (hUb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin d))))
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ}
    (hstar : TauCeti.PDE.IsStarShapedWrtBall (U : Set (EuclideanSpace ℝ (Fin d))) x₀ r₀)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ (∞ : ℝ≥0∞))
    (u : WAp A volume U p) :
    ∃ v : ℕ → EuclideanSpace ℝ (Fin d) → V,
      (∀ n, ContDiff ℝ ∞ (v n)) ∧
      (∀ n, HasCompactSupport (v n)) ∧
      Filter.Tendsto (fun n ↦ eLpNorm (fun x ↦ v n x - u x) p
        (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n ↦ eLpNorm (fun x ↦ firstOrderApply A (v n) x - u.weakDerivLp x) p
        (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))) Filter.atTop (nhds 0) := by
  have hp1 : 1 ≤ p := Fact.out
  let u₀ : EuclideanSpace ℝ (Fin d) → V := (U : Set _).indicator (u : EuclideanSpace ℝ (Fin d) → V)
  let g₀ : EuclideanSpace ℝ (Fin d) → W :=
    (U : Set _).indicator (u.weakDerivLp : EuclideanSpace ℝ (Fin d) → W)
  have hu₀ : MemLp u₀ p volume :=
    (memLp_indicator_iff_restrict U.isOpen.measurableSet.nullMeasurableSet).mpr u.memLp
  have hg₀ : MemLp g₀ p volume :=
    (memLp_indicator_iff_restrict U.isOpen.measurableSet.nullMeasurableSet).mpr
      (Lp.memLp u.weakDerivLp)
  have htend_u := tendsto_eLpNorm_comp_affineDilate_sub x₀ hptop hu₀
  have htend_g := tendsto_eLpNorm_smul_affineDilate_sub x₀ hptop hg₀
  have hstep (n : ℕ) :
      ∃ v : EuclideanSpace ℝ (Fin d) → V, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
        eLpNorm (fun x ↦ v x - u x) p (volume.restrict (U : Set _)) ≤ ((n : ℝ≥0∞) + 1)⁻¹ ∧
        eLpNorm (fun x ↦ firstOrderApply A v x - u.weakDerivLp x) p
          (volume.restrict (U : Set _)) ≤ ((n : ℝ≥0∞) + 1)⁻¹ := by
    let ε : ℝ≥0∞ := ((n : ℝ≥0∞) + 1)⁻¹
    have hε2_pos : 0 < ε / 2 := ENNReal.div_pos (ENNReal.inv_ne_zero.mpr (by simp)) (by norm_num)
    obtain ⟨lam, ⟨hlam0, hlam1⟩, hulam_le, hglam_le⟩ :=
      (show ∀ᶠ lam in 𝓝[<] (1 : ℝ), lam ∈ Ioo (0 : ℝ) 1 ∧
          eLpNorm (fun x ↦ u₀ (x₀ + lam • (x - x₀)) - u₀ x) p volume ≤ ε / 2 ∧
          eLpNorm (fun x ↦ lam • g₀ (x₀ + lam • (x - x₀)) - g₀ x) p volume ≤ ε / 2 by
        filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num),
          (ENNReal.tendsto_nhds_zero.mp htend_u) (ε / 2) hε2_pos,
          (ENNReal.tendsto_nhds_zero.mp htend_g) (ε / 2) hε2_pos] with lam h1 h2 h3
        exact ⟨h1, h2, h3⟩).exists
    let u_lam : EuclideanSpace ℝ (Fin d) → V := fun x ↦ u₀ (x₀ + lam • (x - x₀))
    let g_lam : EuclideanSpace ℝ (Fin d) → W := fun x ↦ lam • g₀ (x₀ + lam • (x - x₀))
    have hu_lam_mem : MemLp u_lam p volume := memLp_comp_affineDilate x₀ hlam0 hu₀
    have hg_lam_mem : MemLp g_lam p volume := (memLp_comp_affineDilate x₀ hlam0 hg₀).const_smul lam
    have hw_lam := hasWeakFirstOrderDerivOn_affineDilate hlam0
      u.hasWeakFirstOrderDerivOn_weakDerivLp
      (hu_lam_mem.locallyIntegrable hp1) (hg_lam_mem.locallyIntegrable hp1)
    let r_seq : ℕ → ℝ := fun k ↦ (1 - lam) * r₀ / ((k : ℝ) + 2)
    have hr_pos (k : ℕ) : 0 < r_seq k :=
      div_pos (mul_pos (sub_pos.mpr hlam1) hstar.pos) (by positivity)
    let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
      fun k ↦ ⟨r_seq k / 2, r_seq k, by linarith [hr_pos k], by linarith [hr_pos k]⟩
    have hφ_tend : Tendsto (fun k ↦ (φ k).rOut) atTop (𝓝 0) := by
      simpa [φ, r_seq, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul ((1 - lam) * r₀)
    obtain ⟨k, hku_le, hkg_le⟩ :=
      (show ∀ᶠ k in atTop,
          eLpNorm (((φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u_lam) - u_lam)
            p volume ≤ ε / 2 ∧
          eLpNorm (((φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g_lam) - g_lam)
            p volume ≤ ε / 2 by
        filter_upwards [(ENNReal.tendsto_nhds_zero.mp
            (TauCeti.tendsto_eLpNorm_normed_convolution_sub hptop hφ_tend hu_lam_mem))
            (ε / 2) hε2_pos, (ENNReal.tendsto_nhds_zero.mp
            (TauCeti.tendsto_eLpNorm_normed_convolution_sub hptop hφ_tend hg_lam_mem))
            (ε / 2) hε2_pos] with k h1 h2
        exact ⟨h1, h2⟩).exists
    let kern : EuclideanSpace ℝ (Fin d) → ℝ := (φ k).normed volume
    let v : EuclideanSpace ℝ (Fin d) → V := kern ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u_lam
    have hu_lam_cpt : HasCompactSupport u_lam := by
      obtain ⟨R, hR⟩ := hUb.subset_closedBall x₀
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (R / lam))
        fun x hx ↦ ?_
      have hxU : x₀ + lam • (x - x₀) ∈ (U : Set (EuclideanSpace ℝ (Fin d))) := by
        by_contra hnot; exact hx (by simp [u_lam, u₀, hnot])
      have hle := hR hxU
      rw [Metric.mem_closedBall, dist_eq_norm] at hle ⊢
      rw [show x₀ + lam • (x - x₀) - x₀ = lam • (x - x₀) by abel,
        norm_smul, Real.norm_of_nonneg hlam0.le] at hle
      exact (le_div_iff₀' hlam0).mpr hle
    have hv_firstOrder : ∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin d))),
        firstOrderApply A v x = (kern ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g_lam) x := by
      intro x hx
      refine firstOrderApply_convolution_eq hw_lam (hu_lam_mem.locallyIntegrable hp1)
        (hg_lam_mem.locallyIntegrable hp1) (φ k).contDiff_normed (φ k).hasCompactSupport_normed
        fun y hy ↦ ?_
      rw [(φ k).tsupport_normed_eq, Metric.mem_closedBall, dist_zero_right] at hy
      have hr_lt : r_seq k < (1 - lam) * r₀ := by
        dsimp [r_seq]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
        nlinarith [mul_pos (sub_pos.mpr hlam1) hstar.pos]
      exact starShaped_dilate_sub_mem hstar hlam0 hlam1 hx (hy.trans_lt hr_lt)
    refine ⟨v, (φ k).hasCompactSupport_normed.contDiff_convolution_left
        (ContinuousLinearMap.lsmul ℝ ℝ) (φ k).contDiff_normed (hu_lam_mem.locallyIntegrable hp1),
      (φ k).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hu_lam_cpt, ?_, ?_⟩
    · rw [eLpNorm_congr_ae (show (fun x ↦ v x - u x) =ᵐ[volume.restrict (U : Set _)]
          fun x ↦ v x - u₀ x by
        filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx; simp [u₀, hx])]
      exact eLpNorm_sub_restrict_le_of_halves hp1 hku_le hulam_le
    · rw [eLpNorm_congr_ae (show (fun x ↦ firstOrderApply A v x - u.weakDerivLp x) =ᵐ[
          volume.restrict (U : Set _)]
          fun x ↦ (kern ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g_lam) x - g₀ x by
        filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
        simp [hv_firstOrder x hx, g₀, hx])]
      exact eLpNorm_sub_restrict_le_of_halves hp1 hkg_le hglam_le
  choose v hv_smooth hv_cpt hv_u hv_g using hstep
  have hinv_tend : Tendsto (fun n : ℕ ↦ ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  exact ⟨v, hv_smooth, hv_cpt, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      hinv_tend (.of_forall fun _ ↦ bot_le) (.of_forall hv_u),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_tend
      (.of_forall fun _ ↦ bot_le) (.of_forall hv_g)⟩
end StarShapedApprox
end PaperLib.OperatorBV
