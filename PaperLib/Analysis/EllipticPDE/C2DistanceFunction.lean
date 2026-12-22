/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.TubularProjection
public import PaperLib.Analysis.Viscosity.Semijet

import TauCeti.Analysis.Calculus.Gradient

/-!
# `C²` Regularity of the Boundary Distance Function and Collar Chain Rules

This module proves Gilbarg–Trudinger Lemma 14.16 for bounded `C^{2,0}` and `C²` domains in
`ℝⁿ` (`n ≥ 1`): on a uniform interior boundary collar `EllipticPDE.boundaryCollar Ω δ`, the
boundary distance function `d(x) = Metric.infDist x (frontier Ω)` is `C²` with unit gradient
`‖∇d‖ = 1`, vanishing radial Hessian `D²d (∇d) = 0`, and uniformly bounded Hessian operator norm
`‖D²d‖ ≤ K`. It also establishes first- and second-order chain rules and quadratic-form upper
bounds for compositions `ψ ∘ d` and supplies explicit non-vacuity witnesses on Euclidean balls.

## Main declarations

* `EllipticPDE.exists_collar_contDiffOn_two_infDist_frontier`,
  `EllipticPDE.exists_collar_contDiffOn_two_infDist_frontier_of_isC2Domain`:
  Gilbarg–Trudinger Lemma 14.16 on a uniform boundary collar.
* `EllipticPDE.contDiffAt_comp_infDist`, `EllipticPDE.gradient_comp_infDist`,
  `EllipticPDE.hessianOperator_comp_infDist`,
  `EllipticPDE.inner_hessianOperator_comp_infDist_grad`,
  `EllipticPDE.inner_hessianOperator_comp_infDist_le`:
  first- and second-order chain rules and directional Hessian bounds for `ψ ∘ d`.
* `EllipticPDE.infDist_frontier_ball`, `EllipticPDE.isC2Domain_unitBall_two`,
  `EllipticPDE.exists_collar_unitBall_two`:
  explicit non-vacuity witnesses on Euclidean balls.

## References

* Isabeau Birindelli, Giulio Galise, Hitoshi Ishii, *Balance between degenerate elliptic
  operators and coercive Hamiltonians*, arXiv:2608.02198 (2026) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

namespace EllipticPDE

open Filter InnerProductSpace Metric Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

/-! ### Section 1: Gilbarg–Trudinger Lemma 14.16 -/

section DistanceRegularity

private def projCoord0 {n : ℕ} (hn : 0 < n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).comp
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap

/-- **Gilbarg–Trudinger Lemma 14.16** (`C^{2,0}` formulation): on a bounded `C^{2,0}` domain
`Ω ⊆ ℝⁿ` (`n ≥ 1`), there exist a uniform collar width `δ > 0` and Hessian bound `K > 0` such that
on `Ω_δ := boundaryCollar Ω δ`:
1. `d(x) = Metric.infDist x (frontier Ω)` is `C²` on `Ω_δ`;
2. `‖∇ d x‖ = 1` everywhere on `Ω_δ`;
3. `D² d(x) (∇ d(x)) = 0` everywhere on `Ω_δ`;
4. `‖D² d(x)‖ ≤ K` uniformly on `Ω_δ`. -/
theorem exists_collar_contDiffOn_two_infDist_frontier {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsC2AlphaDomain hn Ω 0) :
    ∃ δ > 0, ∃ K > 0,
      ContDiffOn ℝ 2 (fun x ↦ Metric.infDist x (frontier Ω)) (boundaryCollar Ω δ) ∧
      (∀ x ∈ boundaryCollar Ω δ, ‖∇ (fun y ↦ Metric.infDist y (frontier Ω)) x‖ = 1) ∧
      (∀ x ∈ boundaryCollar Ω δ,
        TauCeti.hessianOperator (fun y ↦ Metric.infDist y (frontier Ω)) x
          (∇ (fun y ↦ Metric.infDist y (frontier Ω)) x) = 0) ∧
      (∀ x ∈ boundaryCollar Ω δ,
        ‖TauCeti.hessianOperator (fun y ↦ Metric.infDist y (frontier Ω)) x‖ ≤ K) := by
  let d : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Metric.infDist x (frontier Ω)
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hfr_compact : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfr_ne : (frontier Ω).Nonempty :=
    frontier_nonempty_of_isOpen_isBounded hΩ.isOpen hΩ.isBounded hΩ.nonempty
  -- Step 1: Attach a standardized chart and local tubular diffeomorphism to each boundary point.
  have hloc : ∀ p : frontier Ω,
      ∃ (c : TauCeti.PDE.C2AlphaChart hn Ω 0)
        (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
        (r : ℝ),
        c.x₀ = p.val ∧ 0 < r ∧ r ≤ c.ρ ∧ ball 0 r ⊆ e.source ∧
        (∀ y, e y = tubularMap c y) ∧ ContDiffOn ℝ 1 e.symm (e '' ball 0 r) := fun p ↦ by
    obtain ⟨c, hc⟩ := TauCeti.PDE.exists_c2AlphaChart hΩ p.property
    obtain ⟨e, r, hr, hrρ, hsrc, heq, hcd⟩ := exists_tubular_local_diffeo c
    exact ⟨c, e, r, hc, hr, hrρ, hsrc, heq, hcd⟩
  choose ch eh rh hch_x₀ hrh_pos hrh_le hrh_src heh_eq heh_cd using hloc
  -- Step 2: Extract a finite subcover of `frontier Ω` by `c.subDomain (r / 2)`.
  have hcover : frontier Ω ⊆ ⋃ p : frontier Ω, (ch p).subDomain (rh p / 2) := fun p hp ↦
    mem_iUnion.mpr ⟨⟨p, hp⟩, by
      have hm := (ch ⟨p, hp⟩).mem_subDomain_self (half_pos (hrh_pos ⟨p, hp⟩))
      rwa [hch_x₀ ⟨p, hp⟩] at hm⟩
  obtain ⟨t, ht⟩ := hfr_compact.elim_finite_subcover
    (fun p : frontier Ω ↦ (ch p).subDomain (rh p / 2))
    (fun p ↦ (ch p).isOpen_subDomain _) hcover
  let eqv : Fin (Fintype.card ↥t) ≃ ↥t := (Fintype.equivFin ↥t).symm
  let k : ℕ := Fintype.card ↥t
  let C : Fin k → TauCeti.PDE.C2AlphaChart hn Ω 0 := fun i ↦ ch (eqv i).val
  let e : Fin k → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    fun i ↦ eh (eqv i).val
  let r : Fin k → ℝ := fun i ↦ rh (eqv i).val
  have hr_pos : ∀ i : Fin k, 0 < r i := fun i ↦ hrh_pos (eqv i).val
  have hr_le : ∀ i : Fin k, r i ≤ (C i).ρ := fun i ↦ hrh_le (eqv i).val
  have hr_src : ∀ i : Fin k, ball (0 : EuclideanSpace ℝ (Fin n)) (r i) ⊆ (e i).source :=
    fun i ↦ hrh_src (eqv i).val
  have he_eq : ∀ (i : Fin k) (y : EuclideanSpace ℝ (Fin n)), e i y = tubularMap (C i) y :=
    fun i y ↦ heh_eq (eqv i).val y
  have he_cd : ∀ i : Fin k, ContDiffOn ℝ 1 (e i).symm ((e i) '' ball 0 (r i)) :=
    fun i ↦ heh_cd (eqv i).val
  have hfin_cover : frontier Ω ⊆ ⋃ i : Fin k, (C i).subDomain (r i / 2) := fun p hp ↦ by
    obtain ⟨q, hqt, hpq⟩ := mem_iUnion₂.mp (ht hp)
    refine mem_iUnion.mpr ⟨eqv.symm ⟨q, hqt⟩, ?_⟩
    simpa only [C, r, Equiv.apply_symm_apply] using hpq
  -- Step 3: Lebesgue number and uniform collar radius `δ > 0`.
  obtain ⟨ρ_leb, hρ_leb, hleb⟩ := lebesgue_number_lemma_of_metric hfr_compact
    (fun i : Fin k ↦ (C i).isOpen_subDomain (r i / 2)) hfin_cover
  have hr_min_ex : ∃ r_min : ℝ, 0 < r_min ∧ ∀ i : Fin k, r_min ≤ r i / 4 := by
    refine ⟨Finset.univ.inf' ?_ (fun i : Fin k ↦ r i / 4), ?_, fun i ↦
      Finset.inf'_le (fun j : Fin k ↦ r j / 4) (Finset.mem_univ i)⟩
    · obtain ⟨p₀, hp₀⟩ := hfr_ne
      obtain ⟨i₀, _⟩ := mem_iUnion.mp (hfin_cover hp₀)
      exact ⟨i₀, Finset.mem_univ i₀⟩
    · rw [Finset.lt_inf'_iff]
      intro i _
      linarith [hr_pos i]
  obtain ⟨r_min, hr_min_pos, hr_min_le⟩ := hr_min_ex
  set δ : ℝ := min (ρ_leb / 3) r_min
  have hδ_pos : 0 < δ := lt_min (by positivity) hr_min_pos
  have hδ_leb : δ ≤ ρ_leb / 3 := min_le_left _ _
  have hδ_r : ∀ i : Fin k, δ ≤ r i / 4 := fun i ↦ (min_le_right _ _).trans (hr_min_le i)
  -- Step 4: Local normal fields `F i` and uniform Hessian bound `K > 0`.
  let F : Fin k → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun i w ↦ chartInwardNormal (C i) ((C i).Ψ (zeroFirstCoord hn ((e i).symm w)))
  have hW_open : ∀ i : Fin k, IsOpen ((e i) '' ball (0 : EuclideanSpace ℝ (Fin n)) (r i)) :=
    fun i ↦ (e i).isOpen_image_of_subset_source isOpen_ball (hr_src i)
  have hF_cd : ∀ i : Fin k,
      ContDiffOn ℝ 1 (F i) ((e i) '' ball (0 : EuclideanSpace ℝ (Fin n)) (r i)) := fun i ↦ by
    have hmaps_symm : MapsTo (e i).symm
        ((e i) '' ball (0 : EuclideanSpace ℝ (Fin n)) (r i)) (ball 0 (r i)) := by
      rintro w ⟨y, hy, rfl⟩
      rwa [(e i).left_inv (hr_src i hy)]
    have hmaps_z : MapsTo (fun w ↦ zeroFirstCoord hn ((e i).symm w))
        ((e i) '' ball (0 : EuclideanSpace ℝ (Fin n)) (r i)) (ball 0 (2 * (C i).ρ)) := fun w hw ↦
      ball_subset_ball (by linarith [hr_le i, (C i).hρ])
        (zeroFirstCoord_mapsTo_ball hn (r i) (hmaps_symm hw))
    have hz_cd : ContDiffOn ℝ 1 (fun w ↦ zeroFirstCoord hn ((e i).symm w))
        ((e i) '' ball (0 : EuclideanSpace ℝ (Fin n)) (r i)) :=
      (zeroFirstCoord hn).contDiff.contDiffOn.comp (he_cd i) (fun _ _ ↦ mem_univ _)
    have hΨ_cd : ContDiffOn ℝ 1 (fun w ↦ (C i).Ψ (zeroFirstCoord hn ((e i).symm w)))
        ((e i) '' ball (0 : EuclideanSpace ℝ (Fin n)) (r i)) :=
      ((C i).hΨ_cd.of_le (by norm_num)).comp hz_cd hmaps_z
    exact (contDiffOn_chartInwardNormal (C i)).comp hΨ_cd fun w hw ↦ (C i).hΨ_maps (hmaps_z hw)
  have hM_ex : ∀ i : Fin k, ∃ M : ℝ,
      ∀ w ∈ (e i) '' closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 * r i / 4),
        ‖fderiv ℝ (F i) w‖ ≤ M := fun i ↦ by
    have hcb_sub : closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 * r i / 4) ⊆
        ball (0 : EuclideanSpace ℝ (Fin n)) (r i) :=
      closedBall_subset_ball (by linarith [hr_pos i])
    have hK_comp :
        IsCompact ((e i) '' closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 * r i / 4)) := by
      have hcont : ContinuousOn (e i) (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 * r i / 4)) :=
        (e i).continuousOn.mono (hcb_sub.trans (hr_src i))
      exact (isCompact_closedBall 0 _).image_of_continuousOn hcont
    have hK_sub : (e i) '' closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 * r i / 4) ⊆
        (e i) '' ball (0 : EuclideanSpace ℝ (Fin n)) (r i) :=
      image_mono hcb_sub
    have hfd_cont : ContinuousOn (fderiv ℝ (F i))
        ((e i) '' closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 * r i / 4)) :=
      ((hF_cd i).continuousOn_fderiv_of_isOpen (hW_open i) le_rfl).mono hK_sub
    exact hK_comp.exists_bound_of_continuousOn hfd_cont
  choose M hM using hM_ex
  set K : ℝ := 1 + ∑ i : Fin k, |M i|
  have hK_pos : 0 < K := by
    have hsum : 0 ≤ ∑ i : Fin k, |M i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    linarith
  have hM_le_K : ∀ i : Fin k, M i ≤ K := fun i ↦ by
    have hle : |M i| ≤ ∑ j : Fin k, |M j| :=
      Finset.single_le_sum (f := fun j : Fin k ↦ |M j|)
        (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
    linarith [le_abs_self (M i)]
  -- Step 5: On `boundaryCollar Ω δ`, every point lies in a chart neighborhood where `d` and `∇ d`
  -- coincide with `(e i).symm (·) 0` and `F i`.
  have hlocal_rep : ∀ x ∈ boundaryCollar Ω δ,
      ∃ (i : Fin k) (U_x : Set (EuclideanSpace ℝ (Fin n))),
        IsOpen U_x ∧ x ∈ U_x ∧ U_x ⊆ boundaryCollar Ω δ ∧
        U_x ⊆ (e i) '' ball (0 : EuclideanSpace ℝ (Fin n)) (r i) ∧
        x ∈ (e i) '' closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 * r i / 4) ∧
        (∀ w ∈ U_x, d w = (e i).symm w ⟨0, hn⟩) ∧
        (∀ w ∈ U_x, ∇ d w = F i w) ∧
        (∀ w ∈ U_x, ‖F i w‖ = 1) := by
    intro x hx
    obtain ⟨p, hp, hdp⟩ := hfr_compact.exists_infDist_eq_dist hfr_ne x
    obtain ⟨i, hi_leb⟩ := hleb p hp
    let U_x : Set (EuclideanSpace ℝ (Fin n)) := boundaryCollar Ω δ ∩ ball x (ρ_leb / 6)
    have hUx_open : IsOpen U_x := (isOpen_boundaryCollar hΩ.isOpen δ).inter isOpen_ball
    have hx_Ux : x ∈ U_x := ⟨hx, mem_ball_self (by positivity)⟩
    have hrepr : ∀ w ∈ U_x, ∃ (q z : EuclideanSpace ℝ (Fin n)),
        q ∈ frontier Ω ∧ d w = dist w q ∧
        q ∈ (C i).subDomain (r i / 2) ∧
        z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (3 * r i / 4) ∧
        e i z = w ∧ z ⟨0, hn⟩ = d w ∧
        (C i).Ψ (zeroFirstCoord hn z) = q ∧
        w = q + d w • chartInwardNormal (C i) q := by
      intro w hw
      obtain ⟨q, hq, hdq⟩ := hfr_compact.exists_infDist_eq_dist hfr_ne w
      have hqp : dist q p < ρ_leb := by
        have h1 : dist q w < δ := by
          rw [dist_comm, ← hdq]
          exact (mem_boundaryCollar_iff.mp hw.1).2
        have h2 : dist w x < ρ_leb / 6 := mem_ball.mp hw.2
        have h3 : dist x p < δ := by
          rw [← hdp]
          exact (mem_boundaryCollar_iff.mp hx).2
        calc dist q p ≤ dist q w + dist w p := dist_triangle q w p
          _ ≤ dist q w + (dist w x + dist x p) := add_le_add_right (dist_triangle w x p) _
          _ < δ + (ρ_leb / 6 + δ) := by linarith
          _ ≤ ρ_leb / 3 + (ρ_leb / 6 + ρ_leb / 3) := by linarith
          _ < ρ_leb := by linarith
      have hq_sub : q ∈ (C i).subDomain (r i / 2) := hi_leb (by rwa [mem_ball])
      have hqU : q ∈ (C i).U := (C i).subDomain_subset (r i / 2) hq_sub
      have hΦq_ball : (C i).Φ q ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (r i / 2) :=
        (C i).mapsTo_Φ_subDomain (r i / 2) hq_sub
      have hΦq0 : (C i).Φ q ⟨0, hn⟩ = 0 := ((C i).mem_frontier_iff_Φ_eq_zero hΩ.isOpen hqU).mp hq
      let z : EuclideanSpace ℝ (Fin n) := (C i).Φ q + d w • e₀
      have hz_ball : z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (3 * r i / 4) := by
        rw [mem_ball, dist_zero_right]
        have hΦq_norm : ‖(C i).Φ q‖ < r i / 2 := by
          simpa only [mem_ball, dist_zero_right] using hΦq_ball
        have hdw_nn : 0 ≤ d w := Metric.infDist_nonneg
        have hdw_lt : d w < r i / 4 := (mem_boundaryCollar_iff.mp hw.1).2.trans_le (hδ_r i)
        have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
        calc ‖z‖ ≤ ‖(C i).Φ q‖ + ‖d w • e₀‖ := norm_add_le _ _
          _ = ‖(C i).Φ q‖ + d w := by
              rw [norm_smul, Real.norm_of_nonneg hdw_nn, he₀_norm, mul_one]
          _ < r i / 2 + r i / 4 := add_lt_add hΦq_norm hdw_lt
          _ = 3 * r i / 4 := by ring
      have hz_zf : zeroFirstCoord hn z = (C i).Φ q := by
        simp only [z, e₀, map_add, map_smul, zeroFirstCoord_of_apply_zero hn hΦq0,
          zeroFirstCoord_single_zero, smul_zero, add_zero]
      have hz_0 : z ⟨0, hn⟩ = d w := by
        change (C i).Φ q ⟨0, hn⟩ + d w * e₀ ⟨0, hn⟩ = d w
        rw [hΦq0, zero_add]
        simp [e₀]
      have hΨz : (C i).Ψ (zeroFirstCoord hn z) = q := by rw [hz_zf, (C i).hLeft hqU]
      have hw_eq : w = q + d w • chartInwardNormal (C i) q := by
        rw [chartInwardNormal_eq_neg_c1OutwardNormal hΩ.isOpen (C i) hqU hq]
        exact eq_add_infDist_smul_inwardNormal hΩ (mem_boundaryCollar_iff.mp hw.1).1 hq hdq
      have hez : e i z = w := by
        rw [he_eq i z, tubularMap_apply, hΨz, hz_0]
        exact hw_eq.symm
      exact ⟨q, z, hq, hdq, hq_sub, hz_ball, hez, hz_0, hΨz, hw_eq⟩
    have hUx_sub_W : U_x ⊆ (e i) '' ball (0 : EuclideanSpace ℝ (Fin n)) (r i) := fun w hw ↦ by
      obtain ⟨_, z, -, -, -, hz_ball, hez, -, -, -⟩ := hrepr w hw
      exact ⟨z, ball_subset_ball (by linarith [hr_pos i]) hz_ball, hez⟩
    have hx_K : x ∈ (e i) '' closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 * r i / 4) := by
      obtain ⟨_, z, -, -, -, hz_ball, hez, -, -, -⟩ := hrepr x hx_Ux
      exact ⟨z, ball_subset_closedBall hz_ball, hez⟩
    have hd_eq : ∀ w ∈ U_x, d w = (e i).symm w ⟨0, hn⟩ := fun w hw ↦ by
      obtain ⟨_, z, -, -, -, hz_ball, hez, hz0, -, -⟩ := hrepr w hw
      have hz_src : z ∈ (e i).source :=
        hr_src i (ball_subset_ball (by linarith [hr_pos i]) hz_ball)
      conv_rhs => rw [← hez]
      rw [(e i).left_inv hz_src, hz0]
    have hgrad_eq : ∀ w ∈ U_x, ∇ d w = F i w := fun w hw ↦ by
      obtain ⟨q, z, hq, hdq, -, hz_ball, hez, -, hΨz, hw_eq⟩ := hrepr w hw
      have hz_src : z ∈ (e i).source :=
        hr_src i (ball_subset_ball (by linarith [hr_pos i]) hz_ball)
      have hFw : F i w = chartInwardNormal (C i) q := by
        simp only [F, ← hez, (e i).left_inv hz_src, hΨz]
      have hd_diff : DifferentiableAt ℝ d w := by
        have hcd_w : ContDiffAt ℝ 1 (fun y ↦ (e i).symm y ⟨0, hn⟩) w :=
          (projCoord0 hn).contDiff.contDiffAt.comp w
            ((he_cd i).contDiffAt ((hW_open i).mem_nhds (hUx_sub_W hw)))
        exact (hcd_w.differentiableAt one_ne_zero).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hUx_open.mem_nhds hw) hd_eq)
      have hmin : IsLocalMin (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - q‖ ^ 2 - (d y) ^ 2) w := by
        refine Filter.Eventually.of_forall fun y ↦ ?_
        dsimp only
        have h1 : ‖w - q‖ ^ 2 - (d w) ^ 2 = 0 := by rw [hdq, dist_eq_norm, sub_self]
        have h2 : d y ≤ ‖y - q‖ := by
          rw [← dist_eq_norm]
          exact Metric.infDist_le_dist_of_mem hq
        rw [h1, sub_nonneg]
        exact pow_le_pow_left₀ Metric.infDist_nonneg h2 2
      have hg1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - q‖ ^ 2)
          ((2 : ℝ) • (w - q)) w :=
        TauCeti.hasGradientAt_norm_sq_sub q w
      have hg2 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (d y) ^ 2)
          ((2 * d w) • ∇ d w) w := by
        have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * d w) (d w) := by
          simpa using hasDerivAt_pow 2 (d w)
        exact hpow.comp_hasGradientAt hd_diff.hasGradientAt
      have hgsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - q‖ ^ 2 - (d y) ^ 2)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
            ((2 : ℝ) • (w - q) - (2 * d w) • ∇ d w)) w := by
        have h := hg1.hasFDerivAt.sub hg2.hasFDerivAt
        rwa [← map_sub] at h
      have hzero_dual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          ((2 : ℝ) • (w - q) - (2 * d w) • ∇ d w) = 0 :=
        hgsub.fderiv ▸ hmin.fderiv_eq_zero
      have hzero_vec : (2 : ℝ) • (w - q) - (2 * d w) • ∇ d w = 0 :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective (by rwa [map_zero])
      have hdw_pos : 0 < d w :=
        infDist_frontier_pos_of_mem_isOpen_isBounded hΩ.isOpen hΩ.isBounded
          (mem_boundaryCollar_iff.mp hw.1).1
      have hwq : w - q = d w • F i w := by
        rw [hFw]
        exact sub_eq_of_eq_add' hw_eq
      have hsmul0 : (2 * d w) • (F i w - ∇ d w) = 0 := by
        rw [smul_sub, ← smul_smul, ← hwq]
        exact hzero_vec
      exact (sub_eq_zero.mp ((smul_eq_zero.mp hsmul0).resolve_left (by positivity))).symm
    have hF_norm : ∀ w ∈ U_x, ‖F i w‖ = 1 := fun w hw ↦ by
      obtain ⟨q, z, -, -, hq_sub, hz_ball, hez, -, hΨz, -⟩ := hrepr w hw
      have hz_src : z ∈ (e i).source :=
        hr_src i (ball_subset_ball (by linarith [hr_pos i]) hz_ball)
      have hFw : F i w = chartInwardNormal (C i) q := by
        simp only [F, ← hez, (e i).left_inv hz_src, hΨz]
      rw [hFw]
      exact norm_chartInwardNormal (C i) ((C i).subDomain_subset (r i / 2) hq_sub)
    exact ⟨i, U_x, hUx_open, hx_Ux, inter_subset_left, hUx_sub_W, hx_K, hd_eq, hgrad_eq, hF_norm⟩
  -- Step 6: Assemble the four Gilbarg–Trudinger conclusions on `boundaryCollar Ω δ`.
  have hC2 : ContDiffOn ℝ 2 d (boundaryCollar Ω δ) := by
    rw [(isOpen_boundaryCollar hΩ.isOpen δ).contDiffOn_iff]
    intro x hx
    obtain ⟨i, U_x, hUx_open, hx_Ux, -, hUx_sub_W, -, hd_eq, hgrad_eq, -⟩ := hlocal_rep x hx
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun w ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (F i w),
      ⟨U_x, hUx_open.mem_nhds hx_Ux, fun w hw ↦ ?_⟩, ?_⟩
    · dsimp only
      have hd_diff : DifferentiableAt ℝ d w := by
        have hcd_w : ContDiffAt ℝ 1 (fun y ↦ (e i).symm y ⟨0, hn⟩) w :=
          (projCoord0 hn).contDiff.contDiffAt.comp w
            ((he_cd i).contDiffAt ((hW_open i).mem_nhds (hUx_sub_W hw)))
        exact (hcd_w.differentiableAt one_ne_zero).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hUx_open.mem_nhds hw) hd_eq)
      rw [← hgrad_eq w hw]
      exact hd_diff.hasGradientAt.hasFDerivAt
    · exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap.contDiff
        |>.contDiffAt.comp x ((hF_cd i).contDiffAt ((hW_open i).mem_nhds (hUx_sub_W hx_Ux)))
  have hgrad1 : ∀ x ∈ boundaryCollar Ω δ, ‖∇ d x‖ = 1 := fun x hx ↦ by
    obtain ⟨_, _, _, hx_Ux, -, -, -, -, hgrad_eq, hF_norm⟩ := hlocal_rep x hx
    rw [hgrad_eq x hx_Ux, hF_norm x hx_Ux]
  have hnull : ∀ x ∈ boundaryCollar Ω δ, TauCeti.hessianOperator d x (∇ d x) = 0 := fun x hx ↦ by
    have hd2 : ContDiffAt ℝ 2 d x :=
      hC2.contDiffAt ((isOpen_boundaryCollar hΩ.isOpen δ).mem_nhds hx)
    have hdg : HasFDerivAt (∇ d) (TauCeti.hessianOperator d x) x := hd2.hasFDerivAt_gradient
    have hinner_d := hdg.inner ℝ hdg
    have hev1 : (fun w ↦ ⟪∇ d w, ∇ d w⟫_ℝ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [(isOpen_boundaryCollar hΩ.isOpen δ).mem_nhds hx] with w hw
      rw [real_inner_self_eq_norm_sq, hgrad1 w hw, one_pow]
    have hzero := (hinner_d.congr_of_eventuallyEq hev1.symm).unique (hasFDerivAt_const (1 : ℝ) x)
    have horth : ∀ v : EuclideanSpace ℝ (Fin n),
        ⟪v, TauCeti.hessianOperator d x (∇ d x)⟫_ℝ = 0 := fun v ↦ by
      have hv := congrArg (fun L ↦ L v) hzero
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply,
        fderivInnerCLM_apply] at hv
      have hsymm : ⟪TauCeti.hessianOperator d x v, ∇ d x⟫_ℝ =
          ⟪v, TauCeti.hessianOperator d x (∇ d x)⟫_ℝ :=
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
          hd2.isSelfAdjoint_hessianOperator) v (∇ d x)
      rw [real_inner_comm (∇ d x)] at hv
      rw [real_inner_comm (∇ d x) (TauCeti.hessianOperator d x v)] at hsymm
      linarith
    have hsq := horth (TauCeti.hessianOperator d x (∇ d x))
    rw [real_inner_self_eq_norm_sq] at hsq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hhess : ∀ x ∈ boundaryCollar Ω δ, ‖TauCeti.hessianOperator d x‖ ≤ K := fun x hx ↦ by
    obtain ⟨i, U_x, hUx_open, hx_Ux, -, -, hx_K, -, hgrad_eq, -⟩ := hlocal_rep x hx
    have hfd_eq : TauCeti.hessianOperator d x = fderiv ℝ (F i) x := by
      rw [← TauCeti.fderiv_gradient d x]
      exact Filter.EventuallyEq.fderiv_eq
        (Filter.eventually_of_mem (hUx_open.mem_nhds hx_Ux) hgrad_eq)
    rw [hfd_eq]
    exact (hM i x hx_K).trans (hM_le_K i)
  exact ⟨δ, hδ_pos, K, hK_pos, hC2, hgrad1, hnull, hhess⟩

/-- **Gilbarg–Trudinger Lemma 14.16** (`IsC2Domain` formulation): every bounded `C²` domain
`Ω ⊆ ℝⁿ` (`n ≥ 1`) admits a uniform interior boundary collar `boundaryCollar Ω δ` on which the
boundary distance function is `C²` with unit gradient, vanishing radial Hessian, and uniformly
bounded Hessian operator norm. -/
theorem exists_collar_contDiffOn_two_infDist_frontier_of_isC2Domain {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2Domain hn Ω) :
    ∃ δ > 0, ∃ K > 0,
      ContDiffOn ℝ 2 (fun x ↦ Metric.infDist x (frontier Ω)) (boundaryCollar Ω δ) ∧
      (∀ x ∈ boundaryCollar Ω δ, ‖∇ (fun y ↦ Metric.infDist y (frontier Ω)) x‖ = 1) ∧
      (∀ x ∈ boundaryCollar Ω δ,
        TauCeti.hessianOperator (fun y ↦ Metric.infDist y (frontier Ω)) x
          (∇ (fun y ↦ Metric.infDist y (frontier Ω)) x) = 0) ∧
      (∀ x ∈ boundaryCollar Ω δ,
        ‖TauCeti.hessianOperator (fun y ↦ Metric.infDist y (frontier Ω)) x‖ ≤ K) :=
  exists_collar_contDiffOn_two_infDist_frontier
    ((isC2Domain_iff_isC2AlphaDomain_zero hn Ω).mp hΩ)

end DistanceRegularity

/-! ### Section 2: Chain Rules and Hessian Bounds for Functions of Distance -/

section DistanceCompRegularity

/-- Composition of a `C²` scalar profile `ψ : ℝ → ℝ` with a `C²` distance function `d : E → ℝ`
is `C²` at `x`. -/
theorem contDiffAt_comp_infDist
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : E → ℝ} {ψ : ℝ → ℝ} {x : E}
    (hd : ContDiffAt ℝ 2 d x) (hψ : ContDiffAt ℝ 2 ψ (d x)) :
    ContDiffAt ℝ 2 (ψ ∘ d) x :=
  hψ.comp x hd

end DistanceCompRegularity

section DistanceChainRule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- First-order gradient chain rule: `∇ (ψ ∘ d) x = deriv ψ (d x) • ∇ d x`. -/
theorem gradient_comp_infDist {d : E → ℝ} {ψ : ℝ → ℝ} {x : E}
    (hd : DifferentiableAt ℝ d x) (hψ : DifferentiableAt ℝ ψ (d x)) :
    ∇ (ψ ∘ d) x = deriv ψ (d x) • ∇ d x :=
  (hψ.hasDerivAt.comp_hasGradientAt hd.hasGradientAt).gradient

/-- Second-order Hessian chain rule for `ψ ∘ d`:
`D²(ψ ∘ d)(x) = ψ''(d(x)) (∇d(x) ⊗ ∇d(x)) + ψ'(d(x)) D²d(x)`. -/
theorem hessianOperator_comp_infDist {d : E → ℝ} {ψ : ℝ → ℝ} {x : E}
    (hd : ContDiffAt ℝ 2 d x) (hψ : ContDiffAt ℝ 2 ψ (d x)) :
    TauCeti.hessianOperator (ψ ∘ d) x =
      deriv (deriv ψ) (d x) • TauCeti.PDE.symmRankOne (∇ d x) +
        deriv ψ (d x) • TauCeti.hessianOperator d x := by
  have hev_d : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ d y :=
    (hd.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt two_ne_zero
  have hev_ψ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ ψ (d y) :=
    hd.continuousAt.eventually ((hψ.eventually (by simp)).mono fun t ht ↦
      ht.differentiableAt two_ne_zero)
  have hev_grad : ∇ (ψ ∘ d) =ᶠ[𝓝 x] (fun y ↦ deriv ψ (d y)) • ∇ d := by
    filter_upwards [hev_d, hev_ψ] with y hdy hψy
    exact gradient_comp_infDist hdy hψy
  have hd_diff : DifferentiableAt ℝ d x := hd.differentiableAt two_ne_zero
  have hψ'_diff : DifferentiableAt ℝ (deriv ψ) (d x) := by
    have h1 : ContDiffAt ℝ 1 (deriv ψ) (d x) := by
      have hfd := hψ.fderiv_right (m := 1) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
      have hclm : ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) ∘ fderiv ℝ ψ = deriv ψ := by
        ext t
        exact fderiv_apply_one_eq_deriv
      rw [← hclm]
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp (d x) hfd
    exact h1.differentiableAt one_ne_zero
  have hcomp_deriv : HasFDerivAt (fun y ↦ deriv ψ (d y))
      (deriv (deriv ψ) (d x) • InnerProductSpace.toDual ℝ E (∇ d x)) x :=
    hψ'_diff.hasDerivAt.comp_hasFDerivAt x hd_diff.hasGradientAt.hasFDerivAt
  have hprod := hcomp_deriv.smul hd.hasFDerivAt_gradient
  have hfd_eq : fderiv ℝ (∇ (ψ ∘ d)) x =
      deriv ψ (d x) • TauCeti.hessianOperator d x +
        (deriv (deriv ψ) (d x) • InnerProductSpace.toDual ℝ E (∇ d x)).smulRight (∇ d x) := by
    rw [hev_grad.fderiv_eq, hprod.fderiv]
  rw [← TauCeti.fderiv_gradient, hfd_eq, add_comm]
  congr 1
  ext v
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
    InnerProductSpace.toDual_apply_apply, TauCeti.PDE.symmRankOne_apply, smul_smul, smul_eq_mul]

/-- Radial directional Hessian of `ψ ∘ d`: when `‖∇ d x‖ = 1` and `D²d(x)(∇d(x)) = 0`,
`⟪D²(ψ ∘ d)(x)(∇d(x)), ∇d(x)⟫ = ψ''(d(x))`. -/
theorem inner_hessianOperator_comp_infDist_grad {d : E → ℝ} {ψ : ℝ → ℝ} {x : E}
    (hd : ContDiffAt ℝ 2 d x) (hψ : ContDiffAt ℝ 2 ψ (d x))
    (hgrad : ‖∇ d x‖ = 1) (hnull : TauCeti.hessianOperator d x (∇ d x) = 0) :
    ⟪TauCeti.hessianOperator (ψ ∘ d) x (∇ d x), ∇ d x⟫_ℝ = deriv (deriv ψ) (d x) := by
  rw [hessianOperator_comp_infDist hd hψ]
  simp only [add_apply, smul_apply, TauCeti.PDE.symmRankOne_apply, hnull, smul_zero, add_zero,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hgrad, one_pow, mul_one]

/-- Upper quadratic-form bound for `D²(ψ ∘ d)(x)` on unit vectors when `‖∇ d x‖ = 1`,
`D²d(x)(∇d(x)) = 0`, and `‖D²d(x)‖ ≤ K`:
`⟪D²(ψ ∘ d)(x) v, v⟫ ≤ max (ψ''(d(x))) (|ψ'(d(x))| * K)` for every unit vector `v`. -/
theorem inner_hessianOperator_comp_infDist_le {d : E → ℝ} {ψ : ℝ → ℝ} {x : E} {K : ℝ}
    (hd : ContDiffAt ℝ 2 d x) (hψ : ContDiffAt ℝ 2 ψ (d x))
    (hgrad : ‖∇ d x‖ = 1) (hnull : TauCeti.hessianOperator d x (∇ d x) = 0)
    (hK : ‖TauCeti.hessianOperator d x‖ ≤ K) {v : E} (hv : ‖v‖ = 1) :
    ⟪TauCeti.hessianOperator (ψ ∘ d) x v, v⟫_ℝ ≤
      max (deriv (deriv ψ) (d x)) (|deriv ψ (d x)| * K) := by
  set e : E := ∇ d x
  set H : E →L[ℝ] E := TauCeti.hessianOperator d x
  set t : ℝ := ⟪e, v⟫_ℝ
  set w : E := v - t • e
  have hw_orth : ⟪e, w⟫_ℝ = 0 := by
    simp only [w, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hgrad,
      one_pow, mul_one, t, sub_self]
  have hpyth : t ^ 2 + ‖w‖ ^ 2 = 1 := by
    have hv_eq : v = t • e + w := by simp [w]
    have h1 : ‖v‖ ^ 2 = ‖t • e‖ ^ 2 + ‖w‖ ^ 2 := by
      rw [hv_eq, norm_add_sq_real, real_inner_smul_left, hw_orth, mul_zero, mul_zero, add_zero]
    rw [hv, one_pow, norm_smul, Real.norm_eq_abs, hgrad, mul_one, sq_abs] at h1
    exact h1.symm
  have hHv : H v = H w := by
    have hv_eq : v = t • e + w := by simp [w]
    rw [hv_eq, map_add, map_smul, hnull, smul_zero, zero_add]
  have hH_symm : (H : E →ₗ[ℝ] E).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hd.isSelfAdjoint_hessianOperator
  have hHwe : ⟪H w, e⟫_ℝ = 0 := by
    change ⟪(H : E →ₗ[ℝ] E) w, e⟫_ℝ = 0
    rw [hH_symm w e]
    change ⟪w, H e⟫_ℝ = 0
    rw [hnull, inner_zero_right]
  have hHvv : ⟪H v, v⟫_ℝ = ⟪H w, w⟫_ℝ := by
    have hv_eq : v = t • e + w := by simp [w]
    rw [hHv]
    nth_rw 1 [hv_eq]
    rw [inner_add_right, real_inner_smul_right, hHwe, mul_zero, zero_add]
  have hHww_le : |⟪H w, w⟫_ℝ| ≤ K * ‖w‖ ^ 2 := by
    calc |⟪H w, w⟫_ℝ| ≤ ‖H w‖ * ‖w‖ := abs_real_inner_le_norm (H w) w
      _ ≤ (‖H‖ * ‖w‖) * ‖w‖ := mul_le_mul_of_nonneg_right (H.le_opNorm w) (norm_nonneg w)
      _ = ‖H‖ * ‖w‖ ^ 2 := by ring
      _ ≤ K * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hK (sq_nonneg ‖w‖)
  have hb_term : deriv ψ (d x) * ⟪H w, w⟫_ℝ ≤ |deriv ψ (d x)| * K * ‖w‖ ^ 2 := by
    calc deriv ψ (d x) * ⟪H w, w⟫_ℝ
        ≤ |deriv ψ (d x) * ⟪H w, w⟫_ℝ| := le_abs_self _
      _ = |deriv ψ (d x)| * |⟪H w, w⟫_ℝ| := abs_mul _ _
      _ ≤ |deriv ψ (d x)| * (K * ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left hHww_le (abs_nonneg _)
      _ = |deriv ψ (d x)| * K * ‖w‖ ^ 2 := by ring
  rw [hessianOperator_comp_infDist hd hψ]
  simp only [add_apply, smul_apply, inner_add_left, real_inner_smul_left,
    TauCeti.PDE.inner_symmRankOne_self]
  change deriv (deriv ψ) (d x) * t ^ 2 + deriv ψ (d x) * ⟪H v, v⟫_ℝ ≤ _
  rw [hHvv]
  set M : ℝ := max (deriv (deriv ψ) (d x)) (|deriv ψ (d x)| * K)
  calc deriv (deriv ψ) (d x) * t ^ 2 + deriv ψ (d x) * ⟪H w, w⟫_ℝ
      ≤ deriv (deriv ψ) (d x) * t ^ 2 + |deriv ψ (d x)| * K * ‖w‖ ^ 2 :=
        add_le_add_right hb_term _
    _ ≤ M * t ^ 2 + M * ‖w‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg t))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ‖w‖))
    _ = M * (t ^ 2 + ‖w‖ ^ 2) := by ring
    _ = M := by rw [hpyth, mul_one]

end DistanceChainRule

/-! ### Section 3: Non-Vacuity Witnesses on Euclidean Balls -/

section BallWitnesses

/-- Explicit boundary distance formula inside any open ball `ball c R` (`R > 0`) in a nontrivial
real normed space: `Metric.infDist x (frontier (ball c R)) = R - ‖x - c‖`. -/
theorem infDist_frontier_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (c : E) {R : ℝ} (hR : 0 < R) {x : E} (hx : x ∈ ball c R) :
    Metric.infDist x (frontier (ball c R)) = R - ‖x - c‖ := by
  have hfr : frontier (ball c R) = sphere c R := by
    rw [frontier, closure_ball c hR.ne', isOpen_ball.interior_eq, closedBall_sdiff_ball]
  rw [hfr]
  have hne : (sphere c R).Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine ⟨c + (R / ‖v‖) • v, ?_⟩
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
  refine le_antisymm ?_ ((Metric.le_infDist hne).mpr fun y hy ↦ ?_)
  · by_cases hxc : x = c
    · subst hxc
      obtain ⟨y, hy⟩ := hne
      rw [sub_self, norm_zero, sub_zero]
      have hdy : dist x y = R := by rw [dist_comm]; exact mem_sphere.mp hy
      exact (Metric.infDist_le_dist_of_mem hy).trans_eq hdy
    · have hnorm_pos : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxc)
      have hnorm_lt : ‖x - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hx
      let y : E := c + (R / ‖x - c‖) • (x - c)
      have hy : y ∈ sphere c R := by
        rw [mem_sphere, dist_eq_norm]
        simp only [y, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity : 0 ≤ R / ‖x - c‖),
          div_mul_cancel₀ _ hnorm_pos.ne']
      have hdist_xy : dist x y = R - ‖x - c‖ := by
        rw [dist_comm, dist_eq_norm]
        have hsub : y - x = (R / ‖x - c‖ - 1) • (x - c) := by
          simp only [y, sub_smul, one_smul]
          abel
        have hcoeff : 0 < R / ‖x - c‖ - 1 := sub_pos.mpr ((one_lt_div hnorm_pos).mpr hnorm_lt)
        rw [hsub, norm_smul, Real.norm_of_nonneg hcoeff.le, sub_mul,
          div_mul_cancel₀ _ hnorm_pos.ne', one_mul]
      exact (Metric.infDist_le_dist_of_mem hy).trans_eq hdist_xy
  · have hyR : ‖y - c‖ = R := by simpa [mem_sphere, dist_eq_norm] using hy
    have htri : ‖y - c‖ ≤ ‖y - x‖ + ‖x - c‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (y - x) (x - c)
    rw [dist_comm, dist_eq_norm]
    linarith

/-- Non-vacuity witness: the unit ball in `ℝ²` is a `C²` domain. -/
theorem isC2Domain_unitBall_two :
    IsC2Domain (by decide : 0 < 2) (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  isC2Domain_ball (by decide : 0 < 2) 0 zero_lt_one

/-- Non-vacuity witness for Gilbarg–Trudinger Lemma 14.16 on the unit ball in `ℝ²`: the collar
is nonempty, the distance equals `1 - ‖x‖` throughout the collar, and all four regularity and
Hessian properties hold simultaneously. -/
theorem exists_collar_unitBall_two :
    ∃ δ > 0, ∃ K > 0,
      (boundaryCollar (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) δ).Nonempty ∧
      (∀ x ∈ boundaryCollar (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) δ,
        Metric.infDist x (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) = 1 - ‖x‖) ∧
      ContDiffOn ℝ 2 (fun x ↦ Metric.infDist x (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)))
        (boundaryCollar (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) δ) ∧
      (∀ x ∈ boundaryCollar (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) δ,
        ‖∇ (fun y ↦ Metric.infDist y (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))) x‖ =
          1) ∧
      (∀ x ∈ boundaryCollar (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) δ,
        TauCeti.hessianOperator
            (fun y ↦ Metric.infDist y (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))) x
            (∇ (fun y ↦ Metric.infDist y (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))) x) =
          0) ∧
      (∀ x ∈ boundaryCollar (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) δ,
        ‖TauCeti.hessianOperator
            (fun y ↦ Metric.infDist y (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))) x‖ ≤
          K) := by
  obtain ⟨δ, hδ, K, hK, hC2, hgrad, hnull, hhess⟩ :=
    exists_collar_contDiffOn_two_infDist_frontier_of_isC2Domain isC2Domain_unitBall_two
  have hform : ∀ x ∈ boundaryCollar (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) δ,
      Metric.infDist x (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) = 1 - ‖x‖ :=
    fun x hx ↦ by
      simpa only [sub_zero] using
        infDist_frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one
          (mem_boundaryCollar_iff.mp hx).1
  have hne : (boundaryCollar (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) δ).Nonempty := by
    set s : ℝ := min (δ / 2) (1 / 2)
    have hs_pos : 0 < s := lt_min (half_pos hδ) (by norm_num)
    have hs_lt_δ : s < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hs_le_half : s ≤ 1 / 2 := min_le_right _ _
    let x₀ : EuclideanSpace ℝ (Fin 2) := (1 - s) • EuclideanSpace.single 0 (1 : ℝ)
    have hx₀_norm : ‖x₀‖ = 1 - s := by
      simp [x₀, norm_smul, PiLp.norm_single, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - s)]
    have hx₀_ball : x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_ball, dist_zero_right, hx₀_norm]
      linarith
    refine ⟨x₀, mem_boundaryCollar_iff.mpr ⟨hx₀_ball, ?_⟩⟩
    have hd := infDist_frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one hx₀_ball
    rw [sub_zero, hx₀_norm] at hd
    linarith
  exact ⟨δ, hδ, K, hK, hne, hform, hC2, hgrad, hnull, hhess⟩

end BallWitnesses

end EllipticPDE
