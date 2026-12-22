/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.DirectionalCalculus

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Directional Second-Order Tangent Calculus under Metric Subregularity

Second-order tangent-set calculus for smooth constraint systems `g ⁻¹' C` under directional
metric subregularity (`HasDirMSCQWith`, `HasDirMSCQ`, and `dirSubregModulus`):

1. **Second-order tangent representation**: under `HasDirMSCQ g C xBar u`,
   `ContDiffAt ℝ 1 g xBar`, `HasFDerivAt g Dg xBar`, and `HasFDerivAt (fderiv ℝ g) D2g xBar` (or
   `ContDiffAt ℝ 2 g xBar`), `secondOrderTangentSet (g ⁻¹' C) xBar u =`
   `{p | Dg p + D2g u u ∈ secondOrderTangentSet C (g xBar) (Dg u)}`.
2. **Second-order distance estimate and nonemptiness transfer**: in finite dimension,
   `Metric.infDist p (secondOrderTangentSet (g ⁻¹' C) xBar u) ≤`
   `κ * Metric.infDist (Dg p + D2g u u) (secondOrderTangentSet C (g xBar) (Dg u))`, both for any
   `κ` from `HasDirMSCQWith g C xBar u κ` (and uniformly on an open neighborhood `U` of `uBar`) and
   for the exact directional subregularity modulus `κ = dirSubregModulus g C xBar u`, together with
   nonemptiness transfer `(secondOrderTangentSet C (g xBar) (Dg u)).Nonempty →`
   `(secondOrderTangentSet (g ⁻¹' C) xBar u).Nonempty`.
3. **`[Nontrivial]` witnesses**: positive `EuclideanSpace ℝ (Fin 2)` witness on `coordAxesSet`
   exhibiting the nontrivial curvature shift `D2g e₀ e₀ = 2 • e₁` (`-2 • e₁ ∈ T²_S`), and negative
   witness on `ℝ` (`x ↦ x ^ 2` into `Set.Iic 0`) showing `secondOrderTangentSet (g ⁻¹' C) 0 1 = ∅`
   without `HasDirMSCQ`.

## Main declarations

- `VariationalAnalysis.secondOrderTangentSet_preimage_eq_of_hasDirMSCQ`,
  `VariationalAnalysis.secondOrderTangentSet_preimage_eq_of_contDiffAt_two`,
  `VariationalAnalysis.infDist_secondOrderTangentSet_preimage_le_of_hasDirMSCQWith`,
  `VariationalAnalysis.infDist_secondOrderTangentSet_preimage_le_dirSubregModulus`,
  `VariationalAnalysis.nonempty_secondOrderTangentSet_preimage_of_hasDirMSCQ`,
  `VariationalAnalysis.exists_isOpen_nhds_secondOrder_calculus_of_hasDirMSCQWith`.
- `VariationalAnalysis.dirSecondOrder_calculus_coordAxesSet_witness`,
  `VariationalAnalysis.not_secondOrderTangentSet_preimage_sq_zero_witness`.

## References

* Matúš Benko, Helmut Gfrerer, Jane J. Ye, Jin Zhang, Jinchuan Zhou, *Second-Order Optimality
  Conditions for General Nonconvex Optimization Problems and Variational Analysis of Disjunctive
  Systems*, arXiv:2203.10015 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology Pointwise InnerProductSpace

namespace VariationalAnalysis

section SecondOrderCalculus

private lemma second_order_taylor_remainder {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    {g : H₁ → H₂} {Dg : H₁ →L[ℝ] H₂} {D2g : H₁ →L[ℝ] (H₁ →L[ℝ] H₂)} {xBar : H₁}
    (hg1 : ContDiffAt ℝ 1 g xBar) (hg_fd : HasFDerivAt g Dg xBar)
    (hg2 : HasFDerivAt (fderiv ℝ g) D2g xBar) (u p : H₁) {t : ℕ → ℝ} {pSeq : ℕ → H₁}
    (ht_pos : ∀ k, 0 < t k) (ht0 : Tendsto t atTop (𝓝 0)) (hp : Tendsto pSeq atTop (𝓝 p)) :
    Tendsto (fun k ↦ ((1 / 2 : ℝ) * t k ^ 2)⁻¹ •
        (g (xBar + t k • u + ((1 / 2 : ℝ) * t k ^ 2) • pSeq k) -
          (g xBar + t k • Dg u + ((1 / 2 : ℝ) * t k ^ 2) • (Dg (pSeq k) + D2g u u))))
      atTop (𝓝 0) := by
  let v : ℕ → H₁ := fun k ↦ t k • u + ((1 / 2 : ℝ) * t k ^ 2) • pSeq k
  have hv_lim : Tendsto v atTop (𝓝 0) := by
    have h2 : Tendsto (fun k ↦ ((1 / 2 : ℝ) * t k ^ 2) • pSeq k) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds.mul (ht0.pow 2)).smul hp)
    simpa [v] using (ht0.smul_const u).add h2
  have hev_c1 : ∀ᶠ y in 𝓝 xBar, ContDiffAt ℝ 1 g y := hg1.eventually (by decide)
  obtain ⟨r, hr, hr_c1⟩ := Metric.mem_nhds_iff.mp hev_c1
  let M : ℝ := ‖u‖ + 1
  have hM_pos : 0 < M := by positivity
  have hM_ev : ∀ᶠ k in atTop, ‖v k‖ ≤ M * t k := by
    have hp_bd : ∀ᶠ k in atTop, ‖pSeq k‖ ≤ ‖p‖ + 1 :=
      (hp.eventually (Metric.ball_mem_nhds p zero_lt_one)).mono fun k hk ↦ by
        have htri := norm_add_le (pSeq k - p) p
        rw [sub_add_cancel] at htri
        linarith [show ‖pSeq k - p‖ < 1 by simpa [Metric.mem_ball, dist_eq_norm] using hk]
    have ht_small : ∀ᶠ k in atTop, (1 / 2 : ℝ) * t k * (‖p‖ + 1) ≤ 1 := by
      have hlim : Tendsto (fun k ↦ (1 / 2 : ℝ) * t k * (‖p‖ + 1)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul ht0).mul_const (‖p‖ + 1)
      exact (hlim.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
    filter_upwards [hp_bd, ht_small] with k hpk htk
    have htk0 : 0 ≤ t k := (ht_pos k).le
    have h12 : 0 ≤ (1 / 2 : ℝ) * t k := by positivity
    calc ‖v k‖ ≤ ‖t k • u‖ + ‖((1 / 2 : ℝ) * t k ^ 2) • pSeq k‖ := norm_add_le _ _
      _ = t k * ‖u‖ + ((1 / 2 : ℝ) * t k ^ 2) * ‖pSeq k‖ := by
          rw [norm_smul, Real.norm_of_nonneg htk0, norm_smul, Real.norm_of_nonneg (by positivity)]
      _ = t k * (‖u‖ + (1 / 2 : ℝ) * t k * ‖pSeq k‖) := by ring
      _ ≤ t k * (‖u‖ + (1 / 2 : ℝ) * t k * (‖p‖ + 1)) := by gcongr
      _ ≤ t k * (‖u‖ + 1) := by gcongr
      _ = M * t k := by ring
  have hrem_quad : Tendsto (fun k ↦ ((1 / 2 : ℝ) * t k ^ 2)⁻¹ •
      (g (xBar + v k) - g xBar - Dg (v k) - (1 / 2 : ℝ) • D2g (v k) (v k))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    let η : ℝ := ε / (4 * M ^ 2)
    have hη_pos : 0 < η := div_pos hε (by positivity)
    have hfd_fderiv := hg2.isLittleO.bound hη_pos
    rw [hg_fd.fderiv] at hfd_fderiv
    obtain ⟨δ', hδ'_pos, hδ'_ball⟩ := Metric.mem_nhds_iff.mp hfd_fderiv
    let δ : ℝ := min r δ'
    have hδ_pos : 0 < δ := lt_min hr hδ'_pos
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hv_lim.eventually (Metric.ball_mem_nhds 0 hδ_pos))
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp hM_ev
    refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
    have hv_lt : ‖v k‖ < δ := by
      simpa [Metric.mem_ball, dist_zero_right] using hK₁ k ((le_max_left _ _).trans hk)
    have hv_bd := hK₂ k ((le_max_right _ _).trans hk)
    let φ : ℝ → H₂ := fun s ↦
      g (xBar + s • v k) - g xBar - s • Dg (v k) - ((1 / 2 : ℝ) * s ^ 2) • D2g (v k) (v k)
    let φ' : ℝ → H₂ := fun s ↦ (fderiv ℝ g (xBar + s • v k) - Dg - D2g (s • v k)) (v k)
    have hderiv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' s) (Icc (0 : ℝ) 1) s := fun s hs ↦ by
      have hx_ball : xBar + s • v k ∈ Metric.ball xBar r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt
          (hv_lt.trans_le (min_le_left _ _))
      have hgc1 := ((hr_c1 hx_ball).differentiableAt one_ne_zero).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ ↦ xBar + s • v k) (v k) s := by
        simpa using ((hasDerivAt_id s).smul_const (v k)).const_add xBar
      have h1 : HasDerivAt (fun s : ℝ ↦ g (xBar + s • v k)) (fderiv ℝ g (xBar + s • v k) (v k)) s :=
        HasFDerivAt.comp_hasDerivAt s hgc1 hline
      have h2 : HasDerivAt (fun _ : ℝ ↦ g xBar) 0 s := hasDerivAt_const s (g xBar)
      have h3 : HasDerivAt (fun s : ℝ ↦ s • Dg (v k)) (Dg (v k)) s := by
        simpa using (hasDerivAt_id s).smul_const (Dg (v k))
      have h4 : HasDerivAt (fun s : ℝ ↦ ((1 / 2 : ℝ) * s ^ 2) • D2g (v k) (v k))
          (s • D2g (v k) (v k)) s := by
        have hs2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) s s := by
          have h := (hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)
          convert h using 1
          ring
        exact hs2.smul_const (D2g (v k) (v k))
      have htot := ((h1.sub h2).sub h3).sub h4
      refine (htot.congr_deriv ?_).hasDerivWithinAt
      simp [φ']
    have hbound : ∀ s ∈ Ico (0 : ℝ) 1, ‖φ' s‖ ≤ η * ‖v k‖ ^ 2 := fun s hs ↦ by
      have hs_ball : xBar + s • v k ∈ Metric.ball xBar δ' := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs.2.le).trans_lt
          (hv_lt.trans_le (min_le_right _ _))
      have h_op : ‖fderiv ℝ g (xBar + s • v k) - Dg - D2g (s • v k)‖ ≤ η * ‖s • v k‖ := by
        have h := hδ'_ball hs_ball
        simpa [add_sub_cancel_left] using h
      calc ‖φ' s‖ ≤ ‖fderiv ℝ g (xBar + s • v k) - Dg - D2g (s • v k)‖ * ‖v k‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (η * ‖s • v k‖) * ‖v k‖ := mul_le_mul_of_nonneg_right h_op (norm_nonneg _)
        _ = η * (s * ‖v k‖) * ‖v k‖ := by rw [norm_smul, Real.norm_of_nonneg hs.1]
        _ ≤ η * (1 * ‖v k‖) * ‖v k‖ := by gcongr; exact hs.2.le
        _ = η * ‖v k‖ ^ 2 := by ring
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hφ1 : φ 1 = g (xBar + v k) - g xBar - Dg (v k) - (1 / 2 : ℝ) • D2g (v k) (v k) := by
      simp [φ]
    rw [hφ0, sub_zero, hφ1] at hmvt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    calc ((1 / 2 : ℝ) * t k ^ 2)⁻¹ *
          ‖g (xBar + v k) - g xBar - Dg (v k) - (1 / 2 : ℝ) • D2g (v k) (v k)‖
        ≤ ((1 / 2 : ℝ) * t k ^ 2)⁻¹ * (η * ‖v k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (by positivity))
      _ ≤ ((1 / 2 : ℝ) * t k ^ 2)⁻¹ * (η * (M * t k) ^ 2) := by gcongr
      _ = ε / 2 := by dsimp [η]; field_simp [(ht_pos k).ne', hM_pos.ne']; ring
      _ < ε := half_lt_self hε
  have hbilin : Tendsto (fun k ↦ ((1 / 2 : ℝ) * t k ^ 2)⁻¹ •
      ((1 / 2 : ℝ) • D2g (v k) (v k) - ((1 / 2 : ℝ) * t k ^ 2) • D2g u u)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ ((1 / 2 : ℝ) * t k) • (D2g u) (pSeq k)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds.mul ht0).smul ((D2g u).continuous.tendsto p |>.comp hp))
    have h2 : Tendsto (fun k ↦ ((1 / 2 : ℝ) * t k) • (D2g (pSeq k)) u) atTop (𝓝 0) := by
      have hc : Tendsto (fun k ↦ (D2g (pSeq k)) u) atTop (𝓝 ((D2g p) u)) :=
        (((ContinuousLinearMap.apply ℝ H₂ u).comp D2g).continuous.tendsto p).comp hp
      simpa using (tendsto_const_nhds.mul ht0).smul hc
    have h3 : Tendsto (fun k ↦ ((1 / 4 : ℝ) * t k ^ 2) • (D2g (pSeq k)) (pSeq k)) atTop (𝓝 0) := by
      have hc : Tendsto (fun k ↦ (D2g (pSeq k)) (pSeq k)) atTop (𝓝 ((D2g p) p)) :=
        (isBoundedBilinearMap_apply.continuous.tendsto _).comp
          (((D2g.continuous.tendsto p).comp hp).prodMk_nhds hp)
      simpa using (tendsto_const_nhds.mul (ht0.pow 2)).smul hc
    have hsum := (h1.add h2).add h3
    rw [add_zero, add_zero] at hsum
    refine hsum.congr fun k ↦ ?_
    have h_exp : D2g (v k) (v k) = t k ^ 2 • D2g u u +
        ((1 / 2 : ℝ) * t k ^ 3) • D2g u (pSeq k) +
        ((1 / 2 : ℝ) * t k ^ 3) • D2g (pSeq k) u +
        ((1 / 4 : ℝ) * t k ^ 4) • D2g (pSeq k) (pSeq k) := by
      dsimp [v]
      simp only [map_add, map_smul, add_apply, smul_apply]
      module
    have hsub : (1 / 2 : ℝ) • D2g (v k) (v k) - ((1 / 2 : ℝ) * t k ^ 2) • D2g u u =
        ((1 / 4 : ℝ) * t k ^ 3) • D2g u (pSeq k) +
        ((1 / 4 : ℝ) * t k ^ 3) • D2g (pSeq k) u +
        ((1 / 8 : ℝ) * t k ^ 4) • D2g (pSeq k) (pSeq k) := by
      rw [h_exp]; module
    rw [hsub, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    have ht_ne : t k ≠ 0 := (ht_pos k).ne'
    congr 1
    · congr 1 <;> [congr 1; congr 1] <;> (field_simp [ht_ne]; ring)
    · congr 1; field_simp [ht_ne]; ring
  have htot := hrem_quad.add hbilin
  rw [add_zero] at htot
  refine htot.congr fun k ↦ ?_
  have hDg : Dg (v k) = t k • Dg u + ((1 / 2 : ℝ) * t k ^ 2) • Dg (pSeq k) := by
    dsimp [v]; simp only [map_add, map_smul]
  rw [← smul_add]
  congr 1
  have hid : g (xBar + t k • u + ((1 / 2 : ℝ) * t k ^ 2) • pSeq k) = g (xBar + v k) := by
    dsimp [v]; rw [add_assoc]
  rw [hid, hDg, smul_add]
  abel

/-- Second-order tangent preimage formula (`HasFDerivAt` form):
if `HasDirMSCQ g C xBar u`, `hg1 : ContDiffAt ℝ 1 g xBar`, `hg_fd : HasFDerivAt g Dg xBar`, and
`hg2 : HasFDerivAt (fderiv ℝ g) D2g xBar`, then `secondOrderTangentSet (g ⁻¹' C) xBar u =`
`{p | Dg p + D2g u u ∈ secondOrderTangentSet C (g xBar) (Dg u)}`. -/
theorem secondOrderTangentSet_preimage_eq_of_hasDirMSCQ {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {g : H₁ → H₂} {Dg : H₁ →L[ℝ] H₂} {D2g : H₁ →L[ℝ] (H₁ →L[ℝ] H₂)} {C : Set H₂} {xBar u : H₁}
    (hsub : HasDirMSCQ g C xBar u) (hg1 : ContDiffAt ℝ 1 g xBar) (hg_fd : HasFDerivAt g Dg xBar)
    (hg2 : HasFDerivAt (fderiv ℝ g) D2g xBar) :
    secondOrderTangentSet (g ⁻¹' C) xBar u =
      {p | Dg p + D2g u u ∈ secondOrderTangentSet C (g xBar) (Dg u)} := by
  ext p
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hp
    obtain ⟨t, pSeq, ht_pos, ht0, hp_lim, hmem⟩ := mem_secondOrderTangentSet_iff.mp hp
    let qSeq : ℕ → H₂ := fun k ↦ ((1 / 2 : ℝ) * t k ^ 2)⁻¹ •
      (g (xBar + t k • u + ((1 / 2 : ℝ) * t k ^ 2) • pSeq k) - (g xBar + t k • Dg u))
    have hq_lim : Tendsto qSeq atTop (𝓝 (Dg p + D2g u u)) := by
      have hlin : Tendsto (fun k ↦ Dg (pSeq k) + D2g u u) atTop (𝓝 (Dg p + D2g u u)) :=
        ((Dg.continuous.tendsto p).comp hp_lim).add tendsto_const_nhds
      have htot := hlin.add (second_order_taylor_remainder hg1 hg_fd hg2 u p ht_pos ht0 hp_lim)
      rw [add_zero] at htot
      refine htot.congr fun k ↦ ?_
      dsimp [qSeq]
      have ht2 : 0 < (1 / 2 : ℝ) * t k ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (ht_pos k))
      have hhalf : ((1 / 2 : ℝ) * t k ^ 2)⁻¹ • ((1 / 2 : ℝ) * t k ^ 2) • (Dg (pSeq k) + D2g u u) =
          Dg (pSeq k) + D2g u u := by
        rw [smul_smul, inv_mul_cancel₀ ht2.ne', one_smul]
      conv_lhs => lhs; rw [← hhalf]
      rw [← smul_add]
      congr 1
      abel
    refine mem_secondOrderTangentSet_iff.mpr ⟨t, qSeq, ht_pos, ht0, hq_lim, fun k ↦ ?_⟩
    have heq : g xBar + t k • Dg u + ((1 / 2 : ℝ) * t k ^ 2) • qSeq k =
        g (xBar + t k • u + ((1 / 2 : ℝ) * t k ^ 2) • pSeq k) := by
      have ht2 : 0 < (1 / 2 : ℝ) * t k ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (ht_pos k))
      dsimp [qSeq]
      rw [smul_smul, mul_inv_cancel₀ ht2.ne', one_smul]
      abel
    exact heq ▸ hmem k
  · intro hq
    rcases hsub with ⟨κ, hκ, hx, δ, hδ, ρ, hρ, hbound⟩
    obtain ⟨t, qSeq, ht_pos, ht0, hq_lim, hCmem⟩ := mem_secondOrderTangentSet_iff.mp hq
    have hdir_ev := eventually_smul_mem_dirNhd hδ hρ (fun k ↦ (ht_pos k).le) ht0
      (show Tendsto (fun k ↦ u + ((1 / 2 : ℝ) * t k) • p) atTop (𝓝 u) by
        simpa using tendsto_const_nhds.add ((tendsto_const_nhds.mul ht0).smul_const p))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hdir_ev
    let t' : ℕ → ℝ := fun k ↦ t (k + N)
    let q' : ℕ → H₂ := fun k ↦ qSeq (k + N)
    have ht'_pos : ∀ k, 0 < t' k := fun k ↦ ht_pos (k + N)
    have ht2 : ∀ k, 0 < (1 / 2 : ℝ) * t' k ^ 2 := fun k ↦
      mul_pos (by norm_num) (sq_pos_of_pos (ht'_pos k))
    have ht'0 : Tendsto t' atTop (𝓝 0) := ht0.comp (tendsto_add_atTop_nat N)
    have hq'_lim : Tendsto q' atTop (𝓝 (Dg p + D2g u u)) := hq_lim.comp (tendsto_add_atTop_nat N)
    let xSeq : ℕ → H₁ := fun k ↦ xBar + t' k • u + ((1 / 2 : ℝ) * t' k ^ 2) • p
    have hinf_o : Tendsto (fun k ↦ ((1 / 2 : ℝ) * t' k ^ 2)⁻¹ * Metric.infDist (xSeq k) (g ⁻¹' C))
        atTop (𝓝 0) := by
      have hrem_o := second_order_taylor_remainder hg1 hg_fd hg2 u p ht'_pos ht'0 tendsto_const_nhds
      have hdiff : Tendsto (fun k ↦ κ * ‖((1 / 2 : ℝ) * t' k ^ 2)⁻¹ •
          (g (xSeq k) - (g xBar + t' k • Dg u + ((1 / 2 : ℝ) * t' k ^ 2) • (Dg p + D2g u u))) +
          ((Dg p + D2g u u) - q' k)‖) atTop (𝓝 0) := by
        have hsum := hrem_o.add ((tendsto_const_nhds (x := Dg p + D2g u u)).sub hq'_lim)
        rw [sub_self, add_zero] at hsum
        simpa only [mul_zero] using (tendsto_zero_iff_norm_tendsto_zero.mp hsum).const_mul κ
      refine squeeze_zero
        (fun k ↦ mul_nonneg (inv_nonneg.mpr (ht2 k).le) Metric.infDist_nonneg) (fun k ↦ ?_) hdiff
      have hdir_k : xSeq k - xBar ∈ dirNhd δ ρ u := by
        have heq : xSeq k - xBar = t' k • (u + ((1 / 2 : ℝ) * t' k) • p) := by
          dsimp [xSeq]; rw [smul_add, smul_smul]; ring_nf; abel
        rw [heq]; exact hN (k + N) (Nat.le_add_left N k)
      have hb := hbound (xSeq k) hdir_k
      have him : Metric.infDist (g (xSeq k)) C ≤
          ‖g (xSeq k) - (g xBar + t' k • Dg u + ((1 / 2 : ℝ) * t' k ^ 2) • q' k)‖ := by
        simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := g (xSeq k)) (hCmem (k + N))
      have hnorm_eq : ((1 / 2 : ℝ) * t' k ^ 2)⁻¹ *
          ‖g (xSeq k) - (g xBar + t' k • Dg u + ((1 / 2 : ℝ) * t' k ^ 2) • q' k)‖ =
          ‖((1 / 2 : ℝ) * t' k ^ 2)⁻¹ •
            (g (xSeq k) - (g xBar + t' k • Dg u + ((1 / 2 : ℝ) * t' k ^ 2) • (Dg p + D2g u u))) +
            ((Dg p + D2g u u) - q' k)‖ := by
        calc ((1 / 2 : ℝ) * t' k ^ 2)⁻¹ *
              ‖g (xSeq k) - (g xBar + t' k • Dg u + ((1 / 2 : ℝ) * t' k ^ 2) • q' k)‖
            = ‖((1 / 2 : ℝ) * t' k ^ 2)⁻¹ •
                (g (xSeq k) - (g xBar + t' k • Dg u + ((1 / 2 : ℝ) * t' k ^ 2) • q' k))‖ := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht2 k).le)]
          _ = _ := by
              congr 1
              have h1 : ((1 / 2 : ℝ) * t' k ^ 2)⁻¹ •
                  (((1 / 2 : ℝ) * t' k ^ 2) • q' k) = q' k := by
                rw [smul_smul, inv_mul_cancel₀ (ht2 k).ne', one_smul]
              have h2 : ((1 / 2 : ℝ) * t' k ^ 2)⁻¹ •
                  (((1 / 2 : ℝ) * t' k ^ 2) • (Dg p + D2g u u)) = Dg p + D2g u u := by
                rw [smul_smul, inv_mul_cancel₀ (ht2 k).ne', one_smul]
              conv_lhs => rw [smul_sub, smul_add, smul_add, h1]
              conv_rhs => lhs; rw [smul_sub, smul_add, smul_add, h2]
              abel
      calc ((1 / 2 : ℝ) * t' k ^ 2)⁻¹ * Metric.infDist (xSeq k) (g ⁻¹' C)
          ≤ ((1 / 2 : ℝ) * t' k ^ 2)⁻¹ * (κ *
              ‖g (xSeq k) - (g xBar + t' k • Dg u + ((1 / 2 : ℝ) * t' k ^ 2) • q' k)‖) :=
            mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left him hκ.le))
              (inv_nonneg.mpr (ht2 k).le)
        _ = _ := by rw [← hnorm_eq]; ring
    have hex : ∀ k : ℕ, ∃ z ∈ g ⁻¹' C, dist (xSeq k) z <
        Metric.infDist (xSeq k) (g ⁻¹' C) + ((1 / 2 : ℝ) * t' k ^ 2) / ((k : ℝ) + 1) := fun k ↦
      (Metric.infDist_lt_iff ⟨xBar, hx⟩).mp
        (lt_add_of_pos_right _ (div_pos (ht2 k) (by positivity)))
    choose z hz_mem hz_dist using hex
    refine mem_secondOrderTangentSet_iff.mpr
      ⟨t', fun k ↦ ((1 / 2 : ℝ) * t' k ^ 2)⁻¹ • (z k - (xBar + t' k • u)), ht'_pos, ht'0, ?_,
        fun k ↦ ?_⟩
    · have h_inv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h_rhs : Tendsto (fun k ↦ ((1 / 2 : ℝ) * t' k ^ 2)⁻¹ * Metric.infDist (xSeq k) (g ⁻¹' C) +
          ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa using hinf_o.add h_inv
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) h_rhs
      have heq : ((1 / 2 : ℝ) * t' k ^ 2)⁻¹ • (z k - (xBar + t' k • u)) - p =
          ((1 / 2 : ℝ) * t' k ^ 2)⁻¹ • (z k - xSeq k) := by
        dsimp [xSeq]
        calc ((1 / 2 : ℝ) * t' k ^ 2)⁻¹ • (z k - (xBar + t' k • u)) - p
            = ((1 / 2 : ℝ) * t' k ^ 2)⁻¹ • (z k - (xBar + t' k • u)) -
                ((1 / 2 : ℝ) * t' k ^ 2)⁻¹ • (((1 / 2 : ℝ) * t' k ^ 2) • p) := by
              rw [smul_smul, inv_mul_cancel₀ (ht2 k).ne', one_smul]
          _ = ((1 / 2 : ℝ) * t' k ^ 2)⁻¹ •
                (z k - (xBar + t' k • u + ((1 / 2 : ℝ) * t' k ^ 2) • p)) := by
              rw [← smul_sub, sub_sub]
      rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht2 k).le), norm_sub_rev,
        ← dist_eq_norm]
      have hmul : ((1 / 2 : ℝ) * t' k ^ 2)⁻¹ * (((1 / 2 : ℝ) * t' k ^ 2) / ((k : ℝ) + 1)) =
          ((k : ℝ) + 1)⁻¹ := by
        field_simp [(ht'_pos k).ne']
      calc ((1 / 2 : ℝ) * t' k ^ 2)⁻¹ * dist (xSeq k) (z k)
          ≤ ((1 / 2 : ℝ) * t' k ^ 2)⁻¹ *
              (Metric.infDist (xSeq k) (g ⁻¹' C) + ((1 / 2 : ℝ) * t' k ^ 2) / ((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (hz_dist k).le (inv_nonneg.mpr (ht2 k).le)
        _ = ((1 / 2 : ℝ) * t' k ^ 2)⁻¹ * Metric.infDist (xSeq k) (g ⁻¹' C) + ((k : ℝ) + 1)⁻¹ := by
            rw [mul_add, hmul]
    · have heq : xBar + t' k • u +
          ((1 / 2 : ℝ) * t' k ^ 2) • (((1 / 2 : ℝ) * t' k ^ 2)⁻¹ • (z k - (xBar + t' k • u))) =
          z k := by
        rw [smul_smul, mul_inv_cancel₀ (ht2 k).ne', one_smul, add_sub_cancel]
      exact heq ▸ hz_mem k

/-- Second-order tangent preimage formula (`ContDiffAt ℝ 2` form): if `HasDirMSCQ g C xBar u`
and `hg : ContDiffAt ℝ 2 g xBar`, then
`secondOrderTangentSet (g ⁻¹' C) xBar u =`
`{p | fderiv ℝ g xBar p + fderiv ℝ (fderiv ℝ g) xBar u u ∈`
`secondOrderTangentSet C (g xBar) (fderiv ℝ g xBar u)}`. -/
theorem secondOrderTangentSet_preimage_eq_of_contDiffAt_two {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {g : H₁ → H₂} {C : Set H₂} {xBar u : H₁}
    (hsub : HasDirMSCQ g C xBar u) (hg : ContDiffAt ℝ 2 g xBar) :
    secondOrderTangentSet (g ⁻¹' C) xBar u =
      {p | fderiv ℝ g xBar p + fderiv ℝ (fderiv ℝ g) xBar u u ∈
        secondOrderTangentSet C (g xBar) (fderiv ℝ g xBar u)} :=
  secondOrderTangentSet_preimage_eq_of_hasDirMSCQ hsub (hg.of_le one_le_two)
    (hg.differentiableAt (by norm_num)).hasFDerivAt
    (((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt)

private lemma exists_secondOrderTangent_le_of_hasDirMSCQWith {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {g : H₁ → H₂} {Dg : H₁ →L[ℝ] H₂} {D2g : H₁ →L[ℝ] (H₁ →L[ℝ] H₂)} {C : Set H₂}
    {xBar u p : H₁} {q : H₂} {κ : ℝ} (hsub : HasDirMSCQWith g C xBar u κ)
    (hg1 : ContDiffAt ℝ 1 g xBar) (hg_fd : HasFDerivAt g Dg xBar)
    (hg2 : HasFDerivAt (fderiv ℝ g) D2g xBar)
    (hq : q ∈ secondOrderTangentSet C (g xBar) (Dg u)) :
    ∃ pBar ∈ secondOrderTangentSet (g ⁻¹' C) xBar u, dist p pBar ≤ κ * dist (Dg p + D2g u u) q := by
  obtain ⟨hκ, hx, δ, hδ, ρ, hρ, hbound⟩ := hsub
  obtain ⟨t, qSeq, ht_pos, ht0, hq_lim, hCmem⟩ := mem_secondOrderTangentSet_iff.mp hq
  have hdir_ev := eventually_smul_mem_dirNhd hδ hρ (fun k ↦ (ht_pos k).le) ht0
    (show Tendsto (fun k ↦ u + ((1 / 2 : ℝ) * t k) • p) atTop (𝓝 u) by
      simpa using tendsto_const_nhds.add ((tendsto_const_nhds.mul ht0).smul_const p))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hdir_ev
  let t' : ℕ → ℝ := fun k ↦ t (k + N)
  let q' : ℕ → H₂ := fun k ↦ qSeq (k + N)
  have ht'_pos : ∀ k, 0 < t' k := fun k ↦ ht_pos (k + N)
  have ht2 : ∀ k, 0 < (1 / 2 : ℝ) * t' k ^ 2 := fun k ↦
    mul_pos (by norm_num) (sq_pos_of_pos (ht'_pos k))
  have ht'0 : Tendsto t' atTop (𝓝 0) := ht0.comp (tendsto_add_atTop_nat N)
  have hq'_lim : Tendsto q' atTop (𝓝 q) := hq_lim.comp (tendsto_add_atTop_nat N)
  let xSeq : ℕ → H₁ := fun k ↦ xBar + t' k • u + ((1 / 2 : ℝ) * t' k ^ 2) • p
  have hex : ∀ k : ℕ, ∃ z ∈ g ⁻¹' C, dist (xSeq k) z <
      Metric.infDist (xSeq k) (g ⁻¹' C) + ((1 / 2 : ℝ) * t' k ^ 2) / ((k : ℝ) + 1) := fun k ↦
    (Metric.infDist_lt_iff ⟨xBar, hx⟩).mp
      (lt_add_of_pos_right _ (div_pos (ht2 k) (by positivity)))
  choose z hz_mem hz_dist using hex
  let pSeq : ℕ → H₁ := fun k ↦ ((1 / 2 : ℝ) * t' k ^ 2)⁻¹ • (z k - (xBar + t' k • u))
  let err : ℕ → H₂ := fun k ↦ ((1 / 2 : ℝ) * t' k ^ 2)⁻¹ •
    (g (xSeq k) - (g xBar + t' k • Dg u + ((1 / 2 : ℝ) * t' k ^ 2) • (Dg p + D2g u u)))
  have hp_bd : ∀ k, ‖pSeq k - p‖ ≤ κ * ‖err k + (Dg p + D2g u u - q' k)‖ + ((k : ℝ) + 1)⁻¹ :=
    fun k ↦ by
      have hdir_k : xSeq k - xBar ∈ dirNhd δ ρ u := by
        have heq : xSeq k - xBar = t' k • (u + ((1 / 2 : ℝ) * t' k) • p) := by
          dsimp [xSeq]; rw [smul_add, smul_smul]; ring_nf; abel
        rw [heq]; exact hN (k + N) (Nat.le_add_left N k)
      have hb := hbound (xSeq k) hdir_k
      have him : Metric.infDist (g (xSeq k)) C ≤
          ‖g (xSeq k) - (g xBar + t' k • Dg u + ((1 / 2 : ℝ) * t' k ^ 2) • q' k)‖ := by
        simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := g (xSeq k)) (hCmem (k + N))
      have heq_p : pSeq k - p = ((1 / 2 : ℝ) * t' k ^ 2)⁻¹ • (z k - xSeq k) := by
        dsimp [pSeq, xSeq]
        calc ((1 / 2 : ℝ) * t' k ^ 2)⁻¹ • (z k - (xBar + t' k • u)) - p
            = ((1 / 2 : ℝ) * t' k ^ 2)⁻¹ • (z k - (xBar + t' k • u)) -
                ((1 / 2 : ℝ) * t' k ^ 2)⁻¹ • (((1 / 2 : ℝ) * t' k ^ 2) • p) := by
              rw [smul_smul, inv_mul_cancel₀ (ht2 k).ne', one_smul]
          _ = ((1 / 2 : ℝ) * t' k ^ 2)⁻¹ •
                (z k - (xBar + t' k • u + ((1 / 2 : ℝ) * t' k ^ 2) • p)) := by
              rw [← smul_sub, sub_sub]
      have hnorm_eq : ((1 / 2 : ℝ) * t' k ^ 2)⁻¹ *
          ‖g (xSeq k) - (g xBar + t' k • Dg u + ((1 / 2 : ℝ) * t' k ^ 2) • q' k)‖ =
          ‖err k + (Dg p + D2g u u - q' k)‖ := by
        calc ((1 / 2 : ℝ) * t' k ^ 2)⁻¹ *
              ‖g (xSeq k) - (g xBar + t' k • Dg u + ((1 / 2 : ℝ) * t' k ^ 2) • q' k)‖
            = ‖((1 / 2 : ℝ) * t' k ^ 2)⁻¹ •
                (g (xSeq k) - (g xBar + t' k • Dg u + ((1 / 2 : ℝ) * t' k ^ 2) • q' k))‖ := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht2 k).le)]
          _ = _ := by
              congr 1; dsimp [err]
              have h1 : ((1 / 2 : ℝ) * t' k ^ 2)⁻¹ •
                  (((1 / 2 : ℝ) * t' k ^ 2) • q' k) = q' k := by
                rw [smul_smul, inv_mul_cancel₀ (ht2 k).ne', one_smul]
              have h2 : ((1 / 2 : ℝ) * t' k ^ 2)⁻¹ •
                  (((1 / 2 : ℝ) * t' k ^ 2) • (Dg p + D2g u u)) = Dg p + D2g u u := by
                rw [smul_smul, inv_mul_cancel₀ (ht2 k).ne', one_smul]
              conv_lhs => rw [smul_sub, smul_add, smul_add, h1]
              conv_rhs => lhs; rw [smul_sub, smul_add, smul_add, h2]
              abel
      have hmul : ((1 / 2 : ℝ) * t' k ^ 2)⁻¹ * (((1 / 2 : ℝ) * t' k ^ 2) / ((k : ℝ) + 1)) =
          ((k : ℝ) + 1)⁻¹ := by
        field_simp [(ht'_pos k).ne']
      rw [heq_p, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht2 k).le), norm_sub_rev,
        ← dist_eq_norm]
      calc ((1 / 2 : ℝ) * t' k ^ 2)⁻¹ * dist (xSeq k) (z k)
          ≤ ((1 / 2 : ℝ) * t' k ^ 2)⁻¹ *
              (Metric.infDist (xSeq k) (g ⁻¹' C) + ((1 / 2 : ℝ) * t' k ^ 2) / ((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (hz_dist k).le (inv_nonneg.mpr (ht2 k).le)
        _ ≤ ((1 / 2 : ℝ) * t' k ^ 2)⁻¹ *
              (κ * ‖g (xSeq k) - (g xBar + t' k • Dg u + ((1 / 2 : ℝ) * t' k ^ 2) • q' k)‖ +
              ((1 / 2 : ℝ) * t' k ^ 2) / ((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (hb.trans (mul_le_mul_of_nonneg_left him hκ.le)) le_rfl)
              (inv_nonneg.mpr (ht2 k).le)
        _ = κ * ‖err k + (Dg p + D2g u u - q' k)‖ + ((k : ℝ) + 1)⁻¹ := by
            rw [mul_add, ← mul_assoc, mul_comm _ κ, mul_assoc, hnorm_eq, hmul]
  have herr_lim : Tendsto err atTop (𝓝 0) :=
    second_order_taylor_remainder hg1 hg_fd hg2 u p ht'_pos ht'0 tendsto_const_nhds
  have hlim_rhs : Tendsto (fun k ↦ κ * ‖err k + (Dg p + D2g u u - q' k)‖ + ((k : ℝ) + 1)⁻¹)
      atTop (𝓝 (κ * ‖Dg p + D2g u u - q‖ + 0)) := by
    have h1 : Tendsto (fun k ↦ err k + (Dg p + D2g u u - q' k)) atTop
        (𝓝 (0 + (Dg p + D2g u u - q))) := herr_lim.add (tendsto_const_nhds.sub hq'_lim)
    rw [zero_add] at h1
    have h_inv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    exact (h1.norm.const_mul κ).add h_inv
  rw [add_zero] at hlim_rhs
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (hlim_rhs.eventually (Metric.ball_mem_nhds (κ * ‖Dg p + D2g u u - q‖) zero_lt_one))
  let R₀ : ℝ := κ * ‖Dg p + D2g u u - q‖ + 1
  have hp_ball : ∀ k, pSeq (k + K) ∈ Metric.closedBall p R₀ := fun k ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hlt := hK (k + K) (Nat.le_add_left K k)
    rw [Real.dist_eq, abs_lt] at hlt
    linarith [hp_bd (k + K)]
  obtain ⟨pBar, _, φ, hφ_mono, hpBar_lim⟩ :=
    (isCompact_closedBall p R₀).tendsto_subseq hp_ball
  have hpBar_mem : pBar ∈ secondOrderTangentSet (g ⁻¹' C) xBar u := by
    refine mem_secondOrderTangentSet_iff.mpr
      ⟨fun k ↦ t' (φ k + K), fun k ↦ pSeq (φ k + K), fun k ↦ ht'_pos _,
        (ht'0.comp (tendsto_add_atTop_nat K)).comp hφ_mono.tendsto_atTop, hpBar_lim, fun k ↦ ?_⟩
    have heq : xBar + t' (φ k + K) • u + ((1 / 2 : ℝ) * t' (φ k + K) ^ 2) • pSeq (φ k + K) =
        z (φ k + K) := by
      dsimp [pSeq]; rw [smul_smul, mul_inv_cancel₀ (ht2 _).ne', one_smul, add_sub_cancel]
    exact heq ▸ hz_mem (φ k + K)
  have hpBar_le : dist p pBar ≤ κ * dist (Dg p + D2g u u) q := by
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev p pBar]
    have hlim_lhs : Tendsto (fun k ↦ ‖pSeq (φ k + K) - p‖) atTop (𝓝 ‖pBar - p‖) :=
      (hpBar_lim.sub_const p).norm
    exact le_of_tendsto_of_tendsto hlim_lhs
      ((hlim_rhs.comp (tendsto_add_atTop_nat K)).comp hφ_mono.tendsto_atTop)
      (Eventually.of_forall fun k ↦ hp_bd (φ k + K))
  exact ⟨pBar, hpBar_mem, hpBar_le⟩

/-- Second-order tangent preimage distance bound (`HasDirMSCQWith` form): in finite dimension, if
`HasDirMSCQWith g C xBar u κ`, `hg1 : ContDiffAt ℝ 1 g xBar`, `hg_fd : HasFDerivAt g Dg xBar`,
and `hg2 : HasFDerivAt (fderiv ℝ g) D2g xBar`, then for every `p : H₁`,
`Metric.infDist p (secondOrderTangentSet (g ⁻¹' C) xBar u) ≤`
`κ * Metric.infDist (Dg p + D2g u u) (secondOrderTangentSet C (g xBar) (Dg u))`. -/
theorem infDist_secondOrderTangentSet_preimage_le_of_hasDirMSCQWith {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {g : H₁ → H₂} {Dg : H₁ →L[ℝ] H₂} {D2g : H₁ →L[ℝ] (H₁ →L[ℝ] H₂)} {C : Set H₂}
    {xBar u p : H₁} {κ : ℝ} (hsub : HasDirMSCQWith g C xBar u κ)
    (hg1 : ContDiffAt ℝ 1 g xBar) (hg_fd : HasFDerivAt g Dg xBar)
    (hg2 : HasFDerivAt (fderiv ℝ g) D2g xBar) :
    Metric.infDist p (secondOrderTangentSet (g ⁻¹' C) xBar u) ≤
      κ * Metric.infDist (Dg p + D2g u u) (secondOrderTangentSet C (g xBar) (Dg u)) := by
  by_cases hne : (secondOrderTangentSet C (g xBar) (Dg u)).Nonempty
  · have hκ := hsub.pos
    rw [← div_le_iff₀' hκ]
    refine (Metric.le_infDist (x := Dg p + D2g u u) hne).mpr fun q hq ↦ ?_
    rw [div_le_iff₀' hκ]
    obtain ⟨pBar, hpBar_mem, hpBar_le⟩ :=
      exists_secondOrderTangent_le_of_hasDirMSCQWith hsub hg1 hg_fd hg2 hq
    exact (Metric.infDist_le_dist_of_mem hpBar_mem).trans hpBar_le
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hpre_empty : secondOrderTangentSet (g ⁻¹' C) xBar u = ∅ := by
      rw [secondOrderTangentSet_preimage_eq_of_hasDirMSCQ ⟨κ, hsub⟩ hg1 hg_fd hg2, hne]
      ext q; simp
    rw [hne, hpre_empty, Metric.infDist_empty, Metric.infDist_empty, mul_zero]

/-- Second-order tangent preimage distance bound (`dirSubregModulus` form): in finite dimension, if
`HasDirMSCQ g C xBar u`, `hg1 : ContDiffAt ℝ 1 g xBar`, `hg_fd : HasFDerivAt g Dg xBar`,
and `hg2 : HasFDerivAt (fderiv ℝ g) D2g xBar`, then the exact second-order tangent distance bound
holds with `κ = dirSubregModulus g C xBar u`. -/
theorem infDist_secondOrderTangentSet_preimage_le_dirSubregModulus {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {g : H₁ → H₂} {Dg : H₁ →L[ℝ] H₂} {D2g : H₁ →L[ℝ] (H₁ →L[ℝ] H₂)} {C : Set H₂}
    {xBar u p : H₁} (hsub : HasDirMSCQ g C xBar u)
    (hg1 : ContDiffAt ℝ 1 g xBar) (hg_fd : HasFDerivAt g Dg xBar)
    (hg2 : HasFDerivAt (fderiv ℝ g) D2g xBar) :
    Metric.infDist p (secondOrderTangentSet (g ⁻¹' C) xBar u) ≤
      dirSubregModulus g C xBar u *
        Metric.infDist (Dg p + D2g u u) (secondOrderTangentSet C (g xBar) (Dg u)) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let d : ℝ := Metric.infDist (Dg p + D2g u u) (secondOrderTangentSet C (g xBar) (Dg u))
  have hd_nn : 0 ≤ d := Metric.infDist_nonneg
  let κ : ℝ := dirSubregModulus g C xBar u + ε / (d + 1)
  have hκ_gt : dirSubregModulus g C xBar u < κ := lt_add_of_pos_right _ (by positivity)
  have hbd := infDist_secondOrderTangentSet_preimage_le_of_hasDirMSCQWith
    (hasDirMSCQWith_of_dirSubregModulus_lt hsub hκ_gt) hg1 hg_fd hg2 (p := p)
  have hε_le : (ε / (d + 1)) * d ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  calc Metric.infDist p (secondOrderTangentSet (g ⁻¹' C) xBar u) ≤ κ * d := hbd
    _ = dirSubregModulus g C xBar u * d + (ε / (d + 1)) * d := by dsimp [κ]; ring
    _ ≤ dirSubregModulus g C xBar u * d + ε := by linarith

/-- Second-order tangent nonemptiness transfer: in finite dimension on the domain `H₁`, under
`HasDirMSCQ g C xBar u`, `ContDiffAt ℝ 1 g xBar`, `HasFDerivAt g Dg xBar`, and
`HasFDerivAt (fderiv ℝ g) D2g xBar`, nonemptiness of `secondOrderTangentSet C (g xBar) (Dg u)`
implies nonemptiness of `secondOrderTangentSet (g ⁻¹' C) xBar u`. -/
theorem nonempty_secondOrderTangentSet_preimage_of_hasDirMSCQ {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {g : H₁ → H₂} {Dg : H₁ →L[ℝ] H₂} {D2g : H₁ →L[ℝ] (H₁ →L[ℝ] H₂)} {C : Set H₂}
    {xBar u : H₁} (hsub : HasDirMSCQ g C xBar u) (hg1 : ContDiffAt ℝ 1 g xBar)
    (hg_fd : HasFDerivAt g Dg xBar) (hg2 : HasFDerivAt (fderiv ℝ g) D2g xBar)
    (hne : (secondOrderTangentSet C (g xBar) (Dg u)).Nonempty) :
    (secondOrderTangentSet (g ⁻¹' C) xBar u).Nonempty := by
  obtain ⟨κ, hsub⟩ := hsub
  obtain ⟨q, hq⟩ := hne
  obtain ⟨pBar, hpBar, _⟩ :=
    exists_secondOrderTangent_le_of_hasDirMSCQWith (p := 0) hsub hg1 hg_fd hg2 hq
  exact ⟨pBar, hpBar⟩

/-- Second-order directional calculus on a common open neighborhood:
under `HasDirMSCQWith g C xBar uBar κ` and `ContDiffAt ℝ 2 g xBar` in finite dimension, there
exists an open neighborhood `U` of `uBar` on which the exact second-order tangent representation,
uniform `κ`-distance bound, and nonemptiness transfer hold for every
`u ∈ posTangentConeAt (g ⁻¹' C) xBar ∩ U`. -/
theorem exists_isOpen_nhds_secondOrder_calculus_of_hasDirMSCQWith {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {g : H₁ → H₂} {C : Set H₂} {xBar uBar : H₁} {κ : ℝ}
    (hsub : HasDirMSCQWith g C xBar uBar κ) (hg : ContDiffAt ℝ 2 g xBar) :
    let Dg := fderiv ℝ g xBar
    let D2g := fderiv ℝ (fderiv ℝ g) xBar
    ∃ U : Set H₁, IsOpen U ∧ uBar ∈ U ∧
      ∀ u ∈ posTangentConeAt (g ⁻¹' C) xBar ∩ U,
        secondOrderTangentSet (g ⁻¹' C) xBar u =
          {p | Dg p + D2g u u ∈ secondOrderTangentSet C (g xBar) (Dg u)} ∧
        ((secondOrderTangentSet C (g xBar) (Dg u)).Nonempty →
          (secondOrderTangentSet (g ⁻¹' C) xBar u).Nonempty) ∧
        ∀ p : H₁, Metric.infDist p (secondOrderTangentSet (g ⁻¹' C) xBar u) ≤
          κ * Metric.infDist (Dg p + D2g u u) (secondOrderTangentSet C (g xBar) (Dg u)) := by
  intro Dg D2g
  obtain ⟨U, hU_open, huBar, _, _, _, _, hU⟩ := hsub.exists_isOpen_nhds
  have hg1 : ContDiffAt ℝ 1 g xBar := hg.of_le one_le_two
  have hg_fd : HasFDerivAt g Dg xBar := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hg2 : HasFDerivAt (fderiv ℝ g) D2g xBar :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  refine ⟨U, hU_open, huBar, fun u ⟨_, huU⟩ ↦
    ⟨secondOrderTangentSet_preimage_eq_of_hasDirMSCQ ⟨κ, (hU u huU).2⟩ hg1 hg_fd hg2,
      nonempty_secondOrderTangentSet_preimage_of_hasDirMSCQ ⟨κ, (hU u huU).2⟩ hg1 hg_fd hg2,
      fun p ↦ infDist_secondOrderTangentSet_preimage_le_of_hasDirMSCQWith
        (hU u huU).2 hg1 hg_fd hg2⟩⟩

end SecondOrderCalculus

/-! ### Part 2: `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` second-order tangent preimage witness on `EuclideanSpace ℝ (Fin 2)`:
for `g x = (x₀, x₁ + x₀²)` into `coordAxesSet` at `xBar = 0` in direction `e₀`,
`secondOrderTangentSet (g ⁻¹' coordAxesSet) 0 e₀ = {p | p 1 + 2 = 0}` and
`-2 • e₁ ∈ secondOrderTangentSet (g ⁻¹' coordAxesSet) 0 e₀` (exhibiting the nontrivial curvature
term `D2g e₀ e₀ = 2 • e₁`). -/
theorem dirSecondOrder_calculus_coordAxesSet_witness :
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
      x 0 • EuclideanSpace.single 0 1 + (x 1 + x 0 ^ 2) • EuclideanSpace.single 1 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    HasDirMSCQ g coordAxesSet 0 e₀ ∧
      secondOrderTangentSet (g ⁻¹' coordAxesSet) 0 e₀ = {p | p 1 + 2 = 0} ∧
      ((-2 : ℝ) • e₁) ∈ secondOrderTangentSet (g ⁻¹' coordAxesSet) 0 e₀ := by
  intro g e₀ e₁
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hg2 : ContDiffAt ℝ 2 g 0 := by
    have hc0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := p0.contDiff
    have hc1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 + x 0 ^ 2) :=
      p1.contDiff.add (hc0.pow 2)
    exact ((hc0.smul contDiff_const).add (hc1.smul contDiff_const)).contDiffAt
  have hderiv : HasFDerivAt g (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0 := by
    have hp0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) p0 0 := p0.hasFDerivAt
    have hp1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) p1 0 := p1.hasFDerivAt
    have hp0_sq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2) (0 : _ →L[ℝ] ℝ) 0 := by
      simpa [p0] using (hp0.pow 2)
    have htot := (hp0.smul_const e₀).add ((hp1.add hp0_sq).smul_const e₁)
    convert htot using 1
    ext v i; fin_cases i <;> simp [p0, p1, e₀, e₁]
  let D2g : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    ((2 : ℝ) • p0).smulRight (p0.smulRight e₁)
  have hfd_fderiv : HasFDerivAt (fderiv ℝ g) D2g 0 := by
    have hfg_eq : fderiv ℝ g = fun x ↦
        p0.smulRight e₀ + (p1 + (2 * x 0) • p0).smulRight e₁ := by
      ext x v i
      have hfd_x : HasFDerivAt g (p0.smulRight e₀ + (p1 + (2 * x 0) • p0).smulRight e₁) x := by
        have hp0' : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) p0 x := p0.hasFDerivAt
        have hp1' : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) p1 x := p1.hasFDerivAt
        have hsq' : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2)
            ((2 * x 0) • p0) x := by
          simpa [smul_smul, mul_comm] using hp0'.pow 2
        exact (hp0'.smul_const e₀).add ((hp1'.add hsq').smul_const e₁)
      rw [hfd_x.fderiv]
    rw [hfg_eq]
    have hp0_fd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (2 * x 0) • p0) (((2 : ℝ) • p0).smulRight p0) 0 := by
      have h2x0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * x 0) ((2 : ℝ) • p0) 0 :=
        p0.hasFDerivAt.const_mul 2
      simpa using h2x0.smul_const p0
    let smR : (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) →L[ℝ]
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))).flip e₁
    have hadd_fd := (hasFDerivAt_const p1 0).add hp0_fd
    have hcomp := smR.hasFDerivAt.comp 0 hadd_fd
    have htot := (hasFDerivAt_const (p0.smulRight e₀) 0).add hcomp
    convert htot using 1
    · ext x v i; simp [smR]; ring
    · ext v w i; simp [D2g, smR, p0, e₁]
  have hmscq : HasDirMSCQ g coordAxesSet 0 e₀ := by
    refine hasDirMSCQ_of_directionalNondegeneracy isClosed_coordAxesSet
      (by simp [g, mem_coordAxesSet_iff]) (hg2.of_le one_le_two) hderiv ?_
    intro yStar _ hadj
    simpa [ContinuousLinearMap.adjoint_id] using hadj
  have ht2_axes : secondOrderTangentSet coordAxesSet (g 0) (ContinuousLinearMap.id ℝ _ e₀) =
      {q | q 1 = 0} := by
    have hg0 : g 0 = 0 := by ext i; fin_cases i <;> simp [g]
    rw [hg0, ContinuousLinearMap.id_apply, secondOrderTangentSet_of_isPolyhedralSet
      isPolyhedralSet_coordAxesSet zero_mem_coordAxesSet e₀]
    have hpos_tan : posTangentConeAt coordAxesSet 0 = coordAxesSet := by
      have hcone : ∀ c : ℝ, 0 ≤ c → ∀ z ∈ coordAxesSet, c • z ∈ coordAxesSet :=
        fun c _ z hz ↦ by simp [mem_coordAxesSet_iff] at hz ⊢; tauto
      have heq0 : ((0 : EuclideanSpace ℝ (Fin 2)) + ·) '' coordAxesSet = coordAxesSet := by simp
      conv_lhs => rw [← heq0]
      exact posTangentConeAt_cone_eq isClosed_coordAxesSet hcone 0
    rw [hpos_tan]
    ext q
    simp only [Set.mem_ofPred_eq, mem_posTangentConeAt_iff_exists_seq_pos]
    constructor
    · rintro ⟨t, qSeq, ht_pos, ht0, hq_tend, hmem⟩
      have hev : ∀ᶠ k in atTop, (e₀ + t k • qSeq k) 0 ≠ 0 := by
        have hlim : Tendsto (fun k ↦ (e₀ + t k • qSeq k) 0) atTop (𝓝 1) := by
          have h0 : Tendsto (fun k ↦ e₀ + t k • qSeq k) atTop (𝓝 e₀) := by
            simpa using tendsto_const_nhds.add (ht0.smul hq_tend)
          have h1 := ((p0.continuous.tendsto e₀).comp h0)
          simpa [p0, e₀, Function.comp_def] using h1
        exact (hlim.eventually (Ioi_mem_nhds zero_lt_one)).mono fun _ h ↦ h.ne'
      have hq1 : ∀ᶠ k in atTop, qSeq k 1 = 0 := hev.mono fun k hk ↦ by
        have hk' := (mem_coordAxesSet_iff.mp (hmem k)).resolve_left hk
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₀] at hk'
        have he01 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) 1 = 0 := by simp
        rw [he01, zero_add] at hk'
        exact (mul_eq_zero.mp hk').resolve_left (ht_pos k).ne'
      have hlim1 : Tendsto (fun k ↦ qSeq k 1) atTop (𝓝 (q 1)) :=
        (p1.continuous.tendsto q).comp hq_tend
      exact tendsto_nhds_unique hlim1 (tendsto_const_nhds.congr' (hq1.mono fun _ h ↦ h.symm))
    · intro hq1
      refine ⟨fun k ↦ ((k : ℝ) + 1)⁻¹, fun _ ↦ q, fun _ ↦ by positivity,
        by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
        tendsto_const_nhds, fun k ↦ ?_⟩
      exact Or.inr (by simp [e₀, hq1])
  have ht2_eq : secondOrderTangentSet (g ⁻¹' coordAxesSet) 0 e₀ = {p | p 1 + 2 = 0} := by
    rw [secondOrderTangentSet_preimage_eq_of_hasDirMSCQ hmscq (hg2.of_le one_le_two) hderiv
      hfd_fderiv, ht2_axes]
    ext p
    simp only [Set.mem_ofPred_eq, ContinuousLinearMap.id_apply, PiLp.add_apply]
    have hD2 : D2g e₀ e₀ 1 = 2 := by simp [D2g, p0, e₀, e₁]
    rw [hD2]
  have hmem_neg2 : ((-2 : ℝ) • e₁) ∈ secondOrderTangentSet (g ⁻¹' coordAxesSet) 0 e₀ := by
    rw [ht2_eq]; simp [e₁]
  exact ⟨hmscq, ht2_eq, hmem_neg2⟩

/-- Negative `[Nontrivial]` witness on `ℝ`: without `HasDirMSCQ`, `g x = x ^ 2` into `Set.Iic 0`
at `xBar = 0` in direction `u = 1` satisfies `Dg 1 = 0 ∈ secondOrderTangentSet (Set.Iic 0) 0 0`,
yet `secondOrderTangentSet (g ⁻¹' Set.Iic 0) 0 1 = ∅`. -/
theorem not_secondOrderTangentSet_preimage_sq_zero_witness :
    secondOrderTangentSet ((fun x : ℝ ↦ x ^ 2) ⁻¹' Set.Iic 0) 0 1 = ∅ ∧
      (0 : ℝ) ∈ secondOrderTangentSet (Set.Iic 0) ((0 : ℝ) ^ 2)
        ((fderiv ℝ (fun x : ℝ ↦ x ^ 2) 0) 1) := by
  have hpre : (fun x : ℝ ↦ x ^ 2) ⁻¹' Set.Iic 0 = {0} := by
    ext x; simp [le_antisymm_iff]
  have ht2 : secondOrderTangentSet ((fun x : ℝ ↦ x ^ 2) ⁻¹' Set.Iic 0) 0 1 = ∅ := by
    rw [hpre]
    exact Set.eq_empty_of_forall_notMem fun p hp ↦ by
      obtain ⟨t, pSeq, ht_pos, ht0, hp_lim, hmem⟩ := mem_secondOrderTangentSet_iff.mp hp
      have h0 : ∀ k, t k + ((1 / 2 : ℝ) * t k ^ 2) * pSeq k = 0 := fun k ↦ by
        simpa using hmem k
      have hlim1 : Tendsto (fun k ↦ 1 + ((1 / 2 : ℝ) * t k) * pSeq k) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add ((tendsto_const_nhds.mul ht0).mul hp_lim)
      have h0' : ∀ k, 1 + ((1 / 2 : ℝ) * t k) * pSeq k = 0 := fun k ↦ by
        have hk := h0 k
        have heq : t k * (1 + ((1 / 2 : ℝ) * t k) * pSeq k) = 0 := by linarith
        exact (mul_eq_zero.mp heq).resolve_left (ht_pos k).ne'
      have h10 := tendsto_nhds_unique hlim1 (tendsto_const_nhds.congr fun k ↦ (h0' k).symm)
      norm_num at h10
  have hfd : HasFDerivAt (fun x : ℝ ↦ x ^ 2) (0 : ℝ →L[ℝ] ℝ) 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).hasFDerivAt
  have hmem0 : (0 : ℝ) ∈ secondOrderTangentSet (Set.Iic 0) ((0 : ℝ) ^ 2)
      ((fderiv ℝ (fun x : ℝ ↦ x ^ 2) 0) 1) := by
    rw [hfd.fderiv, zero_apply, show (0 : ℝ) ^ 2 = 0 by norm_num,
      secondOrderTangentSet_zero_eq_posTangentConeAt]
    exact zero_mem_posTangentConeAt_of_mem le_rfl
  exact ⟨ht2, hmem0⟩

end Witnesses

end VariationalAnalysis
