/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Hyperboloid-Smoothing Multiplier Bound under Metric Subregularity

Axiom-free multiplier extraction under local metric subregularity via hyperboloid smoothing
`z ↦ √(‖z‖² + μ²)` (under standard Lean axioms):

1. **Smooth constraint multiplier bound**:
   if `C` is closed, `p ∈ g ⁻¹' C`, `g` is `C¹` at `p`, `g` satisfies local metric subregularity
   around `p` with constant `κ > 0`, and `xStar ∈ innerFrechetNormalCone (g ⁻¹' C) p`, then there
   exists `yStar ∈ innerLimitingNormalCone C (g p)` with `(fderiv ℝ g p).adjoint yStar = xStar`
   and `‖yStar‖ ≤ κ * ‖xStar‖`.
2. **Affine specialization**: `q ↦ A q + b` specialization for second-order tangent calculus.
3. **`[Nontrivial]` witnesses**: positive nonconvex `coordAxesSet` witness on
   `EuclideanSpace ℝ (Fin 2)` and negative witness on `ℝ` showing necessity of subregularity.

## Main declarations

All declarations below are in `namespace VariationalAnalysis`:

- `exists_mem_limitingNormalCone_of_infDist_preimage_le_of_mem_frechetNormalCone`,
  `exists_mem_limitingNormalCone_of_infDist_affine_preimage_le`,
  `exists_mem_limitingNormalCone_coordAxesSet_witness`,
  `not_exists_mem_limitingNormalCone_sq_zero_witness`.

## References

* Matúš Benko, Helmut Gfrerer, Jane J. Ye, Jin Zhang, Jinchuan Zhou, *Second-Order Optimality
  Conditions for General Nonconvex Optimization Problems and Variational Analysis of Disjunctive
  Systems*, arXiv:2203.10015 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology Pointwise InnerProductSpace

namespace VariationalAnalysis

section HyperboloidMultiplier

private lemma hasFDerivAt_sqrt_norm_sq_add_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (z₀ : H) {μ : ℝ} (hμ : 0 < μ) :
    HasFDerivAt (fun z : H ↦ Real.sqrt (‖z‖ ^ 2 + μ ^ 2))
      (innerSL ℝ ((Real.sqrt (‖z₀‖ ^ 2 + μ ^ 2))⁻¹ • z₀)) z₀ := by
  have hsq : HasFDerivAt (fun z : H ↦ ‖z‖ ^ 2 + μ ^ 2) ((2 : ℕ) • innerSL ℝ z₀) z₀ :=
    (hasStrictFDerivAt_norm_sq z₀).hasFDerivAt.add_const (μ ^ 2)
  have hpos : ‖z₀‖ ^ 2 + μ ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hμ)).ne'
  have hsqrt := hsq.sqrt hpos
  convert hsqrt using 1
  ext v
  simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
    real_inner_smul_left, smul_eq_mul]
  have hs_ne : Real.sqrt (‖z₀‖ ^ 2 + μ ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hμ))).ne'
  field_simp

private lemma hyperboloid_lower_bound_of_infDist_le {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [SeminormedAddCommGroup H₂]
    {g : H₁ → H₂} {C : Set H₂} {p xStar : H₁} {κ r ε δ δ' M μ : ℝ}
    (hp : p ∈ g ⁻¹' C) (hκ : 0 < κ) (hε : 0 < ε) (hδ : 0 < δ) (hδ_r : δ < r)
    (hδ3 : 3 * δ ≤ δ') (hM : M = κ * (‖xStar‖ + ε))
    (hsub : ∀ x ∈ Metric.ball p r, Metric.infDist x (g ⁻¹' C) ≤ κ * Metric.infDist (g x) C)
    (hfr : ∀ x ∈ g ⁻¹' C, ‖x - p‖ < δ' → ⟪xStar, x - p⟫_ℝ ≤ ε * ‖x - p‖)
    {x : H₁} (hx : x ∈ Metric.closedBall p δ) {y : H₂} (hy : y ∈ C) :
    ε * ‖x - p‖ ≤
      -⟪xStar, x - p⟫_ℝ + M * Real.sqrt (‖g x - y‖ ^ 2 + μ ^ 2) + 2 * ε * ‖x - p‖ := by
  have hx_ball : x ∈ Metric.ball p r := Metric.closedBall_subset_ball hδ_r hx
  have hx_norm : ‖x - p‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hinf_le_d : Metric.infDist x (g ⁻¹' C) ≤ δ := by
    have h1 : Metric.infDist x (g ⁻¹' C) ≤ dist x p := Metric.infDist_le_dist_of_mem hp
    rw [dist_eq_norm] at h1
    exact h1.trans hx_norm
  have hbound : ∀ η ∈ Set.Ioo (0 : ℝ) δ,
      -(M * ‖g x - y‖ + (‖xStar‖ + ε) * η) - ε * ‖x - p‖ ≤ -⟪xStar, x - p⟫_ℝ :=
    fun η ⟨hη0, hηδ⟩ ↦ by
      obtain ⟨xBar, hxBar_mem, hxBar_dist⟩ :=
        (Metric.infDist_lt_iff ⟨p, hp⟩).mp (lt_add_of_pos_right _ hη0)
      have hxBar_p : ‖xBar - p‖ < δ' := by
        calc ‖xBar - p‖ ≤ ‖xBar - x‖ + ‖x - p‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (xBar - x) (x - p)
          _ = dist x xBar + ‖x - p‖ := by rw [dist_eq_norm, norm_sub_rev]
          _ < (Metric.infDist x (g ⁻¹' C) + η) + δ := add_lt_add_of_lt_of_le hxBar_dist hx_norm
          _ < (δ + δ) + δ := by linarith
          _ = 3 * δ := by ring
          _ ≤ δ' := hδ3
      have hfr_xBar : ⟪xStar, xBar - p⟫_ℝ ≤ ε * ‖xBar - p‖ := hfr xBar hxBar_mem hxBar_p
      have hcs : ⟪xStar, x - xBar⟫_ℝ ≤ ‖xStar‖ * ‖x - xBar‖ := real_inner_le_norm _ _
      have hxBar_tri : ‖xBar - p‖ ≤ ‖x - xBar‖ + ‖x - p‖ := by
        rw [norm_sub_rev x xBar]
        simpa [sub_add_sub_cancel] using norm_add_le (xBar - x) (x - p)
      have hsplit : ⟪xStar, x - p⟫_ℝ = ⟪xStar, xBar - p⟫_ℝ + ⟪xStar, x - xBar⟫_ℝ := by
        rw [← inner_add_right]; congr 1; abel
      have h1 : ⟪xStar, x - p⟫_ℝ ≤ (‖xStar‖ + ε) * ‖x - xBar‖ + ε * ‖x - p‖ := by
        have hmul := mul_le_mul_of_nonneg_left hxBar_tri hε.le
        linarith
      have h2 : ‖x - xBar‖ < κ * ‖g x - y‖ + η := by
        have hsub_x := hsub x hx_ball
        have hy_dist : Metric.infDist (g x) C ≤ ‖g x - y‖ := by
          simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := g x) hy
        have hκ_mul : κ * Metric.infDist (g x) C ≤ κ * ‖g x - y‖ :=
          mul_le_mul_of_nonneg_left hy_dist hκ.le
        rw [← dist_eq_norm]
        linarith
      have h3 : (‖xStar‖ + ε) * ‖x - xBar‖ ≤ M * ‖g x - y‖ + (‖xStar‖ + ε) * η := by
        have hnn : 0 ≤ ‖xStar‖ + ε := by positivity
        calc (‖xStar‖ + ε) * ‖x - xBar‖
            ≤ (‖xStar‖ + ε) * (κ * ‖g x - y‖ + η) := mul_le_mul_of_nonneg_left h2.le hnn
          _ = M * ‖g x - y‖ + (‖xStar‖ + ε) * η := by rw [hM]; ring
      linarith
  have hneg : -(M * ‖g x - y‖) - ε * ‖x - p‖ ≤ -⟪xStar, x - p⟫_ℝ := by
    refine le_of_forall_pos_le_add fun τ hτ ↦ ?_
    let η : ℝ := min (δ / 2) (τ / (2 * (‖xStar‖ + ε)))
    have hη_mem : η ∈ Set.Ioo (0 : ℝ) δ :=
      ⟨lt_min (half_pos hδ) (div_pos hτ (by positivity)),
        (min_le_left _ _).trans_lt (half_lt_self hδ)⟩
    have hb := hbound η hη_mem
    have hη_le : (‖xStar‖ + ε) * η ≤ τ / 2 := by
      have h1 : η ≤ τ / (2 * (‖xStar‖ + ε)) := min_le_right _ _
      calc (‖xStar‖ + ε) * η ≤ (‖xStar‖ + ε) * (τ / (2 * (‖xStar‖ + ε))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = τ / 2 := by field_simp [(by positivity : ‖xStar‖ + ε ≠ 0)]
    linarith
  have hsqrt_le : ‖g x - y‖ ≤ Real.sqrt (‖g x - y‖ ^ 2 + μ ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg μ])
  have hM_nn : 0 ≤ M := by rw [hM]; positivity
  nlinarith [mul_le_mul_of_nonneg_left hsqrt_le hM_nn]

private lemma norm_sub_adjoint_le_of_isMinOn_hyperboloid {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {g : H₁ → H₂} {C : Set H₂} {p xStar x' : H₁} {y' : H₂} {δ R M μ ε : ℝ}
    (hx'_ball : x' ∈ Metric.ball p δ) (hy'_ball : y' ∈ Metric.ball (g p) R) (hy'_C : y' ∈ C)
    (hM : 0 < M) (hμ : 0 < μ) (hε : 0 ≤ ε) (hg_diff : HasFDerivAt g (fderiv ℝ g x') x')
    (hmin : IsMinOn
      (fun q : H₁ × H₂ ↦ -⟪xStar, q.1 - p⟫_ℝ +
        M * Real.sqrt (‖g q.1 - q.2‖ ^ 2 + μ ^ 2) + 2 * ε * ‖q.1 - p‖)
      (Metric.closedBall p δ ×ˢ (C ∩ Metric.closedBall (g p) R)) (x', y')) :
    let yStar := (M * (Real.sqrt (‖g x' - y'‖ ^ 2 + μ ^ 2))⁻¹) • (g x' - y')
    yStar ∈ innerFrechetNormalCone C y' ∧
      ‖xStar - (fderiv ℝ g x').adjoint yStar‖ ≤ 2 * ε ∧ ‖yStar‖ ≤ M := by
  intro yStar
  let s_den : ℝ := Real.sqrt (‖g x' - y'‖ ^ 2 + μ ^ 2)
  have hs_pos : 0 < s_den :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hμ))
  have hyStar_norm : ‖yStar‖ ≤ M := by
    dsimp [yStar, s_den]
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hM.le (inv_nonneg.mpr hs_pos.le)), mul_assoc]
    have hle1 : s_den⁻¹ * ‖g x' - y'‖ ≤ 1 := by
      rw [inv_mul_le_iff₀ hs_pos, mul_one]
      exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg μ])
    exact (mul_le_mul_of_nonneg_left hle1 hM.le).trans_eq (mul_one M)
  have hyStar_fr : yStar ∈ innerFrechetNormalCone C y' := by
    let φ : H₂ → ℝ := fun y ↦ -⟪xStar, x' - p⟫_ℝ +
      M * Real.sqrt (‖g x' - y‖ ^ 2 + μ ^ 2) + 2 * ε * ‖x' - p‖
    have hloc_y : IsLocalMinOn φ C y' := by
      refine Filter.mem_of_superset
        (inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hy'_ball)))
        fun y ⟨hyC, hyB⟩ ↦ ?_
      have hq : (x', y) ∈ Metric.closedBall p δ ×ˢ (C ∩ Metric.closedBall (g p) R) :=
        ⟨Metric.ball_subset_closedBall hx'_ball, hyC, Metric.ball_subset_closedBall hyB⟩
      exact hmin hq
    have hfd_sub : HasFDerivAt (fun y : H₂ ↦ g x' - y) (-ContinuousLinearMap.id ℝ H₂) y' :=
      (hasFDerivAt_id y').const_sub (g x')
    have hfd_sqrt := (hasFDerivAt_sqrt_norm_sq_add_sq (g x' - y') hμ).comp y' hfd_sub
    have hfd_φ : HasFDerivAt φ (innerSL ℝ (-yStar)) y' := by
      have h1 : HasFDerivAt (fun _ : H₂ ↦ -⟪xStar, x' - p⟫_ℝ) (0 : H₂ →L[ℝ] ℝ) y' :=
        hasFDerivAt_const _ y'
      have h3 : HasFDerivAt (fun _ : H₂ ↦ 2 * ε * ‖x' - p‖) (0 : H₂ →L[ℝ] ℝ) y' :=
        hasFDerivAt_const _ y'
      refine ((h1.add (hfd_sqrt.const_smul M)).add h3).congr_fderiv ?_
      ext v
      simp only [zero_add, add_zero, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        neg_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply, inner_neg_left,
        inner_neg_right, real_inner_smul_left]
      dsimp [yStar, s_den]
      rw [real_inner_smul_left]; ring
    have hfr := neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt hy'_C hloc_y hfd_φ
    simpa [mem_innerFrechetNormalCone_iff] using hfr
  have hx_bound : ‖xStar - (fderiv ℝ g x').adjoint yStar‖ ≤ 2 * ε := by
    let ψ : H₁ → ℝ := fun x ↦ M * Real.sqrt (‖g x - y'‖ ^ 2 + μ ^ 2)
    have hfd_g_sub : HasFDerivAt (fun x : H₁ ↦ g x - y') (fderiv ℝ g x') x' :=
      hg_diff.sub_const y'
    have hfd_ψ : HasFDerivAt ψ (innerSL ℝ ((fderiv ℝ g x').adjoint yStar)) x' := by
      refine (((hasFDerivAt_sqrt_norm_sq_add_sq (g x' - y') hμ).comp x'
        hfd_g_sub).const_smul M).congr_fderiv ?_
      ext v
      simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      rw [ContinuousLinearMap.adjoint_inner_left]
      dsimp [yStar, s_den]
      rw [real_inner_smul_left, real_inner_smul_left]; ring
    have hv_le : ∀ v : H₁, ⟪xStar - (fderiv ℝ g x').adjoint yStar, v⟫_ℝ ≤ 2 * ε * ‖v‖ := fun v ↦ by
      by_cases hv0 : v = 0
      · simp [hv0]
      · refine le_of_forall_pos_le_add fun τ hτ ↦ ?_
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        have hopen : Metric.ball p δ ∈ 𝓝 x' := Metric.isOpen_ball.mem_nhds hx'_ball
        have hcurve : Tendsto (fun t : ℝ ↦ x' + t • v) (𝓝[>] (0 : ℝ)) (𝓝 x') := by
          have hid0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
            continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          simpa using tendsto_const_nhds.add (hid0.smul_const v)
        have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), x' + t • v ∈ Metric.ball p δ := hcurve.eventually hopen
        have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
            ‖ψ (x' + t • v) - ψ x' - ⟪(fderiv ℝ g x').adjoint yStar, t • v⟫_ℝ‖ ≤
              (τ / ‖v‖) * ‖t • v‖ := by
          refine (hcurve.eventually (hfd_ψ.isLittleO.bound (div_pos hτ hv_pos))).mono fun t ht ↦ ?_
          simpa only [add_sub_cancel_left, innerSL_apply_apply] using ht
        obtain ⟨t, ht_pos, ht_ball, ht_err⟩ :=
          ((eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ h ↦ h)).and
            (h1.and h2)).exists
        have ht0 : 0 < t := ht_pos
        have hq : (x' + t • v, y') ∈ Metric.closedBall p δ ×ˢ (C ∩ Metric.closedBall (g p) R) :=
          ⟨Metric.ball_subset_closedBall ht_ball, hy'_C, Metric.ball_subset_closedBall hy'_ball⟩
        have hmin_t := hmin hq
        have htri : ‖x' + t • v - p‖ - ‖x' - p‖ ≤ t * ‖v‖ := by
          have h1' : ‖x' + t • v - p‖ ≤ ‖x' - p‖ + ‖t • v‖ := by
            simpa [add_sub_right_comm] using norm_add_le (x' - p) (t • v)
          rw [norm_smul, Real.norm_of_nonneg ht0.le] at h1'
          linarith
        have herr_hi : ψ (x' + t • v) - ψ x' ≤
            ⟪(fderiv ℝ g x').adjoint yStar, t • v⟫_ℝ + (τ / ‖v‖) * ‖t • v‖ := by
          linarith [(abs_le.mp ((Real.norm_eq_abs _).symm ▸ ht_err)).2]
        have hnorm_tv : ‖t • v‖ = t * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]
        rw [hnorm_tv, real_inner_smul_right] at herr_hi
        have hdiv : (τ / ‖v‖) * (t * ‖v‖) = t * τ := by field_simp [hv_pos.ne']
        have hinner_diff : -⟪xStar, (x' + t • v) - p⟫_ℝ - (-⟪xStar, x' - p⟫_ℝ) =
            -(t * ⟪xStar, v⟫_ℝ) := by
          rw [add_sub_right_comm, inner_add_right, real_inner_smul_right]; ring
        have hmin_diff : -⟪xStar, (x' + t • v) - p⟫_ℝ - (-⟪xStar, x' - p⟫_ℝ) +
            (ψ (x' + t • v) - ψ x') + 2 * ε * (‖x' + t • v - p‖ - ‖x' - p‖) ≥ 0 := by
          dsimp [ψ] at hmin_t ⊢; linarith
        have hmul : t * ⟪xStar - (fderiv ℝ g x').adjoint yStar, v⟫_ℝ ≤ t * (2 * ε * ‖v‖ + τ) := by
          rw [inner_sub_left, mul_sub]
          have h2e : 2 * ε * (‖x' + t • v - p‖ - ‖x' - p‖) ≤ t * (2 * ε * ‖v‖) := by
            have := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ 2 * ε)
            linarith
          rw [hdiv] at herr_hi
          linarith [hinner_diff, herr_hi, hmin_diff, mul_add t (2 * ε * ‖v‖) τ]
        exact (mul_le_mul_iff_right₀ ht0).mp hmul
    by_cases hdiff0 : xStar - (fderiv ℝ g x').adjoint yStar = 0
    · rw [hdiff0, norm_zero]; positivity
    · have hself := hv_le (xStar - (fderiv ℝ g x').adjoint yStar)
      rw [real_inner_self_eq_norm_sq] at hself
      nlinarith [sq_nonneg ‖xStar - (fderiv ℝ g x').adjoint yStar‖, norm_pos_iff.mpr hdiff0]
  exact ⟨hyStar_fr, hx_bound, hyStar_norm⟩

private lemma exists_hyperboloid_min_of_infDist_le {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {g : H₁ → H₂} {C : Set H₂} (hC : IsClosed C) {p xStar : H₁}
    (hp : p ∈ g ⁻¹' C) {κ r r₀ ε δ δ' M μ L_g R : ℝ}
    (hκ : 0 < κ) (hε : 0 < ε) (hδ : 0 < δ) (hδ_r : δ < r) (hδ_r₀ : δ ≤ r₀) (hδ3 : 3 * δ ≤ δ')
    (hM : M = κ * (‖xStar‖ + ε)) (hμ : 0 < μ) (hMμ : M * μ < (1 / 2 : ℝ) * ε * δ)
    (hL : 0 ≤ L_g) (hR : R = μ + (1 / κ + L_g) * δ + 1)
    (hc1 : ∀ x ∈ Metric.closedBall p δ, ContDiffAt ℝ 1 g x)
    (hlip : ∀ x ∈ Metric.closedBall p r₀, ‖g x - g p‖ ≤ L_g * ‖x - p‖)
    (hsub : ∀ x ∈ Metric.ball p r, Metric.infDist x (g ⁻¹' C) ≤ κ * Metric.infDist (g x) C)
    (hfr : ∀ x ∈ g ⁻¹' C, ‖x - p‖ < δ' → ⟪xStar, x - p⟫_ℝ ≤ ε * ‖x - p‖) :
    ∃ (x' : H₁) (y' : H₂), x' ∈ Metric.ball p δ ∧ y' ∈ C ∧
      ‖y' - g p‖ ≤ μ + (1 / κ + L_g) * δ ∧
      IsMinOn (fun q : H₁ × H₂ ↦ -⟪xStar, q.1 - p⟫_ℝ +
          M * Real.sqrt (‖g q.1 - q.2‖ ^ 2 + μ ^ 2) + 2 * ε * ‖q.1 - p‖)
        (Metric.closedBall p δ ×ˢ (C ∩ Metric.closedBall (g p) R)) (x', y') := by
  let F : H₁ × H₂ → ℝ := fun q ↦
    -⟪xStar, q.1 - p⟫_ℝ + M * Real.sqrt (‖g q.1 - q.2‖ ^ 2 + μ ^ 2) + 2 * ε * ‖q.1 - p‖
  let K : Set (H₁ × H₂) := Metric.closedBall p δ ×ˢ (C ∩ Metric.closedBall (g p) R)
  have hM_pos : 0 < M := by rw [hM]; positivity
  have hR_nn : 0 ≤ R := by rw [hR]; positivity
  have hK_cpct : IsCompact K :=
    (isCompact_closedBall p δ).prod ((isCompact_closedBall (g p) R).inter_left hC)
  have hK_ne : K.Nonempty := ⟨(p, g p), Metric.mem_closedBall_self hδ.le, hp,
    Metric.mem_closedBall_self hR_nn⟩
  have hg_cont : ContinuousOn g (Metric.closedBall p δ) := fun x hx ↦
    (hc1 x hx).continuousAt.continuousWithinAt
  have hF_cont : ContinuousOn F K := by
    have h1 : ContinuousOn (fun q : H₁ × H₂ ↦ -⟪xStar, q.1 - p⟫_ℝ) K :=
      (continuous_const.inner (continuous_fst.sub continuous_const)).neg.continuousOn
    have h2 : ContinuousOn
        (fun q : H₁ × H₂ ↦ M * Real.sqrt (‖g q.1 - q.2‖ ^ 2 + μ ^ 2)) K := by
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.sqrt ?_)
      have hsub_cont : ContinuousOn (fun q : H₁ × H₂ ↦ g q.1 - q.2) K :=
        (hg_cont.comp continuous_fst.continuousOn (fun q (hq : q ∈ K) ↦ hq.1)).sub
          continuous_snd.continuousOn
      exact (hsub_cont.norm.pow 2).add continuousOn_const
    have h3 : ContinuousOn (fun q : H₁ × H₂ ↦ 2 * ε * ‖q.1 - p‖) K :=
      (continuous_const.mul (continuous_fst.sub continuous_const).norm).continuousOn
    exact (h1.add h2).add h3
  obtain ⟨⟨x', y'⟩, hmem, hmin⟩ := hK_cpct.exists_isMinOn hK_ne hF_cont
  have hF_gp : F (p, g p) = M * μ := by dsimp [F]; simp [Real.sqrt_sq hμ.le]
  have hF_min_le : F (x', y') ≤ M * μ :=
    hF_gp ▸ hmin ⟨Metric.mem_closedBall_self hδ.le, hp, Metric.mem_closedBall_self hR_nn⟩
  have hF_lo := hyperboloid_lower_bound_of_infDist_le (μ := μ) hp hκ hε hδ hδ_r hδ3 hM hsub hfr
    hmem.1 hmem.2.1
  have hx'_ball : x' ∈ Metric.ball p δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hmul_lt : ε * ‖x' - p‖ < ε * (δ / 2) := by linarith
    have hx_half : ‖x' - p‖ < δ / 2 := (mul_lt_mul_iff_right₀ hε).mp hmul_lt
    linarith
  have hy'_dist : ‖y' - g p‖ ≤ μ + (1 / κ + L_g) * δ := by
    have hsq_le : M * ‖g x' - y'‖ ≤ M * μ + ‖xStar‖ * δ := by
      have hcs : -⟪xStar, x' - p⟫_ℝ ≥ -(‖xStar‖ * ‖x' - p‖) := by
        linarith [real_inner_le_norm xStar (x' - p)]
      have hsqrt : ‖g x' - y'‖ ≤ Real.sqrt (‖g x' - y'‖ ^ 2 + μ ^ 2) :=
        Real.le_sqrt_of_sq_le (by linarith [sq_nonneg μ])
      have hM_mul := mul_le_mul_of_nonneg_left hsqrt hM_pos.le
      have hx_le : ‖x' - p‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hmem.1
      have hnn : 0 ≤ 2 * ε * ‖x' - p‖ := by positivity
      have hle_x' : F (x', y') ≤ M * μ := hF_min_le
      dsimp [F] at hle_x'
      have hxStar_bd : ‖xStar‖ * ‖x' - p‖ ≤ ‖xStar‖ * δ :=
        mul_le_mul_of_nonneg_left hx_le (norm_nonneg xStar)
      linarith
    have hgx_y : ‖g x' - y'‖ ≤ μ + (1 / κ) * δ := by
      have h2 : ‖xStar‖ ≤ M * (1 / κ) := by rw [hM]; field_simp [hκ.ne']; linarith
      have h1 : M * ‖g x' - y'‖ ≤ M * (μ + (1 / κ) * δ) := by
        calc M * ‖g x' - y'‖ ≤ M * μ + ‖xStar‖ * δ := hsq_le
          _ ≤ M * μ + (M * (1 / κ)) * δ :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right h2 hδ.le)
          _ = M * (μ + (1 / κ) * δ) := by ring
      exact (mul_le_mul_iff_right₀ hM_pos).mp h1
    have hgx_gp : ‖g x' - g p‖ ≤ L_g * δ := by
      have hx'_r₀ : x' ∈ Metric.closedBall p r₀ := Metric.closedBall_subset_closedBall hδ_r₀ hmem.1
      have hx_le : ‖x' - p‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hmem.1
      exact (hlip x' hx'_r₀).trans (mul_le_mul_of_nonneg_left hx_le hL)
    calc ‖y' - g p‖ ≤ ‖y' - g x'‖ + ‖g x' - g p‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (y' - g x') (g x' - g p)
      _ = ‖g x' - y'‖ + ‖g x' - g p‖ := by rw [norm_sub_rev y']
      _ ≤ (μ + (1 / κ) * δ) + L_g * δ := add_le_add hgx_y hgx_gp
      _ = μ + (1 / κ + L_g) * δ := by ring
  exact ⟨x', y', hx'_ball, hmem.2.1, hy'_dist, hmin⟩

/-- Hyperboloid-smoothing multiplier bound (under standard Lean axioms):
in finite dimension, if `C` is closed, `p ∈ g ⁻¹' C`, `g` is `C¹` at `p`, `g` satisfies local
metric subregularity around `p` with constant `κ > 0`, and
`xStar ∈ innerFrechetNormalCone (g ⁻¹' C) p`, then there exists
`yStar ∈ innerLimitingNormalCone C (g p)` with `(fderiv ℝ g p).adjoint yStar = xStar` and
`‖yStar‖ ≤ κ * ‖xStar‖`. -/
theorem exists_mem_limitingNormalCone_of_infDist_preimage_le_of_mem_frechetNormalCone
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {g : H₁ → H₂} {C : Set H₂} (hC : IsClosed C) {p xStar : H₁}
    (hp : p ∈ g ⁻¹' C) (hg : ContDiffAt ℝ 1 g p) {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r)
    (hsub : ∀ x ∈ Metric.ball p r, Metric.infDist x (g ⁻¹' C) ≤ κ * Metric.infDist (g x) C)
    (hxStar : xStar ∈ innerFrechetNormalCone (g ⁻¹' C) p) :
    ∃ yStar ∈ innerLimitingNormalCone C (g p),
      (fderiv ℝ g p).adjoint yStar = xStar ∧ ‖yStar‖ ≤ κ * ‖xStar‖ := by
  by_cases hx0 : xStar = 0
  · refine ⟨0, innerFrechetNormalCone_subset_innerLimitingNormalCone C (g p)
      (zero_mem_innerFrechetNormalCone_iff.mpr hp), ?_, ?_⟩
    · simp [hx0]
    · simp [hx0]
  have hx_pos : 0 < ‖xStar‖ := norm_pos_iff.mpr hx0
  let L_g : ℝ := ‖fderiv ℝ g p‖ + 1
  have hL_pos : 0 < L_g := by positivity
  have hev_c1 : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 1 g x := hg.eventually (by decide)
  have hev_op : ∀ᶠ x in 𝓝 p, ‖fderiv ℝ g x‖ ≤ L_g := by
    refine ((hg.continuousAt_fderiv one_ne_zero).tendsto.eventually
      (Metric.closedBall_mem_nhds _ zero_lt_one)).mono fun x hx ↦ ?_
    have h1 : ‖fderiv ℝ g x - fderiv ℝ g p‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have htri := norm_add_le (fderiv ℝ g x - fderiv ℝ g p) (fderiv ℝ g p)
    rw [sub_add_cancel] at htri
    linarith
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp (hev_c1.and hev_op)
  let r₀ : ℝ := min (r / 2) (r₁ / 2)
  have hr₀ : 0 < r₀ := lt_min (half_pos hr) (half_pos hr₁)
  have hr₀_r : r₀ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hr₀_r₁ : r₀ < r₁ := (min_le_right _ _).trans_lt (half_lt_self hr₁)
  have hlip_p : ∀ x ∈ Metric.closedBall p r₀, ‖g x - g p‖ ≤ L_g * ‖x - p‖ := fun x hx ↦ by
    refine (convex_closedBall p r₀).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f' := fderiv ℝ g) (fun y hy ↦ ?_) (fun y hy ↦ ?_) (Metric.mem_closedBall_self hr₀.le) hx
    · exact ((hr₁_sub (Metric.closedBall_subset_ball hr₀_r₁ hy)).1.differentiableAt
        one_ne_zero).hasFDerivAt.hasFDerivWithinAt
    · exact (hr₁_sub (Metric.closedBall_subset_ball hr₀_r₁ hy)).2
  let ε : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by dsimp [ε]; positivity
  have hfr_ex : ∀ k : ℕ, ∃ δ' > (0 : ℝ),
      ∀ x ∈ g ⁻¹' C, ‖x - p‖ < δ' → ⟪xStar, x - p⟫_ℝ ≤ ε k * ‖x - p‖ := fun k ↦
    (mem_innerFrechetNormalCone_iff_exists_pos.mp hxStar).2 (ε k) (hε_pos k)
  choose δ' hδ'_pos hfr using hfr_ex
  let δ : ℕ → ℝ := fun k ↦ min r₀ (min (δ' k / 3) (1 / ((k : ℝ) + 1)))
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦
    lt_min hr₀ (lt_min (div_pos (hδ'_pos k) (by norm_num)) (by positivity))
  let M : ℕ → ℝ := fun k ↦ κ * (‖xStar‖ + ε k)
  have hM_pos : ∀ k, 0 < M k := fun k ↦ mul_pos hκ (by positivity)
  let μ : ℕ → ℝ := fun k ↦ (ε k * δ k) / (4 * M k)
  have hμ_pos : ∀ k, 0 < μ k := fun k ↦ by
    dsimp [μ]; exact div_pos (mul_pos (hε_pos k) (hδ_pos k)) (mul_pos (by norm_num) (hM_pos k))
  let R : ℕ → ℝ := fun k ↦ μ k + (1 / κ + L_g) * δ k + 1
  have hstep : ∀ k : ℕ, ∃ (x' : H₁) (y' : H₂),
      x' ∈ Metric.ball p (δ k) ∧ y' ∈ C ∧ ‖y' - g p‖ ≤ μ k + (1 / κ + L_g) * δ k ∧
      IsMinOn (fun q : H₁ × H₂ ↦ -⟪xStar, q.1 - p⟫_ℝ +
          M k * Real.sqrt (‖g q.1 - q.2‖ ^ 2 + μ k ^ 2) + 2 * ε k * ‖q.1 - p‖)
        (Metric.closedBall p (δ k) ×ˢ (C ∩ Metric.closedBall (g p) (R k))) (x', y') := fun k ↦ by
    have hMμ_lt : M k * μ k < (1 / 2 : ℝ) * ε k * δ k := by
      dsimp [μ]
      have hne : M k ≠ 0 := (hM_pos k).ne'
      calc M k * (ε k * δ k / (4 * M k)) = (1 / 4 : ℝ) * ε k * δ k := by field_simp [hne]
        _ < (1 / 2 : ℝ) * ε k * δ k := by nlinarith [mul_pos (hε_pos k) (hδ_pos k)]
    refine exists_hyperboloid_min_of_infDist_le hC hp hκ (hε_pos k) (hδ_pos k)
      ((min_le_left _ _).trans_lt hr₀_r) (min_le_left _ _) (by
        have h1 := (min_le_right r₀ _).trans (min_le_left (δ' k / 3) (1 / ((k : ℝ) + 1)))
        dsimp [δ]; linarith) rfl (hμ_pos k) hMμ_lt hL_pos.le rfl (fun x hx ↦
        (hr₁_sub (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt hr₀_r₁) hx)).1)
      hlip_p hsub (hfr k)
  choose x' y' hx'_ball hy'_C hy'_dist hmin using hstep
  let yStarSeq : ℕ → H₂ := fun k ↦
    (M k * (Real.sqrt (‖g (x' k) - y' k‖ ^ 2 + μ k ^ 2))⁻¹) • (g (x' k) - y' k)
  have hspec : ∀ k, yStarSeq k ∈ innerFrechetNormalCone C (y' k) ∧
      ‖xStar - (fderiv ℝ g (x' k)).adjoint (yStarSeq k)‖ ≤ 2 * ε k ∧ ‖yStarSeq k‖ ≤ M k :=
    fun k ↦ by
      have hy'_ball : y' k ∈ Metric.ball (g p) (R k) := by
        rw [Metric.mem_ball, dist_eq_norm]
        exact (hy'_dist k).trans_lt (by dsimp [R]; linarith)
      exact norm_sub_adjoint_le_of_isMinOn_hyperboloid (hx'_ball k) hy'_ball (hy'_C k)
        (hM_pos k) (hμ_pos k) (hε_pos k).le
        ((hr₁_sub (Metric.ball_subset_ball ((min_le_left _ _).trans hr₀_r₁.le)
          (hx'_ball k))).1.differentiableAt one_ne_zero).hasFDerivAt (hmin k)
  have hyStar_bd : ∀ k, yStarSeq k ∈ Metric.closedBall (0 : H₂) (κ * (‖xStar‖ + 1)) := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hε1 : ε k ≤ 1 := by dsimp [ε]; exact (div_le_one (by positivity)).mpr (by linarith)
    exact (hspec k).2.2.trans (mul_le_mul_of_nonneg_left (by linarith) hκ.le)
  obtain ⟨yStar, _, φ, hφ_mono, hyStar_lim⟩ :=
    (isCompact_closedBall (0 : H₂) (κ * (‖xStar‖ + 1))).tendsto_subseq hyStar_bd
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ (hδ_pos k).le) (fun k ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hx'_lim : Tendsto x' atTop (𝓝 p) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hδ_lim
    simpa [Metric.mem_ball, dist_eq_norm] using (Metric.mem_ball.mp (hx'_ball k)).le
  have hμ_lim : Tendsto μ atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ (hμ_pos k).le) (fun k ↦ ?_)
      (by simpa using hδ_lim.const_mul (1 / (4 * κ * ‖xStar‖)))
    dsimp [μ, M]
    have h1 : ε k ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have h2 : κ * ‖xStar‖ ≤ κ * (‖xStar‖ + ε k) := by linarith [mul_pos hκ (hε_pos k)]
    have hdiv : ε k * δ k / (4 * (κ * (‖xStar‖ + ε k))) ≤ 1 * δ k / (4 * (κ * ‖xStar‖)) := by
      have hpos : 0 < 4 * (κ * ‖xStar‖) := by positivity
      have hδ0 : 0 ≤ δ k := (hδ_pos k).le
      gcongr
    exact hdiv.trans_eq (by ring)
  have hy'_lim : Tendsto y' atTop (𝓝 (g p)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ hy'_dist k)
      (by simpa using hμ_lim.add (hδ_lim.const_mul (1 / κ + L_g)))
  have hyStar_lim_in : yStar ∈ innerLimitingNormalCone C (g p) :=
    mem_innerLimitingNormalCone_iff_exists_seq.mpr
      ⟨fun k ↦ y' (φ k), fun k ↦ yStarSeq (φ k), fun k ↦ hy'_C (φ k),
        hy'_lim.comp hφ_mono.tendsto_atTop, hyStar_lim, fun k ↦ (hspec (φ k)).1⟩
  have hadj_eq : (fderiv ℝ g p).adjoint yStar = xStar := by
    have hadj_cont : ContinuousAt (fun x ↦ (fderiv ℝ g x).adjoint) p :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := H₁) (F := H₂)).continuous.continuousAt.comp
        (hg.continuousAt_fderiv one_ne_zero)
    have hlim1 : Tendsto (fun k ↦ (fderiv ℝ g (x' (φ k))).adjoint (yStarSeq (φ k)))
        atTop (𝓝 ((fderiv ℝ g p).adjoint yStar)) :=
      (isBoundedBilinearMap_apply.continuous.tendsto _).comp
        (((hadj_cont.tendsto.comp hx'_lim).comp hφ_mono.tendsto_atTop).prodMk_nhds hyStar_lim)
    have hlim2 : Tendsto (fun k ↦ xStar - (fderiv ℝ g (x' (φ k))).adjoint (yStarSeq (φ k)))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hspec (φ k)).2.1) ?_
      have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2).comp
        hφ_mono.tendsto_atTop
      simpa [ε, one_div, Function.comp_def] using h
    have hsub_lim : Tendsto (fun k ↦ (fderiv ℝ g (x' (φ k))).adjoint (yStarSeq (φ k)))
        atTop (𝓝 xStar) := by
      have h := tendsto_const_nhds (x := xStar) |>.sub hlim2
      simpa using h
    exact tendsto_nhds_unique hlim1 hsub_lim
  have hnorm_le : ‖yStar‖ ≤ κ * ‖xStar‖ := by
    have hlim_norm : Tendsto (fun k ↦ ‖yStarSeq (φ k)‖) atTop (𝓝 ‖yStar‖) := hyStar_lim.norm
    have hlim_M : Tendsto (fun k ↦ M (φ k)) atTop (𝓝 (κ * ‖xStar‖)) := by
      have h := ((tendsto_const_nhds (x := ‖xStar‖)).add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          hφ_mono.tendsto_atTop)).const_mul κ
      simpa [M, ε, one_div] using h
    exact le_of_tendsto_of_tendsto hlim_norm hlim_M (Eventually.of_forall fun k ↦ (hspec (φ k)).2.2)
  exact ⟨yStar, hyStar_lim_in, hadj_eq, hnorm_le⟩

/-- **Affine specialization of the hyperboloid-smoothing multiplier bound**: for `q ↦ A q + b`,
if `A p + b ∈ C`, `C` is closed,
`Metric.infDist q {q' | A q' + b ∈ C} ≤ κ * Metric.infDist (A q + b) C` on `Metric.ball p r`,
and `xStar ∈ innerFrechetNormalCone {q' | A q' + b ∈ C} p`, then there exists
`yStar ∈ innerLimitingNormalCone C (A p + b)` with `A.adjoint yStar = xStar` and
`‖yStar‖ ≤ κ * ‖xStar‖`. -/
theorem exists_mem_limitingNormalCone_of_infDist_affine_preimage_le
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    (A : H₁ →L[ℝ] H₂) (b : H₂) {C : Set H₂} (hC : IsClosed C) {p xStar : H₁}
    (hp : A p + b ∈ C) {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r)
    (hsub : ∀ q ∈ Metric.ball p r,
      Metric.infDist q {q' | A q' + b ∈ C} ≤ κ * Metric.infDist (A q + b) C)
    (hxStar : xStar ∈ innerFrechetNormalCone {q' | A q' + b ∈ C} p) :
    ∃ yStar ∈ innerLimitingNormalCone C (A p + b),
      A.adjoint yStar = xStar ∧ ‖yStar‖ ≤ κ * ‖xStar‖ := by
  let g : H₁ → H₂ := fun q ↦ A q + b
  have hg_cd : ContDiffAt ℝ 1 g p := (A.contDiff.add contDiff_const).contDiffAt
  have hfd : HasFDerivAt g A p := (A.hasFDerivAt).add_const b
  obtain ⟨yStar, hyStar_mem, hadj, hnorm⟩ :=
    exists_mem_limitingNormalCone_of_infDist_preimage_le_of_mem_frechetNormalCone hC
      (g := g) hp hg_cd hκ hr hsub hxStar
  rw [hfd.fderiv] at hadj
  exact ⟨yStar, hyStar_mem, hadj, hnorm⟩

end HyperboloidMultiplier

section Witnesses

/-- Positive `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)`: for the linear map
`A x = (x₀, 2 x₁)` into `coordAxesSet` at `p = e₀`, `xStar = e₁` belongs to
`innerFrechetNormalCone {q | A q ∈ coordAxesSet} e₀`, and the hyperboloid-smoothing multiplier
bound yields `yStar ∈ innerLimitingNormalCone coordAxesSet (A e₀)` with `A.adjoint yStar = e₁`
and `‖yStar‖ ≤ 1 * ‖e₁‖`. -/
theorem exists_mem_limitingNormalCone_coordAxesSet_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).smulRight e₀ +
        (2 • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1)).smulRight e₁
    e₁ ∈ innerFrechetNormalCone {q | A q + 0 ∈ coordAxesSet} e₀ ∧
      ∃ yStar ∈ innerLimitingNormalCone coordAxesSet (A e₀ + 0),
        A.adjoint yStar = e₁ ∧ ‖yStar‖ ≤ 1 * ‖e₁‖ := by
  intro e₀ e₁ A
  have hpre : {q : EuclideanSpace ℝ (Fin 2) | A q + 0 ∈ coordAxesSet} = coordAxesSet := by
    ext q
    simp only [Set.mem_ofPred_eq, add_zero, mem_coordAxesSet_iff]
    have h0 : (A q) 0 = q 0 := by simp [A, e₀, e₁]
    have h1 : (A q) 1 = 2 * q 1 := by simp [A, e₀, e₁]
    rw [h0, h1]
    constructor <;> rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linarith)
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have he₀_mem : A e₀ + 0 ∈ coordAxesSet := by
    rw [← Set.mem_ofPred_eq (p := fun q ↦ A q + 0 ∈ coordAxesSet), hpre, mem_coordAxesSet_iff]
    right; simp [e₀]
  have he₁_fr : e₁ ∈ innerFrechetNormalCone {q | A q + 0 ∈ coordAxesSet} e₀ := by
    rw [hpre, mem_innerFrechetNormalCone_iff_exists_pos]
    refine ⟨Or.inr (by simp [e₀]), fun ε hε ↦ ⟨1 / 2, by norm_num, fun y hy hyn ↦ ?_⟩⟩
    have hy0_ne : y 0 ≠ 0 := by
      have hsub' : y 0 - 1 = (y - e₀) 0 := by simp [e₀]
      have hcoord : |y 0 - 1| ≤ ‖y - e₀‖ := by
        rw [hsub', ← Real.norm_eq_abs]; exact PiLp.norm_apply_le (p := 2) (y - e₀) 0
      intro hy0; rw [hy0] at hcoord; norm_num at hcoord; linarith
    have hy1 : y 1 = 0 := (mem_coordAxesSet_iff.mp hy).resolve_left hy0_ne
    have hinner : ⟪e₁, y - e₀⟫_ℝ = 0 := by
      simp [e₁, e₀, EuclideanSpace.inner_single_left, hy1]
    rw [hinner]
    exact mul_nonneg hε.le (norm_nonneg _)
  have hsub : ∀ q ∈ Metric.ball e₀ (1 / 4 : ℝ),
      Metric.infDist q {q' | A q' + 0 ∈ coordAxesSet} ≤
        1 * Metric.infDist (A q + 0) coordAxesSet := by
    intro q hq
    rw [one_mul, hpre]
    have hq0_ge : (3 / 4 : ℝ) < q 0 := by
      have hsub' : q 0 - 1 = (q - e₀) 0 := by simp [e₀]
      have hcoord : |q 0 - 1| ≤ ‖q - e₀‖ := by
        rw [hsub', ← Real.norm_eq_abs]; exact PiLp.norm_apply_le (p := 2) (q - e₀) 0
      have hq' : ‖q - e₀‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hq
      linarith [(abs_lt.mp (hcoord.trans_lt hq')).1]
    let p_q : EuclideanSpace ℝ (Fin 2) := q 0 • e₀
    have hp_mem : p_q ∈ coordAxesSet := Or.inr (by simp [p_q, e₀])
    have hinf_lhs : Metric.infDist q coordAxesSet ≤ |q 1| := by
      have hle := Metric.infDist_le_dist_of_mem (x := q) hp_mem
      have hdist : dist q p_q = |q 1| := by
        rw [dist_eq_norm]
        have heq : q - p_q = q 1 • e₁ := by
          ext i; fin_cases i <;> simp [p_q, e₀, e₁]
        rw [heq, norm_smul, Real.norm_eq_abs, show ‖e₁‖ = 1 by simp [e₁], mul_one]
      exact hdist ▸ hle
    have hinf_rhs : |q 1| ≤ Metric.infDist (A q + 0) coordAxesSet := by
      refine (Metric.le_infDist ⟨0, zero_mem_coordAxesSet⟩).mpr fun y hy ↦ ?_
      have hA0 : (A q + 0) 0 = q 0 := by simp [A, e₀, e₁]
      have hA1 : (A q + 0) 1 = 2 * q 1 := by simp [A, e₀, e₁]
      rcases mem_coordAxesSet_iff.mp hy with hy0 | hy1
      · have h0 : |q 0| ≤ dist (A q + 0) y := by
          have hsub' : (A q + 0) 0 - y 0 = (A q + 0 - y) 0 := rfl
          have hc : |(A q + 0) 0 - y 0| ≤ ‖A q + 0 - y‖ := by
            rw [hsub', ← Real.norm_eq_abs]; exact PiLp.norm_apply_le (p := 2) (A q + 0 - y) 0
          rw [hy0, sub_zero, hA0] at hc
          rwa [dist_eq_norm]
        have hq1_le : |q 1| < 1 / 4 := by
          have hsub' : q 1 = (q - e₀) 1 := by simp [e₀]
          have hc : |q 1| ≤ ‖q - e₀‖ := by
            rw [hsub', ← Real.norm_eq_abs]; exact PiLp.norm_apply_le (p := 2) (q - e₀) 1
          have hq' : ‖q - e₀‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hq
          exact hc.trans_lt hq'
        linarith [abs_of_pos (by linarith : 0 < q 0)]
      · have h1 : |2 * q 1| ≤ dist (A q + 0) y := by
          have hsub' : (A q + 0) 1 - y 1 = (A q + 0 - y) 1 := rfl
          have hc : |(A q + 0) 1 - y 1| ≤ ‖A q + 0 - y‖ := by
            rw [hsub', ← Real.norm_eq_abs]; exact PiLp.norm_apply_le (p := 2) (A q + 0 - y) 1
          rw [hy1, sub_zero, hA1] at hc
          rwa [dist_eq_norm]
        have h2q : |2 * q 1| = 2 * |q 1| := by rw [abs_mul, abs_of_pos zero_lt_two]
        linarith [abs_nonneg (q 1)]
    exact hinf_lhs.trans hinf_rhs
  exact ⟨he₁_fr, exists_mem_limitingNormalCone_of_infDist_affine_preimage_le A 0
    isClosed_coordAxesSet he₀_mem zero_lt_one (by norm_num) hsub he₁_fr⟩

/-- Negative `[Nontrivial]` witness on `ℝ`: without local metric subregularity, `x ↦ x ^ 2` into
`Set.Iic 0` at `p = 0` has `xStar = 1 ∈ innerFrechetNormalCone ((fun x ↦ x ^ 2) ⁻¹' Set.Iic 0) 0`,
yet `(fderiv ℝ (fun x : ℝ ↦ x ^ 2) 0).adjoint yStar = 0 ≠ 1` for every `yStar`. -/
theorem not_exists_mem_limitingNormalCone_sq_zero_witness :
    (1 : ℝ) ∈ innerFrechetNormalCone ((fun x : ℝ ↦ x ^ 2) ⁻¹' Set.Iic 0) 0 ∧
      ¬ ∃ yStar ∈ innerLimitingNormalCone (Set.Iic 0) ((0 : ℝ) ^ 2),
        (fderiv ℝ (fun x : ℝ ↦ x ^ 2) 0).adjoint yStar = 1 := by
  have hpre : (fun x : ℝ ↦ x ^ 2) ⁻¹' Set.Iic 0 = {0} := by
    ext x; simp [le_antisymm_iff]
  have hfr : (1 : ℝ) ∈ innerFrechetNormalCone ((fun x : ℝ ↦ x ^ 2) ⁻¹' Set.Iic 0) 0 := by
    rw [hpre, mem_innerFrechetNormalCone_iff_exists_pos]
    exact ⟨rfl, fun ε hε ↦ ⟨1, zero_lt_one, fun y hy _ ↦ by rw [Set.mem_singleton_iff.mp hy]; simp⟩⟩
  have hnot : ¬ ∃ yStar ∈ innerLimitingNormalCone (Set.Iic 0) ((0 : ℝ) ^ 2),
      (fderiv ℝ (fun x : ℝ ↦ x ^ 2) 0).adjoint yStar = 1 := by
    rintro ⟨yStar, _, hadj⟩
    have hfd : HasFDerivAt (fun x : ℝ ↦ x ^ 2) (0 : ℝ →L[ℝ] ℝ) 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).hasFDerivAt
    rw [hfd.fderiv] at hadj
    simp at hadj
  exact ⟨hfr, hnot⟩

end Witnesses

end VariationalAnalysis

