/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.InfinitySubdiff
public import PaperLib.Optimization.VariationalAnalysis.InfinitySubdiffCalculus
public import PaperLib.Optimization.VariationalAnalysis.DistanceSubdiff

import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Directional Lipschitzness and Distance Subdifferentials at Infinity

Finite-dimensional characterizations of directional and global Lipschitz continuity at infinity,
explicit formulas for the directional limiting subdifferential of the Euclidean distance function,
and separating witnesses on real inner product spaces:

1. **Directional and global Lipschitzness characterizations**: equivalence of `IsDirLipschitzAtInf`
   and `IsLipschitzAtInfinity` with triviality (`= {0}`) of the directional and global horizon
   subdifferentials at infinity, together with nonemptiness and compactness of the directional
   limiting subdifferential at infinity.
2. **Directional limiting subdifferential of Euclidean distance at infinity**: exact formulas for
   `Metric.infDist · Ω` in the bounded and unbounded regimes.
3. **Witnesses**: `f(x₀, x₁) = x₀ + Real.exp x₁` on `EuclideanSpace ℝ (Fin 2)` in direction
   `(0, -1)`.

## Main declarations

- `VariationalAnalysis.isDirLipschitzAtInf_iff_innerDirInfHorizonSubdiff_eq_singleton_zero`,
  `VariationalAnalysis.nonempty_innerDirInfLimitingSubdiff_of_isDirLipschitzAtInf`,
  `VariationalAnalysis.isCompact_innerDirInfLimitingSubdiff_of_isDirLipschitzAtInf`,
  `VariationalAnalysis.isLipschitzAtInfinity_iff_horizonSubdiffAtInfinity_eq_singleton_zero`.
- `VariationalAnalysis.innerDirInfLimitingSubdiff_infDist_of_isBounded`,
  `VariationalAnalysis.innerDirInfLimitingSubdiff_infDist_eq`.
- `VariationalAnalysis.exists_nontrivial_isDirLipschitzAtInf`.

## References

* Le Ngoc Kien, Nguyen Van Tuyen, Tran Van Nghi, *Directional Subdifferentials at Infinity and
  Its Applications*, arXiv:2510.09179 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace

namespace VariationalAnalysis

/-! ### Private Helpers -/

private lemma inv_nat_pos (k : ℕ) : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity

private lemma tendsto_inv_nat : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma tendsto_nat_add_one : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
  tendsto_atTop_mono (fun k ↦ by linarith) tendsto_natCast_atTop_atTop

private lemma unit_mem_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (hv : 0 < ‖v‖) :
    ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hv.le),
    inv_mul_cancel₀ hv.ne']

private lemma strictMono_subseq_of_frequently {P : ℕ → Prop} (hP : ∀ N : ℕ, ∃ k ≥ N, P k) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ m, P (ψ m) := by
  choose k_step hk_ge hPk using hP
  let ψ : ℕ → ℕ := Nat.rec (k_step 0) fun _ pm ↦ k_step (pm + 1)
  refine ⟨ψ, strictMono_nat_of_lt_succ fun m ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hk_ge (ψ m + 1)), fun m ↦ ?_⟩
  cases m with
  | zero => exact hPk 0
  | succ m => exact hPk (ψ m + 1)

private lemma inv_subseq_tendsto_zero {a : ℕ → ℝ} {θ : ℕ → ℕ} (hθ : StrictMono θ)
    (ha : ∀ k : ℕ, (k : ℝ) + 1 ≤ a k) :
    Tendsto (fun k ↦ (a (θ k))⁻¹) atTop (𝓝 0) :=
  squeeze_zero
    (fun k : ℕ ↦ inv_nonneg.2 (le_trans (by positivity : (0 : ℝ) ≤ (θ k : ℝ) + 1) (ha (θ k))))
    (fun k : ℕ ↦ inv_le_of_inv_le₀ (by positivity : (0 : ℝ) < ((θ k : ℝ) + 1)⁻¹)
      (by simpa [one_div] using ha (θ k)))
    ((tendsto_inv_nat.congr fun (m : ℕ) ↦ one_div ((m : ℝ) + 1)).comp hθ.tendsto_atTop)

private lemma dirTendstoAtInf_subseq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {x : ℕ → H} {u : H} (hdir : dirTendstoAtInf x u) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    dirTendstoAtInf (fun k ↦ x (φ k)) u :=
  ⟨hdir.1.comp hφ, hdir.2.comp hφ⟩


/-! ### Directional and Global Lipschitzness Characterizations at Infinity -/

section LipschitzCharAtInf

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma isLocallyLipschitzAt_of_innerLimitingSubdiff_norm_le
    {f : H → ℝ} (hf : LowerSemicontinuous (fun z ↦ (f z : EReal)))
    {L : ℝ} (hL : 0 ≤ L) {x : H} {ρ : ℝ} (hρ : 0 < ρ)
    (hlow : ∀ z ∈ Metric.closedBall x ρ, f x - 1 ≤ f z)
    (hbnd : ∀ z ∈ Metric.closedBall x ρ,
      ∀ g ∈ innerLimitingSubdiff (fun w ↦ (f w : EReal)) z, ‖g‖ ≤ L) :
    IsLocallyLipschitzAt f x := by
  have hf_real : LowerSemicontinuous f := lowerSemicontinuous_iff_isClosed_preimage.2 fun α ↦ by
    convert hf.isClosed_preimage (α : EReal) using 1
    ext z; exact EReal.coe_le_coe_iff.symm
  have hmin_eq : ∀ (y : H) (K : ℝ), y ∈ Metric.ball x (ρ / 2) → L < K →
      (∀ z : H, ‖z - x‖ = ρ → f y < f z + K * ‖z - y‖) →
      ∀ z ∈ Metric.closedBall x ρ, f y ≤ f z + K * ‖z - y‖ := fun y K hy hKL hbdry ↦ by
    have hK_pos : 0 < K := lt_of_le_of_lt hL hKL
    have hφ_lsc : LowerSemicontinuous (fun z ↦ f z + K * ‖z - y‖) :=
      hf_real.add (continuous_const.mul (continuous_norm.comp
        (continuous_id.sub continuous_const))).lowerSemicontinuous
    obtain ⟨w, hw_mem, hw_min⟩ := LowerSemicontinuousOn.exists_isMinOn
      (Metric.nonempty_closedBall.2 hρ.le) (isCompact_closedBall x ρ)
      (hφ_lsc.lowerSemicontinuousOn (Metric.closedBall x ρ))
    have hy_mem : y ∈ Metric.closedBall x ρ :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hy)
    have hwy_le : f w + K * ‖w - y‖ ≤ f y := by
      simpa using hw_min hy_mem
    have hw_ball : w ∈ Metric.ball x ρ := by
      rw [Metric.mem_ball, dist_eq_norm]
      refine lt_of_le_of_ne (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw_mem) ?_
      intro heq; linarith [hbdry w heq]
    have hwy_eq : w = y := by
      by_contra hne
      have hdiff_ne : w - y ≠ 0 := sub_ne_zero.2 hne
      let g₀ : H := K • (‖w - y‖⁻¹ • (w - y))
      have hg₀_norm : ‖g₀‖ = K := by
        rw [norm_smul, Real.norm_of_nonneg hK_pos.le, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hdiff_ne), mul_one]
      have hfderiv : HasFDerivAt (fun z ↦ K * ‖z - y‖) (innerSL ℝ g₀) w := by
        have hsq : HasFDerivAt (fun z ↦ ‖z - y‖ ^ 2) ((2 : ℝ) • innerSL ℝ (w - y)) w := by
          simpa [Function.comp_def] using
            ((hasStrictFDerivAt_norm_sq (w - y)).hasFDerivAt.comp w
              ((hasFDerivAt_id w).sub_const y)).congr_fderiv
              (ContinuousLinearMap.ext fun v ↦ by simp)
        have hnorm_fd : HasFDerivAt (fun z ↦ ‖z - y‖) (innerSL ℝ (‖w - y‖⁻¹ • (w - y))) w := by
          have hc := (Real.hasDerivAt_sqrt
            (pow_ne_zero 2 (norm_ne_zero_iff.2 hdiff_ne))).comp_hasFDerivAt w hsq
          simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] at hc
          convert hc using 1
          refine ContinuousLinearMap.ext fun v ↦ ?_
          simp only [_root_.smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left]
          ring
        convert hnorm_fd.const_mul K using 1
        refine ContinuousLinearMap.ext fun v ↦ ?_
        simp only [g₀, _root_.smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left]
      have hfr : -g₀ ∈ innerFrechetSubdiff (fun z ↦ (f z : EReal)) w := by
        rw [mem_innerFrechetSubdiff_iff]
        refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
        have h1 : ∀ᶠ z in 𝓝 w, K * ‖z - y‖ - K * ‖w - y‖ - ⟪g₀, z - w⟫_ℝ ≤ ε * ‖z - w‖ := by
          filter_upwards [hfderiv.isLittleO.bound hε] with z hz
          rw [Real.norm_eq_abs, abs_le] at hz
          simpa using hz.2
        filter_upwards [Metric.ball_mem_nhds w (sub_pos.2 (Metric.mem_ball.1 hw_ball)), h1] with
          z hz_ball hz_lin
        have hz_cb : z ∈ Metric.closedBall x ρ := by
          rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hz_ball hw_ball
          linarith [dist_triangle z w x]
        have hmin_z : f w + K * ‖w - y‖ ≤ f z + K * ‖z - y‖ := hw_min hz_cb
        simp only [EReal.toReal_coe] at *
        rw [EReal.coe_le_coe_iff]
        have hinner : innerSL ℝ (-g₀) (z - w) = -⟪g₀, z - w⟫_ℝ := by
          rw [innerSL_apply_apply, inner_neg_left]
        rw [hinner]
        linarith
      have hle_L := hbnd w hw_mem (-g₀)
        (innerFrechetSubdiff_subset_innerLimitingSubdiff (fun z ↦ (f z : EReal)) w hfr)
      rw [norm_neg, hg₀_norm] at hle_L
      linarith
    intro z hz
    calc f y = f w + K * ‖w - y‖ := by simp [hwy_eq]
      _ ≤ f z + K * ‖z - y‖ := hw_min hz
  have hup : ∀ y ∈ Metric.ball x (ρ / 8), f y ≤ f x + max 1 ((L + 1) * ρ / 8) := fun y hy ↦ by
    by_cases hgt : f x + 1 < f y
    · let K : ℝ := max (L + 1) (4 * (f y - f x) / ρ)
      have hKL : L < K := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hK_ge : 4 * (f y - f x) / ρ ≤ K := le_max_right _ _
      have hle := hmin_eq y K (Metric.ball_subset_ball (by linarith) hy) hKL (fun z hz ↦ ?_) x
        (Metric.mem_closedBall_self hρ.le)
      · have hxy : ‖x - y‖ ≤ ρ / 8 := by
          rw [← dist_eq_norm, dist_comm]; exact (Metric.mem_ball.1 hy).le
        have hK_nonneg : 0 ≤ K := by positivity
        rcases max_cases (L + 1) (4 * (f y - f x) / ρ) with ⟨hK_eq, _⟩ | ⟨hK_eq, _⟩
        · have : K * ‖x - y‖ ≤ (L + 1) * (ρ / 8) := by
            dsimp [K]; rw [hK_eq]
            exact mul_le_mul_of_nonneg_left hxy (by positivity)
          linarith [le_max_right (1 : ℝ) ((L + 1) * ρ / 8)]
        · have h1 : K * ‖x - y‖ ≤ (4 * (f y - f x) / ρ) * (ρ / 8) := by
            dsimp [K]; rw [hK_eq]
            exact mul_le_mul_of_nonneg_left hxy (div_nonneg (by linarith) hρ.le)
          have h2 : (4 * (f y - f x) / ρ) * (ρ / 8) = (1 / 2 : ℝ) * (f y - f x) := by
            field_simp [hρ.ne']; ring
          linarith [le_max_left (1 : ℝ) ((L + 1) * ρ / 8)]
      · have hzy : 7 * ρ / 8 ≤ ‖z - y‖ := by
          have hyx : ‖y - x‖ ≤ ρ / 8 := by simpa [dist_eq_norm] using (Metric.mem_ball.1 hy).le
          have htri : ‖z - x‖ ≤ ‖z - y‖ + ‖y - x‖ := by simpa using norm_add_le (z - y) (y - x)
          linarith
        have h1 : (4 * (f y - f x) / ρ) * (7 * ρ / 8) ≤ K * ‖z - y‖ :=
          mul_le_mul hK_ge hzy (by positivity) (by positivity)
        have h2 : (4 * (f y - f x) / ρ) * (7 * ρ / 8) = (7 / 2 : ℝ) * (f y - f x) := by
          field_simp [hρ.ne']; ring
        linarith [hlow z (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz.le)]
    · linarith [le_max_left (1 : ℝ) ((L + 1) * ρ / 8)]
  let M : ℝ := f x + max 1 ((L + 1) * ρ / 8)
  let K₀ : ℝ := max (L + 1) (2 * (M - (f x - 1) + 1) / (ρ / 2))
  have hK₀_pos : 0 ≤ K₀ := by positivity
  refine ⟨K₀, hK₀_pos, Metric.ball x (ρ / 8), Metric.ball_mem_nhds x (by positivity),
    fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  have hone : ∀ a ∈ Metric.ball x (ρ / 8), ∀ b ∈ Metric.ball x (ρ / 8),
      f a - f b ≤ K₀ * ‖a - b‖ := fun a ha b hb ↦ by
    have hle := hmin_eq a K₀ (Metric.ball_subset_ball (by linarith) ha)
      (lt_of_lt_of_le (by linarith) (le_max_left _ _)) (fun z hz ↦ ?_) b
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hb))
    · rw [norm_sub_rev] at hle; linarith
    · have hza : ρ / 2 ≤ ‖z - a‖ := by
        have hax : ‖a - x‖ ≤ ρ / 8 := by simpa [dist_eq_norm] using (Metric.mem_ball.1 ha).le
        have htri : ‖z - x‖ ≤ ‖z - a‖ + ‖a - x‖ := by simpa using norm_add_le (z - a) (a - x)
        linarith
      have h1 : (2 * (M - (f x - 1) + 1) / (ρ / 2)) * (ρ / 2) ≤ K₀ * ‖z - a‖ :=
        mul_le_mul (le_max_right _ _) hza (by positivity) hK₀_pos
      have h2 : (2 * (M - (f x - 1) + 1) / (ρ / 2)) * (ρ / 2) = 2 * (M - (f x - 1) + 1) :=
        div_mul_cancel₀ _ (by positivity)
      have hM_nn : 0 ≤ M - (f x - 1) + 1 := by
        have : 0 ≤ max 1 ((L + 1) * ρ / 8) := by positivity
        dsimp [M]; linarith
      linarith [hlow z (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz.le), hup a ha]
  rw [abs_le]
  refine ⟨?_, hone y₁ hy₁ y₂ hy₂⟩
  have hsym := hone y₂ hy₂ y₁ hy₁
  rw [norm_sub_rev] at hsym
  linarith

private lemma segment_lipschitz_of_clarke_norm_le
    {f : H → ℝ} {L : ℝ} {a b : H}
    (hlip : ∀ z ∈ segment ℝ a b, IsLocallyLipschitzAt f z)
    (hbnd : ∀ z ∈ segment ℝ a b,
      ∀ g ∈ innerLimitingSubdiff (fun w ↦ (f w : EReal)) z, ‖g‖ ≤ L) :
    |f b - f a| ≤ L * ‖b - a‖ := by
  by_cases hab : a = b
  · simp [hab]
  · obtain ⟨z, hz_open, g, hg_mem, hmv⟩ :=
      exists_mem_openSegment_inner_clarkeGradSubdiff_eq hab hlip
    have hz_seg : z ∈ segment ℝ a b := openSegment_subset_segment ℝ a b hz_open
    rw [clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff (hlip z hz_seg)] at hg_mem
    have hg_norm : ‖g‖ ≤ L := by
      have hsub : convexHull ℝ (innerLimitingSubdiff (fun w ↦ (f w : EReal)) z) ⊆
          Metric.closedBall (0 : H) L :=
        convexHull_min (fun v hv ↦ by
          simpa [Metric.mem_closedBall, dist_zero_right] using hbnd z hz_seg v hv)
          (convex_closedBall (0 : H) L)
      simpa [Metric.mem_closedBall, dist_zero_right] using hsub hg_mem
    rw [hmv]
    exact (abs_real_inner_le_norm g (b - a)).trans
      (mul_le_mul_of_nonneg_right hg_norm (norm_nonneg _))

omit [FiniteDimensional ℝ H] in
private lemma unit_mem_asymptoticCone_coe {f : H → ℝ} {u : H} (hu : ‖u‖ = 1) :
    u ∈ asymptoticCone ℝ {x : H | (f x : EReal) ≠ ⊤} := by
  rw [mem_asymptoticCone_iff_exists_seq_of_norm_eq_one hu]
  refine ⟨fun k : ℕ ↦ ((k : ℝ) + 1) • u, fun _ ↦ EReal.coe_ne_top _, ?_, ?_⟩
  · refine tendsto_nat_add_one.congr fun k ↦ ?_
    rw [norm_smul, hu, Real.norm_of_nonneg (by positivity), mul_one]
  · refine tendsto_const_nhds.congr fun k ↦ ?_
    rw [norm_smul, hu, Real.norm_of_nonneg (by positivity), mul_one, smul_smul,
      inv_mul_cancel₀ (by positivity), one_smul]

/-- **Characterization of directional Lipschitzness at infinity**: a proper lower semicontinuous
function `f : H → ℝ` is directionally Lipschitz at infinity in unit direction `u` if and only if
its directional horizon subdifferential at infinity in direction `u` equals `{0}`. -/
theorem isDirLipschitzAtInf_iff_innerDirInfHorizonSubdiff_eq_singleton_zero
    {f : H → ℝ} (hf : LowerSemicontinuous (fun x ↦ (f x : EReal)))
    {u : H} (hu : ‖u‖ = 1) :
    IsDirLipschitzAtInf f u ↔
      innerDirInfHorizonSubdiff (fun x ↦ (f x : EReal)) u = {0} := by
  constructor
  · intro hlip
    refine Subset.antisymm (hlip.innerDirInfHorizonSubdiff_subset_singleton_zero hu) ?_
    rw [singleton_subset_iff]
    rcases nonempty_innerDirInfLimitingSubdiff_union_innerDirInfHorizonSubdiff
      hf (fun _ ↦ EReal.coe_ne_bot _) hu (unit_mem_asymptoticCone_coe hu) with ⟨ξ, hξ | hξ⟩
    · rw [innerDirInfLimitingSubdiff_eq_limsup_limiting] at hξ
      obtain ⟨x, ξs, hξs, hdir, hlim⟩ := hξ
      rw [innerDirInfHorizonSubdiff_eq_limsup_smul_limiting hf (fun _ ↦ EReal.coe_ne_bot _)]
      exact ⟨x, ξs, fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1), inv_nat_pos, tendsto_inv_nat,
        hξs, hdir, by simpa [zero_smul] using tendsto_inv_nat.smul hlim⟩
    · simpa [zero_smul] using smul_mem_innerDirInfHorizonSubdiff le_rfl hξ.1
  · intro hhor
    have hunif : ∃ L > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∃ δ₀ > (0 : ℝ),
        δ₀ ≤ min 1 (Real.sqrt 2) ∧
        ∀ x ∈ dirInfNhds R₀ δ₀ u,
          ∀ g ∈ innerLimitingSubdiff (fun w ↦ (f w : EReal)) x, ‖g‖ ≤ L := by
      by_contra hnot
      push Not at hnot
      have hex : ∀ k : ℕ, ∃ x ∈ dirInfNhds ((k : ℝ) + 1)
          (min 1 (Real.sqrt 2) / ((k : ℝ) + 1)) u,
          ∃ g ∈ innerLimitingSubdiff (fun w ↦ (f w : EReal)) x, (k : ℝ) + 1 < ‖g‖ := fun k ↦
        hnot ((k : ℝ) + 1) (by positivity) ((k : ℝ) + 1) (by positivity)
          (min 1 (Real.sqrt 2) / ((k : ℝ) + 1))
          (div_pos (lt_min zero_lt_one (Real.sqrt_pos.2 zero_lt_two)) (by positivity))
          (div_le_self (le_min zero_le_one (Real.sqrt_nonneg _)) (by linarith))
      choose x hx_nhds g hg_mem hg_norm using hex
      have hdir : dirTendstoAtInf x u := by
        rw [dirTendstoAtInf_iff_forall_dirInfNhds hu]
        intro R δ hR hδ
        obtain ⟨N₁, hN₁⟩ := exists_nat_gt R
        obtain ⟨N₂, hN₂⟩ := exists_nat_gt (min 1 (Real.sqrt 2) / δ)
        filter_upwards [eventually_ge_atTop (max N₁ N₂)] with k hk
        have hk1 : (N₁ : ℝ) ≤ k := Nat.cast_le.2 ((le_max_left _ _).trans hk)
        have hk2 : (N₂ : ℝ) ≤ k := Nat.cast_le.2 ((le_max_right _ _).trans hk)
        refine dirInfNhds_mono (by linarith) ?_ (hx_nhds k)
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        have hlt := (div_lt_iff₀ hδ).1 hN₂
        nlinarith [le_min (zero_le_one : (0 : ℝ) ≤ 1) (Real.sqrt_nonneg 2)]
      obtain ⟨ξ, hξ_sph, ψ, hψ, hξ_lim⟩ := (isCompact_sphere (0 : H) 1).tendsto_subseq
        (fun k ↦ unit_mem_sphere (lt_of_lt_of_le (by positivity) (hg_norm k).le))
      have hinv_lim := inv_subseq_tendsto_zero (a := fun k ↦ ‖g k‖) hψ
        (fun k : ℕ ↦ (hg_norm k).le)
      have hξ_hor : ξ ∈ innerDirInfHorizonSubdiff (fun w ↦ (f w : EReal)) u := by
        rw [innerDirInfHorizonSubdiff_eq_limsup_smul_limiting hf (fun _ ↦ EReal.coe_ne_bot _)]
        exact ⟨fun k ↦ x (ψ k), fun k ↦ g (ψ k), fun k ↦ (‖g (ψ k)‖)⁻¹,
          fun k ↦ inv_pos.2 (lt_of_lt_of_le (by positivity) (hg_norm (ψ k)).le),
          hinv_lim, fun k ↦ hg_mem (ψ k),
          dirTendstoAtInf_subseq hdir hψ.tendsto_atTop, hξ_lim⟩
      rw [hhor, mem_singleton_iff] at hξ_hor
      have h1 : ‖ξ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hξ_sph
      rw [hξ_hor, norm_zero] at h1; norm_num at h1
    obtain ⟨L, hL, R₀, hR₀, δ₀, hδ₀, hδ₀_le, hbnd_nhds⟩ := hunif
    have hloc_lip : ∀ x ∈ interior (dirInfNhds R₀ δ₀ u), IsLocallyLipschitzAt f x := fun x hx ↦ by
      have hsub_open : IsOpen {z : H | ((f x - 1 : ℝ) : EReal) < (f z : EReal)} :=
        hf.isOpen_preimage ((f x - 1 : ℝ) : EReal)
      obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.1
        (isOpen_interior.inter hsub_open) x ⟨hx, EReal.coe_lt_coe_iff.2 (by linarith)⟩
      refine isLocallyLipschitzAt_of_innerLimitingSubdiff_norm_le hf hL.le (half_pos hρ)
        (fun z hz ↦ (EReal.coe_lt_coe_iff.1
          (hρ_sub (Metric.closedBall_subset_ball (half_lt_self hρ) hz)).2).le)
        (fun z hz g hg ↦ hbnd_nhds z (interior_subset
          (hρ_sub (Metric.closedBall_subset_ball (half_lt_self hρ) hz)).1) g hg)
    let R₁ : ℝ := 2 * (R₀ + 1)
    let δ₁ : ℝ := δ₀ / 2
    have hδ₁_pos : 0 < δ₁ := half_pos hδ₀
    have hδ₁_le_half : δ₁ ≤ 1 / 2 := by
      have : δ₀ ≤ 1 := hδ₀_le.trans (min_le_left 1 (Real.sqrt 2))
      dsimp [δ₁]; linarith
    have hδ₁_le_sqrt2 : δ₁ ≤ Real.sqrt 2 :=
      le_trans (half_le_self hδ₀.le) (hδ₀_le.trans (min_le_right 1 (Real.sqrt 2)))
    have hint_of_R01 : ∀ p ∈ dirInfNhds (R₀ + 1) δ₁ u, p ∈ interior (dirInfNhds R₀ δ₀ u) :=
      fun p hp ↦ mem_dirInfNhds_interior_of_lt hR₀.le (by linarith) (half_lt_self hδ₀) hu hp
    refine ⟨3 * L, by positivity, R₁, by positivity, δ₁, hδ₁_pos, fun x hx y hy ↦ ?_⟩
    rw [mem_dirInfNhds_of_norm_eq_one_iff hu (by positivity : (0 : ℝ) ≤ R₁)] at hx hy
    have hx_pos : 0 < ‖x‖ := lt_trans (by positivity) hx.1
    have hy_pos : 0 < ‖y‖ := lt_trans (by positivity) hy.1
    let z : H := (‖y‖ / ‖x‖) • x
    have hz_norm : ‖z‖ = ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hy_pos.le hx_pos.le),
        div_mul_cancel₀ _ hx_pos.ne']
    have hz_unit : ‖z‖⁻¹ • z = ‖x‖⁻¹ • x := by
      rw [hz_norm, smul_smul]; congr 1; field_simp [hx_pos.ne', hy_pos.ne']
    have hseg1 : ∀ p ∈ segment ℝ x z, p ∈ dirInfNhds (R₀ + 1) δ₁ u := by
      rintro p ⟨a, b, ha, hb, hab, rfl⟩
      have hc : 0 < a + b * (‖y‖ / ‖x‖) := by
        by_cases ha0 : a = 0
        · subst ha0; rw [zero_add] at hab; subst hab; positivity
        · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne ha (Ne.symm ha0)) (by positivity)
      have hp_eq : a • x + b • z = (a + b * (‖y‖ / ‖x‖)) • x := by
        dsimp [z]; rw [smul_smul, ← add_smul]
      have hp_norm : ‖a • x + b • z‖ = a * ‖x‖ + b * ‖y‖ := by
        rw [hp_eq, norm_smul, Real.norm_of_nonneg hc.le, add_mul, mul_assoc,
          div_mul_cancel₀ _ hx_pos.ne']
      rw [mem_dirInfNhds_of_norm_eq_one_iff hu (by positivity)]
      refine ⟨by nlinarith [hx.1, hy.1], ?_⟩
      have hp_unit : ‖a • x + b • z‖⁻¹ • (a • x + b • z) = ‖x‖⁻¹ • x := by
        rw [hp_norm, hp_eq, smul_smul]; congr 1; field_simp [hx_pos.ne']
        have hpos : 0 < a * ‖x‖ + b * ‖y‖ := by nlinarith [hx.1, hy.1]
        exact div_self hpos.ne'
      rw [hp_unit]; exact hx.2
    have hseg2 : ∀ p ∈ segment ℝ z y, p ∈ dirInfNhds (R₀ + 1) δ₁ u := by
      rintro p ⟨a, b, ha, hb, hab, rfl⟩
      have hcone : a • z + b • y ∈ dirCone δ₁ u :=
        convex_dirCone hu hδ₁_pos.le hδ₁_le_sqrt2
          ((dirInfNhds_subset_dirCone R₁ δ₁ u) ((mem_dirInfNhds_of_norm_eq_one_iff hu
            (by positivity)).2 ⟨hz_norm.symm ▸ hy.1, hz_unit.symm ▸ hx.2⟩))
          ((dirInfNhds_subset_dirCone R₁ δ₁ u) ((mem_dirInfNhds_of_norm_eq_one_iff hu
            (by positivity)).2 hy)) ha hb hab
      have hdist_u : ‖(a • z + b • y) - ‖y‖ • u‖ ≤ δ₁ * ‖y‖ := by
        have hdecomp : (a • z + b • y) - ‖y‖ • u =
            (a * ‖y‖) • (‖z‖⁻¹ • z - u) + (b * ‖y‖) • (‖y‖⁻¹ • y - u) := by
          have hz_id : (a * ‖y‖) • (‖z‖⁻¹ • z) = a • z := by
            rw [hz_norm, smul_smul, mul_assoc, mul_inv_cancel₀ hy_pos.ne', mul_one]
          have hy_id : (b * ‖y‖) • (‖y‖⁻¹ • y) = b • y := by
            rw [smul_smul, mul_assoc, mul_inv_cancel₀ hy_pos.ne', mul_one]
          rw [smul_sub, hz_id, smul_sub, hy_id]
          have hu_id : ‖y‖ • u = (a * ‖y‖) • u + (b * ‖y‖) • u := by
            rw [← add_smul, ← add_mul, hab, one_mul]
          rw [hu_id]; abel
        rw [hdecomp]
        calc ‖(a * ‖y‖) • (‖z‖⁻¹ • z - u) + (b * ‖y‖) • (‖y‖⁻¹ • y - u)‖
            ≤ ‖(a * ‖y‖) • (‖z‖⁻¹ • z - u)‖ + ‖(b * ‖y‖) • (‖y‖⁻¹ • y - u)‖ := norm_add_le _ _
          _ ≤ (a * ‖y‖) * δ₁ + (b * ‖y‖) * δ₁ := by
              rw [norm_smul (a * ‖y‖), norm_smul (b * ‖y‖),
                Real.norm_of_nonneg (mul_nonneg ha hy_pos.le),
                Real.norm_of_nonneg (mul_nonneg hb hy_pos.le), hz_unit]
              exact add_le_add
                (mul_le_mul_of_nonneg_left hx.2 (mul_nonneg ha hy_pos.le))
                (mul_le_mul_of_nonneg_left hy.2 (mul_nonneg hb hy_pos.le))
          _ = δ₁ * ‖y‖ := by rw [← add_mul, ← add_mul, hab, one_mul, mul_comm]
      have hp_norm_gt : R₀ + 1 < ‖a • z + b • y‖ := by
        have htri : ‖‖y‖ • u‖ ≤ ‖(a • z + b • y) - ‖y‖ • u‖ + ‖a • z + b • y‖ := by
          rw [← norm_sub_rev (‖y‖ • u) (a • z + b • y)]
          simpa using norm_add_le (‖y‖ • u - (a • z + b • y)) (a • z + b • y)
        rw [norm_smul, Real.norm_of_nonneg hy_pos.le, hu, mul_one] at htri
        nlinarith [hy.1]
      rw [mem_dirInfNhds_iff]
      exact ⟨hp_norm_gt, mem_dirCone_iff.1 hcone⟩
    have hlip1 := segment_lipschitz_of_clarke_norm_le
      (fun p hp ↦ hloc_lip p (hint_of_R01 p (hseg1 p hp)))
      (fun p hp g hg ↦ hbnd_nhds p (interior_subset (hint_of_R01 p (hseg1 p hp))) g hg)
    have hlip2 := segment_lipschitz_of_clarke_norm_le
      (fun p hp ↦ hloc_lip p (hint_of_R01 p (hseg2 p hp)))
      (fun p hp g hg ↦ hbnd_nhds p (interior_subset (hint_of_R01 p (hseg2 p hp))) g hg)
    have hzx_le : ‖z - x‖ ≤ ‖x - y‖ := by
      have heq : z - x = ((‖y‖ - ‖x‖) / ‖x‖) • x := by
        dsimp [z]; rw [sub_div, div_self hx_pos.ne', sub_smul, one_smul]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hx_pos,
        div_mul_cancel₀ _ hx_pos.ne', abs_sub_comm]
      exact abs_norm_sub_norm_le x y
    have hyz_le : ‖y - z‖ ≤ 2 * ‖x - y‖ := by
      calc ‖y - z‖ ≤ ‖y - x‖ + ‖x - z‖ := by simpa using norm_add_le (y - x) (x - z)
        _ = ‖x - y‖ + ‖z - x‖ := by rw [norm_sub_rev y x, norm_sub_rev x z]
        _ ≤ 2 * ‖x - y‖ := by linarith
    calc |f x - f y| ≤ |f z - f x| + |f y - f z| := by
          rw [abs_sub_comm (f x) (f y), add_comm]
          simpa [sub_add_sub_cancel] using abs_add_le (f y - f z) (f z - f x)
      _ ≤ L * ‖z - x‖ + L * ‖y - z‖ := add_le_add hlip1 hlip2
      _ ≤ (3 * L) * ‖x - y‖ := by nlinarith

/-- **Nonemptiness of the directional limiting subdifferential at infinity** under directional
Lipschitzness. -/
theorem nonempty_innerDirInfLimitingSubdiff_of_isDirLipschitzAtInf
    {f : H → ℝ} (hf : LowerSemicontinuous (fun x ↦ (f x : EReal)))
    {u : H} (hu : ‖u‖ = 1) (hlip : IsDirLipschitzAtInf f u) :
    (innerDirInfLimitingSubdiff (fun x ↦ (f x : EReal)) u).Nonempty := by
  rcases nonempty_innerDirInfLimitingSubdiff_union_innerDirInfHorizonSubdiff
    hf (fun _ ↦ EReal.coe_ne_bot _) hu (unit_mem_asymptoticCone_coe hu) with ⟨ξ, hξ | hξ⟩
  · exact ⟨ξ, hξ⟩
  · exfalso; exact hξ.2 (hlip.innerDirInfHorizonSubdiff_subset_singleton_zero hu hξ.1)

/-- **Compactness of the directional limiting subdifferential at infinity** under directional
Lipschitzness. -/
theorem isCompact_innerDirInfLimitingSubdiff_of_isDirLipschitzAtInf
    {f : H → ℝ} {u : H} (hu : ‖u‖ = 1) (hlip : IsDirLipschitzAtInf f u) :
    IsCompact (innerDirInfLimitingSubdiff (fun x ↦ (f x : EReal)) u) := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨isClosed_iff_forall_filter.2 fun ξ l hl hl_mem hl_nhds ↦ ?_, ?_⟩
  · have : l.NeBot := hl
    have hstep : ∀ k : ℕ, ∃ (x g : H),
        x ∈ dirInfNhds ((k : ℝ) + 1) ((1 : ℝ) / ((k : ℝ) + 1)) u ∧
        g ∈ innerLimitingSubdiff (fun z ↦ (f z : EReal)) x ∧
        ‖g - ξ‖ ≤ (2 : ℝ) / ((k : ℝ) + 1) := fun k ↦ by
      have h1 : ∀ᶠ y in l, y ∈ Metric.ball ξ ((1 : ℝ) / ((k : ℝ) + 1)) :=
        hl_nhds (Metric.ball_mem_nhds ξ (inv_nat_pos k))
      have h2 : ∀ᶠ y in l, y ∈ innerDirInfLimitingSubdiff (fun x ↦ (f x : EReal)) u :=
        Filter.le_def.1 hl_mem _ (Filter.mem_principal_self _)
      obtain ⟨ξ', hξ'_nhds, hξ'_mem⟩ := (h1.and h2).exists
      rw [innerDirInfLimitingSubdiff_eq_limsup_limiting] at hξ'_mem
      obtain ⟨x, gs, hgs, hdir, hgs_lim⟩ := hξ'_mem
      have hnhds := (dirTendstoAtInf_iff_forall_dirInfNhds hu).1 hdir
        ((k : ℝ) + 1) ((1 : ℝ) / ((k : ℝ) + 1)) (by positivity) (inv_nat_pos k)
      obtain ⟨m, hm1, hm2⟩ :=
        (hnhds.and (hgs_lim.eventually (Metric.ball_mem_nhds ξ' (inv_nat_pos k)))).exists
      refine ⟨x m, gs m, hm1, hgs m, ?_⟩
      have d1 : ‖gs m - ξ'‖ < (1 : ℝ) / ((k : ℝ) + 1) := by
        simpa [dist_eq_norm] using Metric.mem_ball.1 hm2
      have d2 : ‖ξ' - ξ‖ < (1 : ℝ) / ((k : ℝ) + 1) := by
        simpa [dist_eq_norm] using Metric.mem_ball.1 hξ'_nhds
      have htri : ‖gs m - ξ‖ ≤ ‖gs m - ξ'‖ + ‖ξ' - ξ‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (gs m - ξ') (ξ' - ξ)
      have htwo : (1 : ℝ) / ((k : ℝ) + 1) + (1 : ℝ) / ((k : ℝ) + 1) = (2 : ℝ) / ((k : ℝ) + 1) := by
        ring
      linarith
    choose x g hx_nhds hg_mem hg_dist using hstep
    rw [innerDirInfLimitingSubdiff_eq_limsup_limiting]
    refine ⟨x, g, hg_mem, ?_, ?_⟩
    · rw [dirTendstoAtInf_iff_forall_dirInfNhds hu]
      intro R δ hR hδ
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt R
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / δ)
      filter_upwards [eventually_ge_atTop (max N₁ N₂)] with k hk
      have hk1 : (N₁ : ℝ) ≤ k := Nat.cast_le.2 ((le_max_left _ _).trans hk)
      have hk2 : (N₂ : ℝ) ≤ k := Nat.cast_le.2 ((le_max_right _ _).trans hk)
      refine dirInfNhds_mono (by linarith) ?_ (hx_nhds k)
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      have hlt := (div_lt_iff₀ hδ).1 hN₂
      nlinarith
    · have h0 : Tendsto (fun k ↦ g k - ξ) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.2
          (squeeze_zero (fun _ ↦ norm_nonneg _) hg_dist
            (by
              simpa [mul_zero] using (tendsto_inv_nat.const_mul 2).congr fun k : ℕ ↦
                show 2 * ((1 : ℝ) / ((k : ℝ) + 1)) = (2 : ℝ) / ((k : ℝ) + 1) by ring))
      simpa using h0.add (tendsto_const_nhds (x := ξ))
  · obtain ⟨L, hL, R, hR, δ, hδ, hlip_nhds⟩ := hlip
    rw [isBounded_iff_forall_norm_le]
    refine ⟨L + 1, fun ξ hξ ↦ ?_⟩
    rw [innerDirInfLimitingSubdiff_eq_limsup_frechet] at hξ
    obtain ⟨x, gs, hgs, hdir, hgs_lim⟩ := hξ
    have hnhds := (dirTendstoAtInf_iff_forall_dirInfNhds hu).1 hdir
      (R + 1) (δ / 2) (by linarith) (half_pos hδ)
    have hbound : ∀ᶠ k in atTop, ‖gs k‖ ≤ L + 1 := by
      filter_upwards [hnhds] with k hk
      have hint : x k ∈ interior (dirInfNhds R δ u) :=
        mem_dirInfNhds_interior_of_lt hR.le (by linarith) (half_lt_self hδ) hu hk
      obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.1 isOpen_interior (x k) hint
      have hfr := (mem_innerFrechetSubdiff_iff.1 (hgs k)).2.2 1 zero_lt_one
      obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.1 hfr
      have hρ' : 0 < min r ρ := lt_min hr hρ
      by_cases hg0 : gs k = 0
      · simp [hg0]; linarith
      · have hgnorm_pos : 0 < ‖gs k‖ := norm_pos_iff.2 hg0
        let v : H := ‖gs k‖⁻¹ • gs k
        have hv : ‖v‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hgnorm_pos.le),
            inv_mul_cancel₀ hgnorm_pos.ne']
        let t : ℝ := min r ρ / 2
        have ht : 0 < t := half_pos hρ'
        let z : H := x k + t • v
        have hz_dist : dist z (x k) < min r ρ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg ht.le, hv, mul_one]
          exact half_lt_self hρ'
        have hz_nhds : z ∈ dirInfNhds R δ u :=
          interior_subset (hr_sub (lt_of_lt_of_le hz_dist (min_le_left _ _)))
        have hz_fr := hρ_sub (lt_of_lt_of_le hz_dist (min_le_right _ _))
        simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff, innerSL_apply_apply, z,
          add_sub_cancel_left, inner_smul_right] at hz_fr
        rw [norm_smul, Real.norm_of_nonneg ht.le, hv, mul_one, EReal.toReal_coe] at hz_fr
        have hlip_z := hlip_nhds z hz_nhds (x k) (interior_subset hint)
        rw [show z - x k = t • v by simp [z], norm_smul, Real.norm_of_nonneg ht.le, hv, mul_one]
          at hlip_z
        have hmul : t * ⟪gs k, v⟫_ℝ ≤ t * (L + 1) := by linarith [(abs_le.1 hlip_z).2]
        have hinner_le : ⟪gs k, v⟫_ℝ ≤ L + 1 := (mul_le_mul_iff_right₀ ht).1 hmul
        have hinner_eq : ⟪gs k, v⟫_ℝ = ‖gs k‖ := by
          dsimp [v]
          rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
            inv_mul_cancel₀ hgnorm_pos.ne', one_mul]
        linarith
    exact le_of_tendsto ((continuous_norm.tendsto ξ).comp hgs_lim) hbound

/-- **Characterization of global Lipschitzness at infinity**: in a nontrivial finite-dimensional
real inner product space, a proper lower semicontinuous function `f : H → ℝ` is Lipschitz at
infinity if and only if its horizon subdifferential at infinity equals `{0}`. -/
theorem isLipschitzAtInfinity_iff_horizonSubdiffAtInfinity_eq_singleton_zero [Nontrivial H]
    {f : H → ℝ} (hf : LowerSemicontinuous (fun x ↦ (f x : EReal))) :
    IsLipschitzAtInfinity f ↔
      horizonSubdiffAtInfinity (fun x ↦ (f x : EReal)) = {0} := by
  constructor
  · intro hlip
    exact horizonSubdiffAtInfinity_coe_eq_singleton_zero_of_isLipschitzAtInfinity hlip
  · intro hhor
    have hdir_lip : ∀ u : Metric.sphere (0 : H) 1, IsDirLipschitzAtInf f u.val := fun u ↦ by
      have hu : ‖u.val‖ = 1 := by simp
      rw [isDirLipschitzAtInf_iff_innerDirInfHorizonSubdiff_eq_singleton_zero hf hu]
      refine Subset.antisymm
        (hhor ▸ innerDirInfHorizonSubdiff_subset_horizonSubdiffAtInfinity _ u.val) ?_
      rcases nonempty_innerDirInfLimitingSubdiff_union_innerDirInfHorizonSubdiff
        hf (fun _ ↦ EReal.coe_ne_bot _) hu (unit_mem_asymptoticCone_coe hu) with ⟨ξ, hξ | hξ⟩
      · rw [innerDirInfLimitingSubdiff_eq_limsup_limiting] at hξ
        obtain ⟨x, ξs, hξs, hdir, hlim⟩ := hξ
        rw [innerDirInfHorizonSubdiff_eq_limsup_smul_limiting hf (fun _ ↦ EReal.coe_ne_bot _)]
        exact singleton_subset_iff.2 ⟨x, ξs, fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1),
          inv_nat_pos, tendsto_inv_nat, hξs, hdir,
          by simpa [zero_smul] using tendsto_inv_nat.smul hlim⟩
      · exact singleton_subset_iff.2
          (by simpa [zero_smul] using smul_mem_innerDirInfHorizonSubdiff le_rfl hξ.1)
    choose Lu hLu Ru hRu δu hδu hlipu using hdir_lip
    have : CompactSpace (Metric.sphere (0 : H) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
    obtain ⟨s, hs_cov⟩ := CompactSpace.elim_nhds_subcover
      (fun u : Metric.sphere (0 : H) 1 ↦
        {v : Metric.sphere (0 : H) 1 | dist v.val u.val < δu u / 2})
      (fun u ↦ (isOpen_lt (continuous_subtypeVal.dist
        continuous_const) continuous_const).mem_nhds (by simp [half_pos (hδu u)]))
    obtain ⟨u₀, hu₀⟩ := exists_norm_eq H (zero_le_one (α := ℝ))
    have hs_ne : s.Nonempty := by
      have hmem : (⟨u₀, by simp [hu₀]⟩ : Metric.sphere (0 : H) 1) ∈
          ⋃ u ∈ s, {v : Metric.sphere (0 : H) 1 | dist v.val u.val < δu u / 2} := by
        rw [hs_cov]; exact mem_univ _
      rw [mem_iUnion₂] at hmem
      obtain ⟨u, hu, _⟩ := hmem
      exact ⟨u, hu⟩
    let L₀ : ℝ := max 1 (s.sup' hs_ne fun u ↦ Lu u)
    let R₀ : ℝ := max 1 (s.sup' hs_ne fun u ↦ Ru u)
    let δ₀ : ℝ := min 1 (s.inf' hs_ne fun u ↦ δu u / 2)
    have hL₀ : 0 < L₀ := by positivity
    have hR₀ : 0 < R₀ := by positivity
    have hδ₀ : 0 < δ₀ :=
      lt_min zero_lt_one ((Finset.lt_inf'_iff hs_ne).2 fun u _ ↦ half_pos (hδu u))
    have hcover : ∀ w : H, R₀ < ‖w‖ →
        ∃ u ∈ s, w ∈ dirInfNhds (Ru u) (δu u) u.val ∧
          ‖‖w‖⁻¹ • w - u.val‖ < δu u / 2 ∧
          ∀ z : H, ‖z - (‖w‖⁻¹ • w)‖ < δ₀ → z ∈ Metric.sphere (0 : H) 1 →
            ∀ r : ℝ, R₀ < r → r • z ∈ dirInfNhds (Ru u) (δu u) u.val := fun w hw ↦ by
      have hw_pos : 0 < ‖w‖ := lt_trans hR₀ hw
      let uw : Metric.sphere (0 : H) 1 := ⟨‖w‖⁻¹ • w, unit_mem_sphere hw_pos⟩
      have hmem : uw ∈ ⋃ u ∈ s, {v : Metric.sphere (0 : H) 1 | dist v.val u.val < δu u / 2} := by
        rw [hs_cov]; exact mem_univ _
      rw [mem_iUnion₂] at hmem
      obtain ⟨u, hu_s, huw_ball⟩ := hmem
      have hu_sph : ‖u.val‖ = 1 := by simp
      have hRu_le : Ru u < ‖w‖ :=
        lt_of_le_of_lt ((Finset.le_sup' (fun v ↦ Ru v) hu_s).trans (le_max_right _ _)) hw
      have h2 : ‖uw.val - u.val‖ < δu u / 2 := by simpa [dist_eq_norm] using huw_ball
      refine ⟨u, hu_s, (mem_dirInfNhds_of_norm_eq_one_iff hu_sph (hRu u).le).2
        ⟨hRu_le, h2.le.trans (half_le_self (hδu u).le)⟩, h2, ?_⟩
      intro z hz hz_sph r hr
      have hr_pos : 0 < r := lt_trans hR₀ hr
      have hz1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz_sph
      rw [mem_dirInfNhds_of_norm_eq_one_iff hu_sph (hRu u).le]
      have hnorm_rz : ‖r • z‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hz1, mul_one]
      refine ⟨lt_of_le_of_lt ((Finset.le_sup' (fun v ↦ Ru v) hu_s).trans (le_max_right _ _))
        (hnorm_rz.symm ▸ hr), ?_⟩
      have hunit : ‖r • z‖⁻¹ • (r • z) = z := by
        rw [hnorm_rz, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
      rw [hunit]
      have h1 : ‖z - u.val‖ ≤ ‖z - uw.val‖ + ‖uw.val - u.val‖ := by
        simpa using norm_add_le (z - uw.val) (uw.val - u.val)
      have h3 : ‖z - uw.val‖ < δu u / 2 :=
        lt_of_lt_of_le hz (le_trans (min_le_right _ _) (Finset.inf'_le (fun v ↦ δu v / 2) hu_s))
      linarith
    let R : ℝ := R₀ + 1
    have hR : 0 < R := by positivity
    have hf_cont : ContinuousOn f (Metric.sphere (0 : H) R) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_iff_continuousAt.2 fun w ↦ ?_
      have hw_norm : ‖w.val‖ = R := by simp
      obtain ⟨u, hu_s, hw_nhds, hw_ang, _⟩ := hcover w.val (by linarith)
      have hu_sph : ‖u.val‖ = 1 := by simp
      have hlip_local : ContinuousAt f w.val := by
        rw [Metric.continuousAt_iff]
        intro ε hε
        let δc : ℝ := min (1 / 2) (min (R * (δu u / 4)) (ε / (2 * Lu u)))
        have hδc : 0 < δc :=
          lt_min (by norm_num) (lt_min (mul_pos hR (div_pos (hδu u) (by norm_num)))
            (div_pos hε (mul_pos (by norm_num) (hLu u))))
        refine ⟨δc, hδc, fun z hz ↦ ?_⟩
        rw [dist_eq_norm] at hz
        have hz_lt_half : ‖z - w.val‖ < 1 / 2 := lt_of_lt_of_le hz (min_le_left _ _)
        have hz_gt : R₀ + 1 / 2 < ‖z‖ := by
          have htri : ‖w.val‖ ≤ ‖z‖ + ‖w.val - z‖ := by simpa using norm_add_le z (w.val - z)
          rw [norm_sub_rev] at htri; linarith
        have hz_pos : 0 < ‖z‖ := by linarith
        have hz_nhds : z ∈ dirInfNhds (Ru u) (δu u) u.val := by
          rw [mem_dirInfNhds_of_norm_eq_one_iff hu_sph (hRu u).le]
          have hRu_le : Ru u ≤ R₀ :=
            (Finset.le_sup' (fun v ↦ Ru v) hu_s).trans (le_max_right _ _)
          refine ⟨by linarith, ?_⟩
          have hdiff : ‖z‖⁻¹ • z - ‖w.val‖⁻¹ • w.val =
              (‖z‖⁻¹ - ‖w.val‖⁻¹) • z + ‖w.val‖⁻¹ • (z - w.val) := by
            rw [sub_smul, smul_sub]; abel
          have h1 : ‖‖z‖⁻¹ • z - ‖w.val‖⁻¹ • w.val‖ ≤ 2 * ‖z - w.val‖ / R := by
            have hw_pos : 0 < ‖w.val‖ := by linarith
            calc ‖‖z‖⁻¹ • z - ‖w.val‖⁻¹ • w.val‖
                ≤ ‖(‖z‖⁻¹ - ‖w.val‖⁻¹) • z‖ + ‖‖w.val‖⁻¹ • (z - w.val)‖ := by
                    rw [hdiff]; exact norm_add_le _ _
              _ = |‖z‖⁻¹ - ‖w.val‖⁻¹| * ‖z‖ + ‖w.val‖⁻¹ * ‖z - w.val‖ := by
                    rw [norm_smul, Real.norm_eq_abs, norm_smul,
                      Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
              _ = |‖w.val‖ - ‖z‖| / R + ‖z - w.val‖ / R := by
                    have hinv : ‖z‖⁻¹ - ‖w.val‖⁻¹ = (‖w.val‖ - ‖z‖) / (‖z‖ * ‖w.val‖) := by
                      field_simp [hz_pos.ne', hw_pos.ne']
                    rw [hinv, abs_div, abs_of_pos (mul_pos hz_pos hw_pos), hw_norm,
                      div_mul_eq_mul_div, mul_comm |R - ‖z‖| ‖z‖,
                      mul_div_mul_left _ _ hz_pos.ne', div_eq_inv_mul]
                    ring
              _ ≤ 2 * ‖z - w.val‖ / R := by
                    have habs := abs_norm_sub_norm_le w.val z
                    rw [norm_sub_rev] at habs
                    have hdiv : |‖w.val‖ - ‖z‖| / R ≤ ‖z - w.val‖ / R :=
                      div_le_div_of_nonneg_right habs hR.le
                    have htwo : ‖z - w.val‖ / R + ‖z - w.val‖ / R = 2 * ‖z - w.val‖ / R := by ring
                    linarith
          have hz_lt_ang : ‖z - w.val‖ < R * (δu u / 4) :=
            lt_of_lt_of_le hz ((min_le_right _ _).trans (min_le_left _ _))
          have h2 : 2 * ‖z - w.val‖ / R < δu u / 2 := by
            rw [div_lt_iff₀ hR]; linarith
          have htri2 : ‖‖z‖⁻¹ • z - u.val‖ ≤
              ‖‖z‖⁻¹ • z - ‖w.val‖⁻¹ • w.val‖ + ‖‖w.val‖⁻¹ • w.val - u.val‖ := by
            simpa using norm_add_le (‖z‖⁻¹ • z - ‖w.val‖⁻¹ • w.val) (‖w.val‖⁻¹ • w.val - u.val)
          linarith
        have hlip_zw := hlipu u z hz_nhds w.val hw_nhds
        have hz_lt_eps : ‖z - w.val‖ < ε / (2 * Lu u) :=
          lt_of_lt_of_le hz ((min_le_right _ _).trans (min_le_right _ _))
        have hLu_pos := hLu u
        have hmul : Lu u * ‖z - w.val‖ < ε := by
          have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Lu u)).1 hz_lt_eps
          linarith
        rw [Real.dist_eq]
        exact lt_of_le_of_lt hlip_zw hmul
      exact hlip_local.comp continuous_subtypeVal.continuousAt
    have hsph_ne : (Metric.sphere (0 : H) R).Nonempty := ⟨R • u₀, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le, hu₀, mul_one]⟩
    obtain ⟨zMax, _, hzMax⟩ := (isCompact_sphere (0 : H) R).exists_isMaxOn hsph_ne
      (continuous_norm.comp_continuousOn hf_cont)
    let M : ℝ := |f zMax|
    have hM_nn : 0 ≤ M := abs_nonneg _
    have hM_bnd : ∀ z ∈ Metric.sphere (0 : H) R, |f z| ≤ M := fun z hz ↦ by
      simpa [M, Real.norm_eq_abs] using hzMax hz
    let L_glob : ℝ := L₀ * (2 / δ₀) + 2 * M / (R * δ₀)
    have hL₀_le : L₀ ≤ L_glob := by
      have hδ₀_le1 : δ₀ ≤ 1 := min_le_left _ _
      have htwo : (1 : ℝ) ≤ 2 / δ₀ := by rw [le_div_iff₀ hδ₀]; linarith
      nlinarith [div_nonneg (by positivity : (0 : ℝ) ≤ 2 * M) (mul_nonneg hR.le hδ₀.le)]
    rw [isLipschitzAtInfinity_iff]
    refine ⟨L_glob, lt_of_lt_of_le hL₀ hL₀_le, R, hR, fun x y hx hy ↦ ?_⟩
    have hx_pos : 0 < ‖x‖ := lt_trans hR hx
    have hy_pos : 0 < ‖y‖ := lt_trans hR hy
    let ux : H := ‖x‖⁻¹ • x
    let uy : H := ‖y‖⁻¹ • y
    have hux_sph : ux ∈ Metric.sphere (0 : H) 1 := unit_mem_sphere hx_pos
    have huy_sph : uy ∈ Metric.sphere (0 : H) 1 := unit_mem_sphere hy_pos
    have hux_norm : ‖ux‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hux_sph
    have huy_norm : ‖uy‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using huy_sph
    by_cases hang : ‖uy - ux‖ < δ₀
    · obtain ⟨u, hu_s, hx_nhds, _, hcov_y⟩ := hcover x (by linarith)
      have hy_nhds : y ∈ dirInfNhds (Ru u) (δu u) u.val := by
        have hy_eq : ‖y‖ • uy = y := smul_inv_smul₀ hy_pos.ne' y
        rw [← hy_eq]
        exact hcov_y uy hang huy_sph ‖y‖ (by linarith)
      have hLu_le : Lu u ≤ L₀ := (Finset.le_sup' (fun v ↦ Lu v) hu_s).trans (le_max_right _ _)
      exact (hlipu u x hx_nhds y hy_nhds).trans
        (mul_le_mul_of_nonneg_right (hLu_le.trans hL₀_le) (norm_nonneg _))
    · push Not at hang
      have hang' : δ₀ ≤ ‖ux - uy‖ := by rwa [norm_sub_rev] at hang
      let x₀ : H := R • ux
      let y₀ : H := R • uy
      have hx₀_sph : x₀ ∈ Metric.sphere (0 : H) R := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le,
          hux_norm, mul_one]
      have hy₀_sph : y₀ ∈ Metric.sphere (0 : H) R := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le,
          huy_norm, mul_one]
      have hrad_x : |f x - f x₀| ≤ L₀ * (‖x‖ - R) := by
        obtain ⟨u₁, hu₁_s, hx_nhds, _, hcov_x₀⟩ := hcover x (by linarith)
        have hx₀_nhds : x₀ ∈ dirInfNhds (Ru u₁) (δu u₁) u₁.val :=
          hcov_x₀ ux (by simpa [ux] using hδ₀) hux_sph R (by linarith)
        have hLu₁_le : Lu u₁ ≤ L₀ :=
          (Finset.le_sup' (fun v ↦ Lu v) hu₁_s).trans (le_max_right _ _)
        have hxx₀ : ‖x - x₀‖ = ‖x‖ - R := by
          have heq : x - x₀ = (‖x‖ - R) • ux := by
            rw [sub_smul]; dsimp [x₀, ux]; rw [smul_inv_smul₀ hx_pos.ne' x]
          rw [heq, norm_smul, Real.norm_of_nonneg (by linarith), hux_norm, mul_one]
        exact (hlipu u₁ x hx_nhds x₀ hx₀_nhds).trans
          (by rw [hxx₀]; exact mul_le_mul_of_nonneg_right hLu₁_le (by linarith))
      have hrad_y : |f y - f y₀| ≤ L₀ * (‖y‖ - R) := by
        obtain ⟨u₂, hu₂_s, hy_nhds, _, hcov_y₀⟩ := hcover y (by linarith)
        have hy₀_nhds : y₀ ∈ dirInfNhds (Ru u₂) (δu u₂) u₂.val :=
          hcov_y₀ uy (by simpa [uy] using hδ₀) huy_sph R (by linarith)
        have hLu₂_le : Lu u₂ ≤ L₀ :=
          (Finset.le_sup' (fun v ↦ Lu v) hu₂_s).trans (le_max_right _ _)
        have hyy₀ : ‖y - y₀‖ = ‖y‖ - R := by
          have heq : y - y₀ = (‖y‖ - R) • uy := by
            rw [sub_smul]; dsimp [y₀, uy]; rw [smul_inv_smul₀ hy_pos.ne' y]
          rw [heq, norm_smul, Real.norm_of_nonneg (by linarith), huy_norm, mul_one]
        exact (hlipu u₂ y hy_nhds y₀ hy₀_nhds).trans
          (by rw [hyy₀]; exact mul_le_mul_of_nonneg_right hLu₂_le (by linarith))
      have hsph_xy : |f x₀ - f y₀| ≤ 2 * M := by
        calc |f x₀ - f y₀| ≤ |f x₀| + |f y₀| := by
              simpa [sub_eq_add_neg] using abs_add_le (f x₀) (-f y₀)
          _ ≤ M + M := add_le_add (hM_bnd x₀ hx₀_sph) (hM_bnd y₀ hy₀_sph)
          _ = 2 * M := by ring
      have hsq_id : ‖x - y‖ ^ 2 = (‖x‖ - ‖y‖) ^ 2 + ‖x‖ * ‖y‖ * ‖ux - uy‖ ^ 2 := by
        have h1 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real x y
        have h2 : ‖ux - uy‖ ^ 2 = ‖ux‖ ^ 2 - 2 * ⟪ux, uy⟫_ℝ + ‖uy‖ ^ 2 := norm_sub_sq_real ux uy
        rw [hux_norm, huy_norm] at h2
        have h3 : ⟪x, y⟫_ℝ = ‖x‖ * ‖y‖ * ⟪ux, uy⟫_ℝ := by
          have hx_eq : x = ‖x‖ • ux := (smul_inv_smul₀ hx_pos.ne' x).symm
          have hy_eq : y = ‖y‖ • uy := (smul_inv_smul₀ hy_pos.ne' y).symm
          conv_lhs => rw [hx_eq, hy_eq]
          rw [inner_smul_left, inner_smul_right]; simp [mul_assoc]
        rw [h1, h3]
        have h4 : 2 * (‖x‖ * ‖y‖ * ⟪ux, uy⟫_ℝ) = ‖x‖ * ‖y‖ * (2 * ⟪ux, uy⟫_ℝ) := by ring
        rw [h4, show 2 * ⟪ux, uy⟫_ℝ = 2 - ‖ux - uy‖ ^ 2 by linarith]
        ring
      have hRδ_le : R * δ₀ ≤ ‖x - y‖ := by
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        have hang_sq : δ₀ ^ 2 ≤ ‖ux - uy‖ ^ 2 := sq_le_sq.2 (by
          rw [abs_of_pos hδ₀, abs_of_nonneg (norm_nonneg _)]; exact hang')
        have hxy_prod : R ^ 2 ≤ ‖x‖ * ‖y‖ := by nlinarith
        have h1 : (R * δ₀) ^ 2 ≤ ‖x‖ * ‖y‖ * ‖ux - uy‖ ^ 2 := by
          calc (R * δ₀) ^ 2 = R ^ 2 * δ₀ ^ 2 := by ring
            _ ≤ (‖x‖ * ‖y‖) * ‖ux - uy‖ ^ 2 :=
              mul_le_mul hxy_prod hang_sq (sq_nonneg δ₀) (by positivity)
        nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
      have hsum_le : ‖x‖ + ‖y‖ ≤ (2 / δ₀) * ‖x - y‖ := by
        have hhalf : (δ₀ / 2) * (‖x‖ + ‖y‖) ≤ ‖x - y‖ := by
          refine le_of_sq_le_sq ?_ (norm_nonneg _)
          have hδ₀_le1 : δ₀ ≤ 1 := min_le_left _ _
          have hδ_sq : δ₀ ^ 2 ≤ 1 := by nlinarith
          have hang_sq : δ₀ ^ 2 ≤ ‖ux - uy‖ ^ 2 := sq_le_sq.2 (by
            rw [abs_of_pos hδ₀, abs_of_nonneg (norm_nonneg _)]; exact hang')
          have h4xy : (δ₀ ^ 2) * (‖x‖ * ‖y‖) ≤ ‖x‖ * ‖y‖ * ‖ux - uy‖ ^ 2 := by
            rw [mul_comm (δ₀ ^ 2)]
            exact mul_le_mul_of_nonneg_left hang_sq (by positivity)
          have hid : (δ₀ / 2 * (‖x‖ + ‖y‖)) ^ 2 =
              (δ₀ ^ 2 / 4) * (‖x‖ - ‖y‖) ^ 2 + δ₀ ^ 2 * (‖x‖ * ‖y‖) := by ring
          have hsub_le : (δ₀ ^ 2 / 4) * (‖x‖ - ‖y‖) ^ 2 ≤ (‖x‖ - ‖y‖) ^ 2 :=
            mul_le_of_le_one_left (sq_nonneg _) (by linarith)
          linarith
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ₀]
        linarith
      calc |f x - f y| ≤ |f x - f x₀| + |f x₀ - f y₀| + |f y₀ - f y| := by
            have htri : |f x - f y| ≤ |f x - f x₀| + |f x₀ - f y| := by
              simpa [sub_add_sub_cancel] using abs_add_le (f x - f x₀) (f x₀ - f y)
            have htri2 : |f x₀ - f y| ≤ |f x₀ - f y₀| + |f y₀ - f y| := by
              simpa [sub_add_sub_cancel] using abs_add_le (f x₀ - f y₀) (f y₀ - f y)
            linarith
        _ ≤ L₀ * ((‖x‖ - R) + (‖y‖ - R)) + 2 * M := by
            rw [abs_sub_comm (f y₀) (f y)]; linarith
        _ ≤ L₀ * (‖x‖ + ‖y‖) + 2 * M := by nlinarith
        _ ≤ L₀ * ((2 / δ₀) * ‖x - y‖) + (2 * M / (R * δ₀)) * ‖x - y‖ := by
            have hM_term : 2 * M ≤ (2 * M / (R * δ₀)) * ‖x - y‖ := by
              rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hR hδ₀)]
              nlinarith
            nlinarith
        _ = L_glob * ‖x - y‖ := by dsimp [L_glob]; ring

end LipschitzCharAtInf

/-! ### Directional Limiting Subdifferential of Distance at Infinity -/

section InfDistDirInfSubdiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Directional limiting subdifferential of Euclidean distance at infinity** for any closed
nonempty set `Ω` and direction `u`. -/
theorem innerDirInfLimitingSubdiff_infDist_eq
    {Ω : Set H} (hne : Ω.Nonempty) (hΩ : IsClosed Ω) (u : H) :
    innerDirInfLimitingSubdiff (fun z ↦ (Metric.infDist z Ω : EReal)) u =
      (innerDirInfNormalCone Ω u ∩ Metric.closedBall 0 1) ∪
        {ξ : H | ∃ (x y : ℕ → H),
          (∀ k, x k ∉ Ω ∧ y k ∈ nearestPts Ω (x k)) ∧
          dirTendstoAtInf x u ∧
          Tendsto (fun k ↦ (Metric.infDist (x k) Ω)⁻¹ • (x k - y k)) atTop (𝓝 ξ)} := by
  ext ξ
  constructor
  · intro hξ
    rw [innerDirInfLimitingSubdiff_eq_limsup_limiting] at hξ
    obtain ⟨x, gs, hgs, hdir, hgs_lim⟩ := hξ
    by_cases hmem : ∀ N : ℕ, ∃ k ≥ N, x k ∈ Ω
    · obtain ⟨ψ, hψ, hmem'⟩ := strictMono_subseq_of_frequently hmem
      have hsplit : ∀ m, gs (ψ m) ∈ innerLimitingNormalCone Ω (x (ψ m)) ∧
          gs (ψ m) ∈ Metric.closedBall (0 : H) 1 := fun m ↦ by
        have hm := hgs (ψ m)
        rwa [innerLimitingSubdiff_infDist_of_mem hne hΩ (hmem' m), mem_inter_iff] at hm
      refine Or.inl ⟨?_, Metric.isClosed_closedBall.mem_of_tendsto
        (hgs_lim.comp hψ.tendsto_atTop) (Eventually.of_forall fun m ↦ (hsplit m).2)⟩
      rw [mem_innerDirInfNormalCone_iff_exists_seq_limiting]
      exact ⟨fun m ↦ x (ψ m), fun m ↦ gs (ψ m), fun m ↦ (hsplit m).1,
        dirTendstoAtInf_subseq hdir hψ.tendsto_atTop, hgs_lim.comp hψ.tendsto_atTop⟩
    · push Not at hmem
      obtain ⟨N, hN⟩ := hmem
      have hnotmem : ∀ m, x (m + N) ∉ Ω := fun m ↦ hN (m + N) (Nat.le_add_left N m)
      have hex_y : ∀ m, ∃ y ∈ nearestPts Ω (x (m + N)),
          gs (m + N) = (Metric.infDist (x (m + N)) Ω)⁻¹ • (x (m + N) - y) := fun m ↦ by
        have hm := hgs (m + N)
        rw [innerLimitingSubdiff_infDist_of_notMem hne hΩ (hnotmem m)] at hm
        obtain ⟨y, hy_mem, hy_eq⟩ := hm
        exact ⟨y, hy_mem, hy_eq.symm⟩
      choose y hy_mem hy_eq using hex_y
      refine Or.inr ⟨fun m ↦ x (m + N), y, fun m ↦ ⟨hnotmem m, hy_mem m⟩,
        dirTendstoAtInf_subseq hdir (tendsto_add_atTop_nat N),
        (hgs_lim.comp (tendsto_add_atTop_nat N)).congr hy_eq⟩
  · rintro (⟨hnorm, hball⟩ | ⟨x, y, hxy, hdir, hlim⟩)
    · rw [mem_innerDirInfNormalCone_iff_exists_seq_limiting] at hnorm
      obtain ⟨x, d, hd_mem, hdir, hd_lim⟩ := hnorm
      let d' : ℕ → H := fun k ↦ (max 1 ‖d k‖)⁻¹ • d k
      have hmax_lim : Tendsto (fun k ↦ max 1 ‖d k‖) atTop (𝓝 1) := by
        have h1 : Tendsto (fun k ↦ max 1 ‖d k‖) atTop (𝓝 (max 1 ‖ξ‖)) :=
          ((continuous_const.max continuous_norm).tendsto ξ).comp hd_lim
        have hξ_norm : ‖ξ‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hball
        rwa [max_eq_left hξ_norm] at h1
      have hd'_lim : Tendsto d' atTop (𝓝 ξ) := by
        simpa using (hmax_lim.inv₀ one_ne_zero).smul hd_lim
      rw [innerDirInfLimitingSubdiff_eq_limsup_limiting]
      refine ⟨x, d', fun k ↦ ?_, hdir, hd'_lim⟩
      have hxk_mem : x k ∈ Ω := by
        obtain ⟨p, _, hp_mem, hp_lim, _, _⟩ :=
          mem_innerLimitingNormalCone_iff_exists_seq.1 (hd_mem k)
        exact hΩ.mem_of_tendsto hp_lim (Eventually.of_forall hp_mem)
      rw [innerLimitingSubdiff_infDist_of_mem hne hΩ hxk_mem, mem_inter_iff]
      refine ⟨smul_mem_innerLimitingNormalCone
        (inv_nonneg.2 (le_trans zero_le_one (le_max_left _ _))) (hd_mem k), ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (le_trans zero_le_one (le_max_left _ _)))]
      exact inv_mul_le_one_of_le₀ (le_max_right _ _) (by positivity)
    · rw [innerDirInfLimitingSubdiff_eq_limsup_limiting]
      refine ⟨x, fun k ↦ (Metric.infDist (x k) Ω)⁻¹ • (x k - y k), fun k ↦ ?_, hdir, hlim⟩
      rw [innerLimitingSubdiff_infDist_of_notMem hne hΩ (hxy k).1]
      exact ⟨y k, (hxy k).2, rfl⟩

/-- **Directional limiting subdifferential of Euclidean distance at infinity** for a bounded
closed nonempty set `Ω`. -/
theorem innerDirInfLimitingSubdiff_infDist_of_isBounded
    {Ω : Set H} (hne : Ω.Nonempty) (hΩ : IsClosed Ω) (hbdd : Bornology.IsBounded Ω)
    {u : H} (hu : ‖u‖ = 1) :
    innerDirInfLimitingSubdiff (fun z ↦ (Metric.infDist z Ω : EReal)) u = {u} := by
  obtain ⟨R, hR_sub⟩ := hbdd.subset_closedBall (0 : H)
  have hlimit_u : ∀ (x y : ℕ → H), (∀ k, y k ∈ nearestPts Ω (x k)) → dirTendstoAtInf x u →
      Tendsto (fun k ↦ (Metric.infDist (x k) Ω)⁻¹ • (x k - y k)) atTop (𝓝 u) := by
    intro x y hy_near hdir
    have hy_bdd : ∀ k, ‖y k‖ ≤ max R 0 := fun k ↦ by
      have h1 : ‖y k‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR_sub (hy_near k).1
      exact h1.trans (le_max_left _ _)
    have hinv_lim : Tendsto (fun k ↦ ‖x k‖⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hdir.1
    have hy_scaled : Tendsto (fun k ↦ ‖x k‖⁻¹ • y k) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2
        (squeeze_zero (g := fun k ↦ ‖x k‖⁻¹ * max R 0) (fun _ ↦ norm_nonneg _) (fun k ↦ by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_left (hy_bdd k) (inv_nonneg.2 (norm_nonneg _)))
          (by simpa [zero_mul] using hinv_lim.mul_const (max R 0)))
    have hdiff_unit : Tendsto (fun k ↦ ‖x k‖⁻¹ • (x k - y k)) atTop (𝓝 u) := by
      have heq : (fun k ↦ ‖x k‖⁻¹ • (x k - y k)) =
          fun k ↦ ‖x k‖⁻¹ • x k - ‖x k‖⁻¹ • y k := by ext k; rw [smul_sub]
      rw [heq]; simpa using hdir.2.sub hy_scaled
    have hratio : Tendsto (fun k ↦ ‖x k‖⁻¹ * ‖x k - y k‖) atTop (𝓝 1) := by
      have h1 : Tendsto (fun k ↦ ‖‖x k‖⁻¹ • (x k - y k)‖) atTop (𝓝 ‖u‖) :=
        (continuous_norm.tendsto u).comp hdiff_unit
      rw [hu] at h1
      refine h1.congr fun k ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
    have hdist_eq : ∀ k, Metric.infDist (x k) Ω = ‖x k - y k‖ := fun k ↦
      (mem_nearestPts_iff_dist_eq_infDist.1 (hy_near k)).2.symm.trans (dist_eq_norm _ _)
    have hev : ∀ᶠ k in atTop,
        (Metric.infDist (x k) Ω)⁻¹ • (x k - y k) =
          (‖x k‖⁻¹ * ‖x k - y k‖)⁻¹ • (‖x k‖⁻¹ • (x k - y k)) := by
      filter_upwards [hdir.1.eventually (eventually_gt_atTop (max R 0 + 1))] with k hk
      have hxk_pos : 0 < ‖x k‖ := lt_of_le_of_lt (by positivity) hk
      have hdiff_pos : 0 < ‖x k - y k‖ := by
        have htri : ‖x k‖ ≤ ‖x k - y k‖ + ‖y k‖ := by simpa using norm_add_le (x k - y k) (y k)
        linarith [hy_bdd k]
      rw [hdist_eq k, smul_smul, mul_inv, inv_inv]; congr 1
      field_simp [hxk_pos.ne', hdiff_pos.ne']
    have hlim_prod : Tendsto (fun k ↦ (‖x k‖⁻¹ * ‖x k - y k‖)⁻¹ • (‖x k‖⁻¹ • (x k - y k)))
        atTop (𝓝 ((1 : ℝ)⁻¹ • u)) :=
      (hratio.inv₀ one_ne_zero).smul hdiff_unit
    rw [inv_one, one_smul] at hlim_prod
    exact hlim_prod.congr' (hev.mono fun _ h ↦ h.symm)
  ext ξ
  constructor
  · intro hξ
    rw [innerDirInfLimitingSubdiff_eq_limsup_limiting] at hξ
    obtain ⟨x, gs, hgs, hdir, hgs_lim⟩ := hξ
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hdir.1.eventually (eventually_gt_atTop (max R 0 + 1)))
    have hnotmem : ∀ m, x (m + N) ∉ Ω := fun m hmem ↦ by
      have h1 : ‖x (m + N)‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR_sub hmem
      have h2 := hN (m + N) (Nat.le_add_left N m)
      linarith [le_max_left R 0]
    have hex_y : ∀ m, ∃ y ∈ nearestPts Ω (x (m + N)),
        gs (m + N) = (Metric.infDist (x (m + N)) Ω)⁻¹ • (x (m + N) - y) := fun m ↦ by
      have hm := hgs (m + N)
      rw [innerLimitingSubdiff_infDist_of_notMem hne hΩ (hnotmem m)] at hm
      obtain ⟨y, hy_mem, hy_eq⟩ := hm
      exact ⟨y, hy_mem, hy_eq.symm⟩
    choose y hy_near hy_eq using hex_y
    have hlim1 : Tendsto (fun m ↦ gs (m + N)) atTop (𝓝 ξ) :=
      hgs_lim.comp (tendsto_add_atTop_nat N)
    have hlim2 : Tendsto (fun m ↦ gs (m + N)) atTop (𝓝 u) :=
      (hlimit_u (fun m ↦ x (m + N)) y hy_near
        (dirTendstoAtInf_subseq hdir (tendsto_add_atTop_nat N))).congr (fun m ↦ (hy_eq m).symm)
    exact mem_singleton_iff.2 (tendsto_nhds_unique hlim1 hlim2)
  · intro hξ
    rw [mem_singleton_iff] at hξ
    rw [hξ]
    have ⟨y₀, hy₀⟩ := hne
    let x : ℕ → H := fun k ↦ ((k : ℝ) + 1) • u + y₀
    have hx_inf : Tendsto (fun k ↦ ‖x k‖) atTop atTop := by
      refine tendsto_atTop_mono (fun k ↦ ?_)
        (tendsto_nat_add_one.atTop_add (tendsto_const_nhds (x := -‖y₀‖)))
      have htri : ‖((k : ℝ) + 1) • u‖ ≤ ‖x k‖ + ‖y₀‖ := by
        simpa [x] using norm_add_le (x k) (-y₀)
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hu, mul_one] at htri
      linarith
    have hx_inv : Tendsto (fun k ↦ ‖x k‖⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hx_inf
    have hx_ratio : Tendsto (fun k ↦ ‖x k‖⁻¹ * ((k : ℝ) + 1)) atTop (𝓝 1) := by
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hx_inf.eventually (eventually_gt_atTop (0 : ℝ)))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa using tendsto_const_nhds.sub (hx_inv.mul_const ‖y₀‖))
        (by simpa using tendsto_const_nhds.add (hx_inv.mul_const ‖y₀‖)) ?_ ?_
      · filter_upwards [eventually_ge_atTop N₀] with k hk
        have hpos : 0 < ‖x k‖ := hN₀ k hk
        have hle : ‖x k‖ ≤ ((k : ℝ) + 1) + ‖y₀‖ := by
          have htri := norm_add_le (((k : ℝ) + 1) • u) y₀
          rw [norm_smul, Real.norm_of_nonneg (by positivity), hu, mul_one] at htri
          exact htri
        have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hpos.le)
        rw [inv_mul_cancel₀ hpos.ne', mul_add] at hmul
        linarith
      · filter_upwards [eventually_ge_atTop N₀] with k hk
        have hpos : 0 < ‖x k‖ := hN₀ k hk
        have hge : ((k : ℝ) + 1) ≤ ‖x k‖ + ‖y₀‖ := by
          have htri : ‖((k : ℝ) + 1) • u‖ ≤ ‖x k‖ + ‖y₀‖ := by
            simpa [x] using norm_add_le (x k) (-y₀)
          rw [norm_smul, Real.norm_of_nonneg (by positivity), hu, mul_one] at htri
          linarith
        have hmul := mul_le_mul_of_nonneg_left hge (inv_nonneg.2 hpos.le)
        rw [mul_add (‖x k‖⁻¹) ‖x k‖ ‖y₀‖, inv_mul_cancel₀ hpos.ne'] at hmul
        linarith
    have hx_dir : dirTendstoAtInf x u := by
      refine ⟨hx_inf, ?_⟩
      have heq : (fun k ↦ ‖x k‖⁻¹ • x k) =
          fun k ↦ (‖x k‖⁻¹ * ((k : ℝ) + 1)) • u + ‖x k‖⁻¹ • y₀ := by
        ext k; dsimp [x]; rw [smul_add, smul_smul]
      rw [heq]; simpa [one_smul, zero_smul] using (hx_ratio.smul_const u).add (hx_inv.smul_const y₀)
    choose y hy_near using fun k : ℕ ↦ nonempty_nearestPts_of_isClosed hne hΩ (x k)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hx_inf.eventually (eventually_gt_atTop (max R 0 + 1)))
    have hnotmem : ∀ m, x (m + N) ∉ Ω := fun m hmem ↦ by
      have h1 : ‖x (m + N)‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR_sub hmem
      have h2 := hN (m + N) (Nat.le_add_left N m)
      linarith [le_max_left R 0]
    rw [innerDirInfLimitingSubdiff_eq_limsup_limiting]
    refine ⟨fun m ↦ x (m + N),
      fun m ↦ (Metric.infDist (x (m + N)) Ω)⁻¹ • (x (m + N) - y (m + N)),
      fun m ↦ ?_, dirTendstoAtInf_subseq hx_dir (tendsto_add_atTop_nat N),
      hlimit_u (fun m ↦ x (m + N)) (fun m ↦ y (m + N)) (fun m ↦ hy_near (m + N))
        (dirTendstoAtInf_subseq hx_dir (tendsto_add_atTop_nat N))⟩
    rw [innerLimitingSubdiff_infDist_of_notMem hne hΩ (hnotmem m)]
    exact ⟨y (m + N), hy_near (m + N), rfl⟩

end InfDistDirInfSubdiff

/-! ### Witness of Directional vs. Global Lipschitzness at Infinity -/

section Witnesses

/-- `f(x₀, x₁) = x₀ + Real.exp x₁` on `EuclideanSpace ℝ (Fin 2)` is lower semicontinuous and
directionally Lipschitz at infinity in direction `(0, -1)`, while failing to be globally Lipschitz
at infinity. -/
theorem exists_nontrivial_isDirLipschitzAtInf :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (u : EuclideanSpace ℝ (Fin 2)),
      ‖u‖ = 1 ∧
      LowerSemicontinuous (fun x ↦ (f x : EReal)) ∧
      IsDirLipschitzAtInf f u ∧
      ¬ IsLipschitzAtInfinity f := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 + Real.exp (x 1)
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
  have hu : ‖u‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, PiLp.norm_sq_eq_of_L2]
    simp [u, Fin.sum_univ_two]
  have hf_cont : Continuous f :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).add
      (Real.continuous_exp.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
  refine ⟨f, u, hu, (continuous_coe_real_ereal.comp hf_cont).lowerSemicontinuous, ?_, ?_⟩
  · refine ⟨2, by norm_num, 1, zero_lt_one, 1 / 2, by norm_num, fun x hx y hy ↦ ?_⟩
    rw [mem_dirInfNhds_of_norm_eq_one_iff hu zero_le_one] at hx hy
    have hcoord_nonpos : ∀ z : EuclideanSpace ℝ (Fin 2),
        1 < ‖z‖ → ‖‖z‖⁻¹ • z - u‖ ≤ 1 / 2 → z 1 ≤ 0 := fun z hz1 hz2 ↦ by
      have hc : |(‖z‖⁻¹ • z - u) 1| ≤ 1 / 2 :=
        (PiLp.norm_apply_le (‖z‖⁻¹ • z - u) 1).trans hz2
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, u, Matrix.cons_val_one,
        Matrix.cons_val_zero] at hc
      have hle : ‖z‖⁻¹ * z 1 ≤ -(1 / 2 : ℝ) := by linarith [(abs_le.1 hc).2]
      have hz_pos : 0 < ‖z‖ := by linarith
      have hmul := mul_le_mul_of_nonneg_left hle hz_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hz_pos.ne', one_mul] at hmul
      linarith
    have hx1 : x 1 ≤ 0 := hcoord_nonpos x hx.1 hx.2
    have hy1 : y 1 ≤ 0 := hcoord_nonpos y hy.1 hy.2
    have hexp_lip : |Real.exp (x 1) - Real.exp (y 1)| ≤ |x 1 - y 1| := by
      have hlip := (convex_Iic (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (f := Real.exp) (f' := Real.exp)
        (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt) (fun t ht ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg (Real.exp_pos t).le,
            NNReal.coe_one]
          exact Real.exp_le_one_iff.2 ht)
      simpa [Real.dist_eq] using hlip.dist_le_mul (x := x 1) hx1 (y := y 1) hy1
    have h0 : |x 0 - y 0| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
    have h1 : |x 1 - y 1| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1
    calc |f x - f y| = |(x 0 - y 0) + (Real.exp (x 1) - Real.exp (y 1))| := by
          dsimp [f]; ring_nf
      _ ≤ |x 0 - y 0| + |Real.exp (x 1) - Real.exp (y 1)| := abs_add_le _ _
      _ ≤ ‖x - y‖ + ‖x - y‖ := by linarith
      _ = 2 * ‖x - y‖ := by ring
  · intro hlip
    obtain ⟨L, hL, R, hR, hlip⟩ := isLipschitzAtInfinity_iff.1 hlip
    let t : ℝ := max (R + 2) (Real.log (L + 2) + 1)
    have ht_R : R + 2 ≤ t := le_max_left _ _
    have ht_log : Real.log (L + 2) + 1 ≤ t := le_max_right _ _
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, t]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, t + 1]
    have hx_norm : ‖x‖ = t := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by linarith : 0 ≤ t), PiLp.norm_sq_eq_of_L2]
      simp [x, Fin.sum_univ_two]
    have hy_norm : ‖y‖ = t + 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by linarith : 0 ≤ t + 1), PiLp.norm_sq_eq_of_L2]
      simp [y, Fin.sum_univ_two]
    have hx_out : R < ‖x‖ := by rw [hx_norm]; linarith
    have hy_out : R < ‖y‖ := by rw [hy_norm]; linarith
    have hxy_norm : ‖y - x‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, PiLp.norm_sq_eq_of_L2]
      simp [x, y, Fin.sum_univ_two]
    have hbound := hlip y x hy_out hx_out
    rw [hxy_norm, mul_one] at hbound
    have hdiff : f y - f x = Real.exp t * (Real.exp 1 - 1) := by
      simp only [f, x, y, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Real.exp_add]
      ring
    have hexp_t : L + 2 ≤ Real.exp t :=
      (Real.exp_log (by linarith : (0 : ℝ) < L + 2)).symm.trans_le
        (Real.exp_le_exp.2 (by linarith))
    have hexp_1 : 1 ≤ Real.exp 1 - 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have hgt : L < f y - f x := by
      rw [hdiff]
      nlinarith [Real.exp_pos t]
    linarith [(abs_le.1 hbound).2]

end Witnesses

end VariationalAnalysis
