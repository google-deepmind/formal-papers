module

public import PaperLib.Analysis.Viscosity.HamiltonJacobi
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient

/-!
# Non-Asymptotic Doubling-of-Variables Comparison Principle for $(\mathcal{P}^0)$

Proves the comparison principle `u₁ ≤ u₂` on `(0, ∞) × E × E` for Cauchy viscosity solutions of
the constrained nonlocal kinetic Hamilton–Jacobi system $(\mathcal{P}^0)$ on any finite-dimensional
real inner product space `E`, via finite-parameter space-time doubling of variables with explicit
quadratic spatial/velocity localization and velocity-switching at the nonlocal obstacle `v = 0`.

## References

* Hélène Hivert, Tino Laidin, *Numerical analysis of the large deviation regime of a kinetic
  equation with a nonlocal Hamilton-Jacobi limit*, arXiv:2509.10323 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient

namespace PDE

universe u

private def doublingPen {E : Type u} [NormedAddCommGroup E]
    (T₁ ν α lam ε : ℝ) (t s : ℝ) (x y : E) : ℝ :=
  ν / (T₁ - t) + ν / (T₁ - s) + α / 2 * (t - s) ^ 2 +
    lam / 2 * ‖x - y‖ ^ 2 + ε * (‖x‖ ^ 2 + ‖y‖ ^ 2)

private def velCutoff {E : Type u} [NormedAddCommGroup E] (R : ℝ) (v : E) : ℝ :=
  max 0 (‖v‖ - R) ^ 2

private def doublingObj {E : Type u} [NormedAddCommGroup E]
    (u₁ u₂ : ℝ → E → E → ℝ) (T₁ ν α lam ε R : ℝ) (t s : ℝ) (x y v : E) : ℝ :=
  u₁ t x v - u₂ s y v - doublingPen T₁ ν α lam ε t s x y - velCutoff R v

private lemma doublingPen_nonneg {E : Type u} [NormedAddCommGroup E]
    {T₁ ν α lam ε t s : ℝ} (hν : 0 ≤ ν) (hα : 0 ≤ α) (hlam : 0 ≤ lam) (hε : 0 ≤ ε)
    (ht : t < T₁) (hs : s < T₁) (x y : E) :
    0 ≤ doublingPen T₁ ν α lam ε t s x y := by
  dsimp only [doublingPen]
  have ht_pos : 0 < T₁ - t := sub_pos.mpr ht
  have hs_pos : 0 < T₁ - s := sub_pos.mpr hs
  positivity

private lemma velCutoff_nonneg {E : Type u} [NormedAddCommGroup E] (R : ℝ) (v : E) :
    0 ≤ velCutoff R v :=
  sq_nonneg _

private lemma velCutoff_eq_zero_of_le {E : Type u} [NormedAddCommGroup E] {R : ℝ} {v : E}
    (hv : ‖v‖ ≤ R) : velCutoff R v = 0 := by
  dsimp only [velCutoff]
  rw [max_eq_left (by linarith)]
  norm_num

private lemma hasDerivAt_barrier_term {T₁ ν t₀ : ℝ} (ht₀ : t₀ < T₁) :
    HasDerivAt (fun t : ℝ ↦ ν / (T₁ - t)) (ν / (T₁ - t₀) ^ 2) t₀ := by
  have hne : T₁ - t₀ ≠ 0 := (sub_pos.mpr ht₀).ne'
  have hsub : HasDerivAt (fun t : ℝ ↦ T₁ - t) (-1) t₀ := (hasDerivAt_id t₀).const_sub T₁
  have hinv : HasDerivAt (fun t : ℝ ↦ (T₁ - t)⁻¹) (-(-1) / (T₁ - t₀) ^ 2) t₀ :=
    hsub.inv hne
  have hmul := hinv.const_mul ν
  have heq_d : ν * (-(-1) / (T₁ - t₀) ^ 2) = ν / (T₁ - t₀) ^ 2 := by ring
  have heq_f : (fun t : ℝ ↦ ν * (T₁ - t)⁻¹) = (fun t : ℝ ↦ ν / (T₁ - t)) := by
    ext t
    ring
  rw [heq_d, heq_f] at hmul
  exact hmul

private lemma hasDerivAt_quad_left (α s₀ t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ α / 2 * (t - s₀) ^ 2) (α * (t₀ - s₀)) t₀ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t - s₀) 1 t₀ := (hasDerivAt_id t₀).sub_const s₀
  have h2 := (h1.pow 2).const_mul (α / 2)
  have hd : α / 2 * ((2 : ℕ) * (t₀ - s₀) ^ (2 - 1) * 1) = α * (t₀ - s₀) := by
    norm_num
    ring
  exact hd ▸ h2

private lemma hasDerivAt_quad_right (α t₀ s₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ α / 2 * (t₀ - s) ^ 2) (-(α * (t₀ - s₀))) s₀ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ t₀ - s) (-1) s₀ := (hasDerivAt_id s₀).const_sub t₀
  have h2 := (h1.pow 2).const_mul (α / 2)
  have hd : α / 2 * ((2 : ℕ) * (t₀ - s₀) ^ (2 - 1) * (-1)) = -(α * (t₀ - s₀)) := by
    norm_num
    ring
  exact hd ▸ h2

private lemma contDiffAt_doublingPen_left {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T₁ : ℝ} (ν α lam ε s₀ : ℝ) (y₀ : E) {t₀ : ℝ} (ht₀ : t₀ < T₁) (x₀ : E) :
    ContDiffAt ℝ 1 (fun q : ℝ × E ↦ doublingPen T₁ ν α lam ε q.1 s₀ q.2 y₀) (t₀, x₀) := by
  dsimp only [doublingPen]
  have hne : T₁ - t₀ ≠ 0 := (sub_pos.mpr ht₀).ne'
  have hc_bar : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ ν / (T₁ - q.1)) (t₀, x₀) :=
    contDiffAt_const.div (contDiffAt_const.sub contDiffAt_fst) hne
  have hc_qt : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ α / 2 * (q.1 - s₀) ^ 2) (t₀, x₀) :=
    contDiffAt_const.mul ((contDiffAt_fst.sub contDiffAt_const).pow 2)
  have hc_qx : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ lam / 2 * ‖q.2 - y₀‖ ^ 2) (t₀, x₀) :=
    contDiffAt_const.mul
      (((contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const)).contDiffAt.of_le le_top)
  have hc_ex : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ ε * (‖q.2‖ ^ 2 + ‖y₀‖ ^ 2)) (t₀, x₀) :=
    contDiffAt_const.mul
      ((((contDiff_norm_sq ℝ).comp contDiff_snd).contDiffAt.of_le le_top).add contDiffAt_const)
  exact (((hc_bar.add contDiffAt_const).add hc_qt).add hc_qx).add hc_ex

private lemma contDiffAt_doublingPen_right {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T₁ : ℝ} (ν α lam ε t₀ : ℝ) (x₀ : E) {s₀ : ℝ} (hs₀ : s₀ < T₁) (y₀ : E) :
    ContDiffAt ℝ 1 (fun q : ℝ × E ↦ doublingPen T₁ ν α lam ε t₀ q.1 x₀ q.2) (s₀, y₀) := by
  have heq : (fun q : ℝ × E ↦ doublingPen T₁ ν α lam ε t₀ q.1 x₀ q.2) =
      fun q : ℝ × E ↦
        ν / (T₁ - t₀) + ν / (T₁ - q.1) + α / 2 * (t₀ - q.1) ^ 2 +
          lam / 2 * ‖q.2 - x₀‖ ^ 2 + ε * (‖x₀‖ ^ 2 + ‖q.2‖ ^ 2) := by
    ext q
    dsimp only [doublingPen]
    rw [norm_sub_rev]
  rw [heq]
  have hne : T₁ - s₀ ≠ 0 := (sub_pos.mpr hs₀).ne'
  have hc_bar : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ ν / (T₁ - q.1)) (s₀, y₀) :=
    contDiffAt_const.div (contDiffAt_const.sub contDiffAt_fst) hne
  have hc_qs : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ α / 2 * (t₀ - q.1) ^ 2) (s₀, y₀) :=
    contDiffAt_const.mul ((contDiffAt_const.sub contDiffAt_fst).pow 2)
  have hc_qy : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ lam / 2 * ‖q.2 - x₀‖ ^ 2) (s₀, y₀) :=
    contDiffAt_const.mul
      (((contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const)).contDiffAt.of_le le_top)
  have hc_ey : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ ε * (‖x₀‖ ^ 2 + ‖q.2‖ ^ 2)) (s₀, y₀) :=
    contDiffAt_const.mul
      (contDiffAt_const.add (((contDiff_norm_sq ℝ).comp contDiff_snd).contDiffAt.of_le le_top))
  exact (((contDiffAt_const.add hc_bar).add hc_qs).add hc_qy).add hc_ey

private lemma hasGradientAt_spatial_left {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (lam ε : ℝ) (x₀ y₀ : E) (c : ℝ) :
    HasGradientAt
      (fun x : E ↦ c + lam / 2 * ‖x - y₀‖ ^ 2 + ε * (‖x‖ ^ 2 + ‖y₀‖ ^ 2))
      (lam • (x₀ - y₀) + (2 * ε) • x₀) x₀ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf1 : HasFDerivAt (fun x : E ↦ lam / 2 * ‖x - y₀‖ ^ 2)
      (toDual ℝ E (lam • (x₀ - y₀))) x₀ := by
    have hb := (hasGradientAt_iff_hasFDerivAt.mp
      (TauCeti.hasGradientAt_norm_sq_sub y₀ x₀)).const_mul (lam / 2)
    refine hb.congr_fderiv ?_
    ext z
    simp only [toDual_apply_apply, smul_apply, smul_eq_mul, real_inner_smul_left]
    ring
  have hf2 : HasFDerivAt (fun x : E ↦ ε * (‖x‖ ^ 2 + ‖y₀‖ ^ 2))
      (toDual ℝ E ((2 * ε) • x₀)) x₀ := by
    have hb := hasGradientAt_iff_hasFDerivAt.mp
      (TauCeti.hasGradientAt_mul_norm_sq_add (2 * ε) (ε * ‖y₀‖ ^ 2) x₀)
    refine hb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    ring
  have hf12 := (hf1.const_add c).add hf2
  refine hf12.congr_fderiv ?_
  rw [map_add]

private lemma doubling_mem_box {E : Type u} [NormedAddCommGroup E]
    {φ₀ : E → E → ℝ} {u₁ u₂ : ℝ → E → E → ℝ}
    {M θ T₁ ν R R₁ ε X_ε ρ lam δ₁ δ₂ δ₀ T_hi α : ℝ}
    (hM : 1 ≤ M) (hθ_pos : 0 < θ) (hν_pos : 0 < ν) (hε_pos : 0 < ε)
    (hρ_pos : 0 < ρ) (hδ₀_pos : 0 < δ₀)
    (hR₁_def : R₁ = R + Real.sqrt (2 * M) + 1)
    (hX_ge : Real.sqrt (2 * M / ε) ≤ X_ε)
    (hlam_def : lam = (4 * M + 2) / ρ ^ 2)
    (hα_def : α = (4 * M + 2) / δ₀ ^ 2)
    (hδ₀_δ₁ : 2 * δ₀ ≤ δ₁) (hδ₀_δ₂ : 2 * δ₀ ≤ δ₂)
    (hT_hi_ge : T₁ - ν / (2 * M + 1) ≤ T_hi)
    (hdiff_2M : ∀ {t s : ℝ}, 0 < t → 0 < s → ∀ x y v : E, u₁ t x v - u₂ s y v ≤ 2 * M)
    (hρ_uc : ∀ p ∈ Metric.closedBall (0 : E) X_ε ×ˢ Metric.closedBall (0 : E) R₁,
      ∀ q ∈ Metric.closedBall (0 : E) X_ε ×ˢ Metric.closedBall (0 : E) R₁,
      dist p q < ρ → dist (Function.uncurry φ₀ p) (Function.uncurry φ₀ q) < θ / 3)
    (hδ₁ : ∀ t ∈ Set.Ioo 0 δ₁,
      ∀ p ∈ Metric.closedBall (0 : E) X_ε ×ˢ Metric.closedBall (0 : E) R₁,
      |u₁ t p.1 p.2 - φ₀ p.1 p.2| < θ / 3)
    (hδ₂ : ∀ s ∈ Set.Ioo 0 δ₂,
      ∀ p ∈ Metric.closedBall (0 : E) X_ε ×ˢ Metric.closedBall (0 : E) R₁,
      |u₂ s p.1 p.2 - φ₀ p.1 p.2| < θ / 3)
    {t s : ℝ} {x y v : E}
    (ht : t ∈ Set.Ioo 0 T₁) (hs : s ∈ Set.Ioo 0 T₁)
    (hΦ_gt : θ < doublingObj u₁ u₂ T₁ ν α lam ε R t s x y v) :
    t ∈ Set.Icc δ₀ T_hi ∧ s ∈ Set.Icc δ₀ T_hi ∧
      x ∈ Metric.closedBall (0 : E) X_ε ∧ y ∈ Metric.closedBall (0 : E) X_ε ∧
      v ∈ Metric.closedBall (0 : E) R₁ ∧
      ε * ‖x‖ ^ 2 ≤ 2 * M ∧ ε * ‖y‖ ^ 2 ≤ 2 * M := by
  have hlam_pos : 0 < lam := by
    rw [hlam_def]
    exact div_pos (by positivity) (sq_pos_of_pos hρ_pos)
  have hα_pos : 0 < α := by
    rw [hα_def]
    exact div_pos (by positivity) (sq_pos_of_pos hδ₀_pos)
  have hub_diff : u₁ t x v - u₂ s y v ≤ 2 * M := hdiff_2M ht.1 hs.1 x y v
  have hpen_nn := doublingPen_nonneg hν_pos.le hα_pos.le hlam_pos.le hε_pos.le ht.2 hs.2 x y
  have hd_vel : 0 ≤ velCutoff R v := velCutoff_nonneg R v
  have hpen_sum_lt : doublingPen T₁ ν α lam ε t s x y + velCutoff R v < 2 * M := by
    rw [doublingObj] at hΦ_gt
    linarith
  have ht_pos_sub : 0 < T₁ - t := sub_pos.mpr ht.2
  have hs_pos_sub : 0 < T₁ - s := sub_pos.mpr hs.2
  have hd_bar_t : 0 ≤ ν / (T₁ - t) := div_nonneg hν_pos.le ht_pos_sub.le
  have hd_bar_s : 0 ≤ ν / (T₁ - s) := div_nonneg hν_pos.le hs_pos_sub.le
  have hd_qt : 0 ≤ α / 2 * (t - s) ^ 2 := by positivity
  have hd_qx : 0 ≤ lam / 2 * ‖x - y‖ ^ 2 := by positivity
  have hd_ex : 0 ≤ ε * ‖x‖ ^ 2 := by positivity
  have hd_ey : 0 ≤ ε * ‖y‖ ^ 2 := by positivity
  have hpen_exp : doublingPen T₁ ν α lam ε t s x y =
      ν / (T₁ - t) + ν / (T₁ - s) + α / 2 * (t - s) ^ 2 +
        lam / 2 * ‖x - y‖ ^ 2 + ε * ‖x‖ ^ 2 + ε * ‖y‖ ^ 2 := by
    dsimp only [doublingPen]
    ring
  rw [hpen_exp] at hpen_sum_lt
  have hex_le : ε * ‖x‖ ^ 2 ≤ 2 * M := by linarith
  have hey_le : ε * ‖y‖ ^ 2 ≤ 2 * M := by linarith
  have hx_ball : x ∈ Metric.closedBall (0 : E) X_ε := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ 2 * M / ε := (le_div_iff₀ hε_pos).mpr (by linarith)
    have hle_s : ‖x‖ ≤ Real.sqrt (2 * M / ε) := by
      rw [← Real.sqrt_sq (norm_nonneg x)]
      exact Real.sqrt_le_sqrt hsq
    exact hle_s.trans hX_ge
  have hy_ball : y ∈ Metric.closedBall (0 : E) X_ε := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖y‖ ^ 2 ≤ 2 * M / ε := (le_div_iff₀ hε_pos).mpr (by linarith)
    have hle_s : ‖y‖ ≤ Real.sqrt (2 * M / ε) := by
      rw [← Real.sqrt_sq (norm_nonneg y)]
      exact Real.sqrt_le_sqrt hsq
    exact hle_s.trans hX_ge
  have hv_ball : v ∈ Metric.closedBall (0 : E) R₁ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hv_gt
    have hv_lt : R₁ < ‖v‖ := not_le.mp hv_gt
    have hsub_ge : Real.sqrt (2 * M) + 1 ≤ max 0 (‖v‖ - R) :=
      (by linarith : Real.sqrt (2 * M) + 1 ≤ ‖v‖ - R).trans (le_max_right 0 (‖v‖ - R))
    have hvel_ge : (Real.sqrt (2 * M) + 1) ^ 2 ≤ velCutoff R v :=
      pow_le_pow_left₀ (by positivity) hsub_ge 2
    have hsq_2M : 2 * M + 1 ≤ (Real.sqrt (2 * M) + 1) ^ 2 := by
      calc
        2 * M + 1 ≤ 2 * M + 2 * Real.sqrt (2 * M) + 1 :=
          by linarith [Real.sqrt_nonneg (2 * M)]
        _ = Real.sqrt (2 * M) ^ 2 + 2 * Real.sqrt (2 * M) + 1 := by
          rw [Real.sq_sqrt (by positivity)]
        _ = (Real.sqrt (2 * M) + 1) ^ 2 := by ring
    linarith
  have ht_hi : t ≤ T_hi := by
    have hbar_lt : ν / (T₁ - t) < 2 * M + 1 := by linarith
    have hdiv_lt : ν / (2 * M + 1) < T₁ - t := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * M + 1)]
      have hm := (div_lt_iff₀ ht_pos_sub).mp hbar_lt
      linarith
    exact (by linarith : t ≤ T₁ - ν / (2 * M + 1)).trans hT_hi_ge
  have hs_hi : s ≤ T_hi := by
    have hbar_lt : ν / (T₁ - s) < 2 * M + 1 := by linarith
    have hdiv_lt : ν / (2 * M + 1) < T₁ - s := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * M + 1)]
      have hm := (div_lt_iff₀ hs_pos_sub).mp hbar_lt
      linarith
    exact (by linarith : s ≤ T₁ - ν / (2 * M + 1)).trans hT_hi_ge
  have hxy_lt_ρ : ‖x - y‖ < ρ := by
    by_contra hxy_ge
    have hge : ρ ≤ ‖x - y‖ := not_lt.mp hxy_ge
    have hsq : ρ ^ 2 ≤ ‖x - y‖ ^ 2 := pow_le_pow_left₀ hρ_pos.le hge 2
    have hq_ge : 2 * M + 1 ≤ lam / 2 * ‖x - y‖ ^ 2 := by
      calc
        2 * M + 1 = lam / 2 * ρ ^ 2 := by
          rw [hlam_def]
          field_simp [hρ_pos.ne']
          ring
        _ ≤ lam / 2 * ‖x - y‖ ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith
  have hts_lt_δ₀ : |t - s| < δ₀ := by
    by_contra hts_ge
    have hge : δ₀ ≤ |t - s| := not_lt.mp hts_ge
    have hsq : δ₀ ^ 2 ≤ (t - s) ^ 2 := by
      have h1 := pow_le_pow_left₀ hδ₀_pos.le hge 2
      rwa [sq_abs] at h1
    have hq_ge : 2 * M + 1 ≤ α / 2 * (t - s) ^ 2 := by
      calc
        2 * M + 1 = α / 2 * δ₀ ^ 2 := by
          rw [hα_def]
          field_simp [hδ₀_pos.ne']
          ring
        _ ≤ α / 2 * (t - s) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith
  have hδ₀_le_ts : δ₀ ≤ t ∧ δ₀ ≤ s := by
    by_contra hnot_both
    have hlt_2δ₀ : t < 2 * δ₀ ∧ s < 2 * δ₀ := by
      have habs := abs_lt.mp hts_lt_δ₀
      by_cases ht_lt : t < δ₀
      · exact ⟨by linarith, by linarith⟩
      · have hs_lt : s < δ₀ := by
          by_contra hs_ge
          exact hnot_both ⟨not_lt.mp ht_lt, not_lt.mp hs_ge⟩
        exact ⟨by linarith, by linarith⟩
    have ht_δ₁ : t ∈ Set.Ioo 0 δ₁ := ⟨ht.1, hlt_2δ₀.1.trans_le hδ₀_δ₁⟩
    have hs_δ₂ : s ∈ Set.Ioo 0 δ₂ := ⟨hs.1, hlt_2δ₀.2.trans_le hδ₀_δ₂⟩
    have hi1 := hδ₁ t ht_δ₁ (x, v) ⟨hx_ball, hv_ball⟩
    have hi2 := hδ₂ s hs_δ₂ (y, v) ⟨hy_ball, hv_ball⟩
    have hd_xy : dist (x, v) (y, v) < ρ := by
      rw [Prod.dist_eq, dist_self, dist_eq_norm]
      exact max_lt hxy_lt_ρ hρ_pos
    have hi0 := hρ_uc (x, v) ⟨hx_ball, hv_ball⟩ (y, v) ⟨hy_ball, hv_ball⟩ hd_xy
    rw [Real.dist_eq] at hi0
    dsimp only [Function.uncurry] at hi0
    have hdiff_lt_θ : u₁ t x v - u₂ s y v < θ := by
      linarith [(abs_lt.mp hi1).2, (abs_lt.mp hi0).2, (abs_lt.mp hi2).1]
    rw [doublingObj] at hΦ_gt
    linarith [hpen_nn, hd_vel]
  exact ⟨⟨hδ₀_le_ts.1, ht_hi⟩, ⟨hδ₀_le_ts.2, hs_hi⟩, hx_ball, hy_ball, hv_ball, hex_le, hey_le⟩

private lemma doubling_transport_contra {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {u₁ u₂ : ℝ → E → E → ℝ} {M T₁ ν α lam ε R R₁ : ℝ}
    (_hM : 1 ≤ M) (hT₁_pos : 0 < T₁) (hν_pos : 0 < ν) (hε_pos : 0 < ε) (hR₁_pos : 0 < R₁)
    (hε_cs : 8 * M * R₁ ^ 2 * ε ≤ (ν / (2 * T₁ ^ 2)) ^ 2)
    (hu₁_trans : ∀ (v : E) (t₀ : ℝ) (x₀ : E) (ψ : ℝ → E → ℝ),
      ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀) →
      TauCeti.PDE.TouchesEvoFromAboveOn (Set.Ioi 0) Set.univ (fun t x ↦ u₁ t x v) ψ t₀ x₀ →
      deriv (fun t ↦ ψ t x₀) t₀ + ⟪v, gradient (ψ t₀) x₀⟫_ℝ - 1 ≤ 0)
    (hu₂_trans : ∀ (v : E) (s₀ : ℝ) (y₀ : E) (ψ : ℝ → E → ℝ),
      ContDiffAt ℝ 1 (Function.uncurry ψ) (s₀, y₀) →
      TauCeti.PDE.TouchesEvoFromBelowOn (Set.Ioi 0) Set.univ (fun s y ↦ u₂ s y v) ψ s₀ y₀ →
      0 ≤ max (deriv (fun s ↦ ψ s y₀) s₀ + ⟪v, gradient (ψ s₀) y₀⟫_ℝ - 1)
        (u₂ s₀ y₀ v - u₂ s₀ y₀ 0 - ‖v‖ ^ 2 / 2))
    {tb sb : ℝ} {xb yb vb : E}
    (htb : tb ∈ Set.Ioo 0 T₁) (hsb : sb ∈ Set.Ioo 0 T₁)
    (hvb_R₁ : ‖vb‖ ≤ R₁) (hex_bar : ε * ‖xb‖ ^ 2 ≤ 2 * M) (hey_bar : ε * ‖yb‖ ^ 2 ≤ 2 * M)
    (hmax_vb : ∀ {t s : ℝ} {x y : E},
      t ∈ Set.Ioo 0 T₁ → s ∈ Set.Ioo 0 T₁ →
      doublingObj u₁ u₂ T₁ ν α lam ε R t s x y vb ≤
        doublingObj u₁ u₂ T₁ ν α lam ε R tb sb xb yb vb)
    (hvb_obs_neg : u₂ sb yb vb - u₂ sb yb 0 - ‖vb‖ ^ 2 / 2 < 0) :
    False := by
  let ψ₁ : ℝ → E → ℝ := fun t x ↦
    u₁ tb xb vb + doublingPen T₁ ν α lam ε t sb x yb - doublingPen T₁ ν α lam ε tb sb xb yb
  have hψ₁_cd : ContDiffAt ℝ 1 (Function.uncurry ψ₁) (tb, xb) := by
    change ContDiffAt ℝ 1
      (fun q : ℝ × E ↦ u₁ tb xb vb + doublingPen T₁ ν α lam ε q.1 sb q.2 yb -
        doublingPen T₁ ν α lam ε tb sb xb yb) (tb, xb)
    exact (contDiffAt_const.add (contDiffAt_doublingPen_left ν α lam ε sb yb htb.2 xb)).sub
      contDiffAt_const
  have hψ₁_touch : TauCeti.PDE.TouchesEvoFromAboveOn (Set.Ioi 0) Set.univ
      (fun t x ↦ u₁ t x vb) ψ₁ tb xb := by
    rw [TauCeti.PDE.touchesEvoFromAboveOn_iff]
    refine ⟨htb.1, Set.mem_univ xb, ?_, ?_⟩
    · dsimp only [ψ₁]
      ring
    have hopen : IsOpen (Set.Ioo (0 : ℝ) T₁ ×ˢ (Set.univ : Set E)) :=
      isOpen_Ioo.prod isOpen_univ
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [hopen.mem_nhds ⟨htb, Set.mem_univ xb⟩] with q hq
    have hle := hmax_vb (x := q.2) (y := yb) hq.1 hsb
    dsimp only [doublingObj, ψ₁] at hle ⊢
    linarith
  have hd_ψ₁ : deriv (fun t ↦ ψ₁ t xb) tb = ν / (T₁ - tb) ^ 2 + α * (tb - sb) := by
    have hd1 := (hasDerivAt_barrier_term (ν := ν) htb.2).add (hasDerivAt_quad_left α sb tb)
    let c_const := ν / (T₁ - sb) + lam / 2 * ‖xb - yb‖ ^ 2 + ε * (‖xb‖ ^ 2 + ‖yb‖ ^ 2) +
      u₁ tb xb vb - doublingPen T₁ ν α lam ε tb sb xb yb
    have hd2 := hd1.add_const c_const
    have hd3 : HasDerivAt (fun t ↦ ψ₁ t xb) (ν / (T₁ - tb) ^ 2 + α * (tb - sb)) tb := by
      refine hd2.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
      simp only [ψ₁, doublingPen, c_const, Pi.add_apply]
      ring
    exact hd3.deriv
  have hg_ψ₁ : gradient (ψ₁ tb) xb = lam • (xb - yb) + (2 * ε) • xb := by
    let c_x := u₁ tb xb vb + ν / (T₁ - tb) + ν / (T₁ - sb) + α / 2 * (tb - sb) ^ 2 -
      doublingPen T₁ ν α lam ε tb sb xb yb
    have hg := hasGradientAt_spatial_left lam ε xb yb c_x
    have heq_x : (fun x : E ↦ c_x + lam / 2 * ‖x - yb‖ ^ 2 + ε * (‖x‖ ^ 2 + ‖yb‖ ^ 2)) =
        ψ₁ tb := by
      ext x
      dsimp only [ψ₁, doublingPen, c_x]
      ring
    rw [heq_x] at hg
    exact hg.gradient
  have hineq₁ := hu₁_trans vb tb xb ψ₁ hψ₁_cd hψ₁_touch
  rw [hd_ψ₁, hg_ψ₁] at hineq₁
  let ψ₂ : ℝ → E → ℝ := fun s y ↦
    u₂ sb yb vb - doublingPen T₁ ν α lam ε tb s xb y + doublingPen T₁ ν α lam ε tb sb xb yb
  have hψ₂_cd : ContDiffAt ℝ 1 (Function.uncurry ψ₂) (sb, yb) := by
    change ContDiffAt ℝ 1
      (fun q : ℝ × E ↦ u₂ sb yb vb - doublingPen T₁ ν α lam ε tb q.1 xb q.2 +
        doublingPen T₁ ν α lam ε tb sb xb yb) (sb, yb)
    exact (contDiffAt_const.sub (contDiffAt_doublingPen_right ν α lam ε tb xb hsb.2 yb)).add
      contDiffAt_const
  have hψ₂_touch : TauCeti.PDE.TouchesEvoFromBelowOn (Set.Ioi 0) Set.univ
      (fun s y ↦ u₂ s y vb) ψ₂ sb yb := by
    rw [TauCeti.PDE.touchesEvoFromBelowOn_iff]
    refine ⟨hsb.1, Set.mem_univ yb, ?_, ?_⟩
    · dsimp only [ψ₂]
      ring
    have hopen : IsOpen (Set.Ioo (0 : ℝ) T₁ ×ˢ (Set.univ : Set E)) :=
      isOpen_Ioo.prod isOpen_univ
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [hopen.mem_nhds ⟨hsb, Set.mem_univ yb⟩] with q hq
    have hle := hmax_vb (x := xb) (y := q.2) htb hq.1
    dsimp only [doublingObj, ψ₂] at hle ⊢
    linarith
  have hd_ψ₂ : deriv (fun s ↦ ψ₂ s yb) sb = -(ν / (T₁ - sb) ^ 2) + α * (tb - sb) := by
    have hd1 := ((hasDerivAt_barrier_term (ν := ν) hsb.2).add
      (hasDerivAt_quad_right α tb sb)).neg
    let c_s := u₂ sb yb vb -
      (ν / (T₁ - tb) + lam / 2 * ‖xb - yb‖ ^ 2 + ε * (‖xb‖ ^ 2 + ‖yb‖ ^ 2)) +
      doublingPen T₁ ν α lam ε tb sb xb yb
    have hd2 := hd1.const_add c_s
    have hd3 : HasDerivAt (fun s ↦ ψ₂ s yb) (-(ν / (T₁ - sb) ^ 2 + -(α * (tb - sb)))) sb := by
      refine hd2.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
      simp only [ψ₂, doublingPen, c_s, Pi.add_apply, Pi.neg_apply]
      ring
    rw [hd3.deriv]
    ring
  have hg_ψ₂ : gradient (ψ₂ sb) yb = lam • (xb - yb) - (2 * ε) • yb := by
    let c_y := (ν / (T₁ - tb) + ν / (T₁ - sb) + α / 2 * (tb - sb) ^ 2) - u₂ sb yb vb -
      doublingPen T₁ ν α lam ε tb sb xb yb
    have hg := hasGradientAt_spatial_left lam ε yb xb c_y
    have heq_y : (fun y : E ↦ -(c_y + lam / 2 * ‖y - xb‖ ^ 2 + ε * (‖y‖ ^ 2 + ‖xb‖ ^ 2))) =
        ψ₂ sb := by
      ext y
      rw [norm_sub_rev y xb]
      dsimp only [ψ₂, doublingPen, c_y]
      ring
    have hg_neg : gradient (ψ₂ sb) yb = -(lam • (yb - xb) + (2 * ε) • yb) := by
      rw [← heq_y]
      change gradient
        (-(fun y : E ↦ c_y + lam / 2 * ‖y - xb‖ ^ 2 + ε * (‖y‖ ^ 2 + ‖xb‖ ^ 2))) yb = _
      rw [TauCeti.gradient_neg, hg.gradient]
    rw [hg_neg]
    module
  have hmax₂ := hu₂_trans vb sb yb ψ₂ hψ₂_cd hψ₂_touch
  have hineq₂ : 0 ≤ deriv (fun s ↦ ψ₂ s yb) sb + ⟪vb, gradient (ψ₂ sb) yb⟫_ℝ - 1 := by
    rcases le_max_iff.mp hmax₂ with htr | hobs
    · exact htr
    · linarith
  rw [hd_ψ₂, hg_ψ₂] at hineq₂
  have hcomb : ν / (T₁ - tb) ^ 2 + ν / (T₁ - sb) ^ 2 +
      (⟪vb, (2 * ε) • xb⟫_ℝ + ⟪vb, (2 * ε) • yb⟫_ℝ) ≤ 0 := by
    rw [inner_add_right] at hineq₁
    rw [inner_sub_right] at hineq₂
    linarith
  have hbar_gt_t : ν / T₁ ^ 2 < ν / (T₁ - tb) ^ 2 := by
    have ht_sub_pos : 0 < T₁ - tb := sub_pos.mpr htb.2
    have hsq_lt : (T₁ - tb) ^ 2 < T₁ ^ 2 :=
      pow_lt_pow_left₀ (by linarith [htb.1]) ht_sub_pos.le (by decide)
    exact div_lt_div_of_pos_left hν_pos (sq_pos_of_pos ht_sub_pos) hsq_lt
  have hbar_gt_s : ν / T₁ ^ 2 < ν / (T₁ - sb) ^ 2 := by
    have hs_sub_pos : 0 < T₁ - sb := sub_pos.mpr hsb.2
    have hsq_lt : (T₁ - sb) ^ 2 < T₁ ^ 2 :=
      pow_lt_pow_left₀ (by linarith [hsb.1]) hs_sub_pos.le (by decide)
    exact div_lt_div_of_pos_left hν_pos (sq_pos_of_pos hs_sub_pos) hsq_lt
  have hcs_bound : ∀ z : E, ε * ‖z‖ ^ 2 ≤ 2 * M → -(ν / (2 * T₁ ^ 2)) ≤ ⟪vb, (2 * ε) • z⟫_ℝ := by
    intro z hz
    have hnorm_in : -‖vb‖ * ‖(2 * ε) • z‖ ≤ ⟪vb, (2 * ε) • z⟫_ℝ := by
      have habs := abs_real_inner_le_norm vb ((2 * ε) • z)
      linarith [(abs_le.mp habs).1]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * ε)] at hnorm_in
    have hprod_le : ‖vb‖ * (2 * ε * ‖z‖) ≤ 2 * R₁ * (ε * ‖z‖) := by
      have h1 : ‖vb‖ * (2 * ε * ‖z‖) = (2 * ε * ‖z‖) * ‖vb‖ := by ring
      have h2 : 2 * R₁ * (ε * ‖z‖) = (2 * ε * ‖z‖) * R₁ := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left hvb_R₁ (by positivity)
    have hsq_le : (2 * R₁ * (ε * ‖z‖)) ^ 2 ≤ (ν / (2 * T₁ ^ 2)) ^ 2 := by
      calc
        (2 * R₁ * (ε * ‖z‖)) ^ 2 = 4 * R₁ ^ 2 * ε * (ε * ‖z‖ ^ 2) := by ring
        _ ≤ 4 * R₁ ^ 2 * ε * (2 * M) :=
            mul_le_mul_of_nonneg_left hz (by positivity)
        _ = 8 * M * R₁ ^ 2 * ε := by ring
        _ ≤ (ν / (2 * T₁ ^ 2)) ^ 2 := hε_cs
    have hle_half : 2 * R₁ * (ε * ‖z‖) ≤ ν / (2 * T₁ ^ 2) := by
      have h1 := Real.sqrt_le_sqrt hsq_le
      rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h1
      exact h1
    linarith
  have hbx := hcs_bound xb hex_bar
  have hby := hcs_bound yb hey_bar
  have hhalf_eq : ν / (2 * T₁ ^ 2) = (ν / T₁ ^ 2) / 2 := by ring
  rw [hhalf_eq] at hbx hby
  have hνT_pos : 0 < ν / T₁ ^ 2 := div_pos hν_pos (sq_pos_of_pos hT₁_pos)
  linarith

private lemma doubling_min_contra {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u₁ u₂ : ℝ → E → E → ℝ} {T₁ ν α lam ε R : ℝ}
    (hν_pos : 0 < ν)
    (hu₁_min : ∀ (x₀ : E) (t₀ : ℝ) (χ : ℝ → ℝ),
      ContDiffAt ℝ 1 χ t₀ →
      TauCeti.PDE.TouchesFromAboveOn (Set.Ioi 0) (fun t ↦ u₁ t x₀ 0) χ t₀ →
      deriv χ t₀ ≤ 0)
    (hu₂_min : ∀ (y₀ : E) (s₀ : ℝ),
      (∀ w : E, u₂ s₀ y₀ w = u₂ s₀ y₀ 0 ↔ w = 0) →
      ∀ (χ : ℝ → ℝ), ContDiffAt ℝ 1 χ s₀ →
        TauCeti.PDE.TouchesFromBelowOn (Set.Ioi 0) (fun s ↦ u₂ s y₀ 0) χ s₀ →
        0 ≤ deriv χ s₀)
    {tb sb : ℝ} {xb yb : E}
    (htb : tb ∈ Set.Ioo 0 T₁) (hsb : sb ∈ Set.Ioo 0 T₁)
    (hmax_0 : ∀ {t s : ℝ},
      t ∈ Set.Ioo 0 T₁ → s ∈ Set.Ioo 0 T₁ →
      doublingObj u₁ u₂ T₁ ν α lam ε R t s xb yb 0 ≤
        doublingObj u₁ u₂ T₁ ν α lam ε R tb sb xb yb 0)
    (huniq : ∀ w : E, u₂ sb yb w = u₂ sb yb 0 ↔ w = 0) :
    False := by
  let χ₁ : ℝ → ℝ := fun t ↦
    u₁ tb xb 0 + doublingPen T₁ ν α lam ε t sb xb yb - doublingPen T₁ ν α lam ε tb sb xb yb
  have hχ₁_cd : ContDiffAt ℝ 1 χ₁ tb := by
    have hc_l : ContDiffAt ℝ 1 (fun t : ℝ ↦ (t, xb)) tb :=
      contDiffAt_id.prodMk contDiffAt_const
    have hc_p := (contDiffAt_doublingPen_left ν α lam ε sb yb htb.2 xb).comp tb hc_l
    exact (contDiffAt_const.add hc_p).sub contDiffAt_const
  have hχ₁_touch : TauCeti.PDE.TouchesFromAboveOn (Set.Ioi 0) (fun t ↦ u₁ t xb 0) χ₁ tb := by
    rw [TauCeti.PDE.touchesFromAboveOn_iff]
    refine ⟨htb.1, ?_, ?_⟩
    · dsimp only [χ₁]
      ring
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [isOpen_Ioo.mem_nhds htb] with t ht
    have hle := hmax_0 ht hsb
    dsimp only [doublingObj, χ₁] at hle ⊢
    linarith
  have hd_χ₁ : deriv χ₁ tb = ν / (T₁ - tb) ^ 2 + α * (tb - sb) := by
    have hd1 := (hasDerivAt_barrier_term (ν := ν) htb.2).add (hasDerivAt_quad_left α sb tb)
    let c1 := ν / (T₁ - sb) + lam / 2 * ‖xb - yb‖ ^ 2 + ε * (‖xb‖ ^ 2 + ‖yb‖ ^ 2) +
      u₁ tb xb 0 - doublingPen T₁ ν α lam ε tb sb xb yb
    have hd2 := hd1.add_const c1
    have hd3 : HasDerivAt χ₁ (ν / (T₁ - tb) ^ 2 + α * (tb - sb)) tb := by
      refine hd2.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
      simp only [χ₁, doublingPen, c1, Pi.add_apply]
      ring
    exact hd3.deriv
  have hineq_m1 := hu₁_min xb tb χ₁ hχ₁_cd hχ₁_touch
  rw [hd_χ₁] at hineq_m1
  let χ₂ : ℝ → ℝ := fun s ↦
    u₂ sb yb 0 - doublingPen T₁ ν α lam ε tb s xb yb + doublingPen T₁ ν α lam ε tb sb xb yb
  have hχ₂_cd : ContDiffAt ℝ 1 χ₂ sb := by
    have hc_r : ContDiffAt ℝ 1 (fun s : ℝ ↦ (s, yb)) sb :=
      contDiffAt_id.prodMk contDiffAt_const
    have hc_p := (contDiffAt_doublingPen_right ν α lam ε tb xb hsb.2 yb).comp sb hc_r
    exact (contDiffAt_const.sub hc_p).add contDiffAt_const
  have hχ₂_touch : TauCeti.PDE.TouchesFromBelowOn (Set.Ioi 0) (fun s ↦ u₂ s yb 0) χ₂ sb := by
    rw [TauCeti.PDE.touchesFromBelowOn_iff]
    refine ⟨hsb.1, ?_, ?_⟩
    · dsimp only [χ₂]
      ring
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [isOpen_Ioo.mem_nhds hsb] with s hs
    have hle := hmax_0 htb hs
    dsimp only [doublingObj, χ₂] at hle ⊢
    linarith
  have hd_χ₂ : deriv χ₂ sb = -(ν / (T₁ - sb) ^ 2) + α * (tb - sb) := by
    have hd1 := ((hasDerivAt_barrier_term (ν := ν) hsb.2).add
      (hasDerivAt_quad_right α tb sb)).neg
    let c2 := u₂ sb yb 0 -
      (ν / (T₁ - tb) + lam / 2 * ‖xb - yb‖ ^ 2 + ε * (‖xb‖ ^ 2 + ‖yb‖ ^ 2)) +
      doublingPen T₁ ν α lam ε tb sb xb yb
    have hd2 := hd1.const_add c2
    have hd3 : HasDerivAt χ₂ (-(ν / (T₁ - sb) ^ 2 + -(α * (tb - sb)))) sb := by
      refine hd2.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
      simp only [χ₂, doublingPen, c2, Pi.add_apply, Pi.neg_apply]
      ring
    rw [hd3.deriv]
    ring
  have hineq_m2 := hu₂_min yb sb huniq χ₂ hχ₂_cd hχ₂_touch
  rw [hd_χ₂] at hineq_m2
  have hbt_pos : 0 < ν / (T₁ - tb) ^ 2 :=
    div_pos hν_pos (sq_pos_of_pos (sub_pos.mpr htb.2))
  have hbs_pos : 0 < ν / (T₁ - sb) ^ 2 :=
    div_pos hν_pos (sq_pos_of_pos (sub_pos.mpr hsb.2))
  linarith

/-- Non-asymptotic doubling-of-variables comparison inequality `u₁ T x_pt v_pt ≤ u₂ T x_pt v_pt`
for constrained nonlocal kinetic Hamilton–Jacobi Cauchy solutions on finite-dimensional `E`. -/
theorem kinetic_cauchy_le {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {φ₀ : E → E → ℝ} (hcont_init : Continuous (Function.uncurry φ₀))
    {u₁ u₂ : ℝ → E → E → ℝ} {M : ℝ} (hM : 1 ≤ M)
    (hu₁_cont : ContinuousOn (fun p : ℝ × E × E ↦ u₁ p.1 p.2.1 p.2.2)
      (Set.Ioi 0 ×ˢ Set.univ ×ˢ Set.univ))
    (hu₂_cont : ContinuousOn (fun p : ℝ × E × E ↦ u₂ p.1 p.2.1 p.2.2)
      (Set.Ioi 0 ×ˢ Set.univ ×ˢ Set.univ))
    (hu₁_bdd : ∀ t > 0, ∀ x v : E, |u₁ t x v - ‖v‖ ^ 2 / 2| ≤ M)
    (hu₂_bdd : ∀ t > 0, ∀ x v : E, |u₂ t x v - ‖v‖ ^ 2 / 2| ≤ M)
    (hu₁_min_le : ∀ t > 0, ∀ x w : E, u₁ t x 0 ≤ u₁ t x w)
    (hu₁_obs : ∀ t > 0, ∀ x v : E, u₁ t x v ≤ u₁ t x 0 + ‖v‖ ^ 2 / 2)
    (hu₁_trans : ∀ (v : E) (t₀ : ℝ) (x₀ : E) (ψ : ℝ → E → ℝ),
      ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀) →
      TauCeti.PDE.TouchesEvoFromAboveOn (Set.Ioi 0) Set.univ (fun t x ↦ u₁ t x v) ψ t₀ x₀ →
      deriv (fun t ↦ ψ t x₀) t₀ + ⟪v, gradient (ψ t₀) x₀⟫_ℝ - 1 ≤ 0)
    (hu₁_min : ∀ (x₀ : E) (t₀ : ℝ) (χ : ℝ → ℝ),
      ContDiffAt ℝ 1 χ t₀ →
      TauCeti.PDE.TouchesFromAboveOn (Set.Ioi 0) (fun t ↦ u₁ t x₀ 0) χ t₀ →
      deriv χ t₀ ≤ 0)
    (hu₂_trans : ∀ (v : E) (s₀ : ℝ) (y₀ : E) (ψ : ℝ → E → ℝ),
      ContDiffAt ℝ 1 (Function.uncurry ψ) (s₀, y₀) →
      TauCeti.PDE.TouchesEvoFromBelowOn (Set.Ioi 0) Set.univ (fun s y ↦ u₂ s y v) ψ s₀ y₀ →
      0 ≤ max (deriv (fun s ↦ ψ s y₀) s₀ + ⟪v, gradient (ψ s₀) y₀⟫_ℝ - 1)
        (u₂ s₀ y₀ v - u₂ s₀ y₀ 0 - ‖v‖ ^ 2 / 2))
    (hu₂_min : ∀ (y₀ : E) (s₀ : ℝ),
      (∀ w : E, u₂ s₀ y₀ w = u₂ s₀ y₀ 0 ↔ w = 0) →
      ∀ (χ : ℝ → ℝ), ContDiffAt ℝ 1 χ s₀ →
        TauCeti.PDE.TouchesFromBelowOn (Set.Ioi 0) (fun s ↦ u₂ s y₀ 0) χ s₀ →
        0 ≤ deriv χ s₀)
    (hu₁_init : ∀ K : Set (E × E), IsCompact K → ∀ ε > 0, ∃ δ > 0,
      ∀ t ∈ Set.Ioo 0 δ, ∀ p ∈ K, |u₁ t p.1 p.2 - φ₀ p.1 p.2| < ε)
    (hu₂_init : ∀ K : Set (E × E), IsCompact K → ∀ ε > 0, ∃ δ > 0,
      ∀ s ∈ Set.Ioo 0 δ, ∀ p ∈ K, |u₂ s p.1 p.2 - φ₀ p.1 p.2| < ε)
    {T : ℝ} (hT : 0 < T) (x_pt v_pt : E) :
    u₁ T x_pt v_pt ≤ u₂ T x_pt v_pt := by
  by_contra hgt
  have hdiff_pos : 0 < u₁ T x_pt v_pt - u₂ T x_pt v_pt := sub_pos.mpr (not_le.mp hgt)
  obtain ⟨θ, hθ_def⟩ : ∃ θ : ℝ, θ = (u₁ T x_pt v_pt - u₂ T x_pt v_pt) / 4 := ⟨_, rfl⟩
  have hθ_pos : 0 < θ := by linarith
  have hdiff_4θ : u₁ T x_pt v_pt - u₂ T x_pt v_pt = 4 * θ := by linarith
  have hdiff_2M : ∀ {t s : ℝ}, 0 < t → 0 < s → ∀ x y v : E, u₁ t x v - u₂ s y v ≤ 2 * M := by
    intro t s ht hs x y v
    have h1 := (abs_le.mp (hu₁_bdd t ht x v)).2
    have h2 := (abs_le.mp (hu₂_bdd s hs y v)).1
    linarith
  obtain ⟨T₁, hT₁_def⟩ : ∃ T₁ : ℝ, T₁ = T + 1 := ⟨_, rfl⟩
  have hT₁_pos : 0 < T₁ := by linarith
  obtain ⟨ν, hν_def⟩ : ∃ ν : ℝ, ν = min (θ / 2) 1 := ⟨_, rfl⟩
  have hν_pos : 0 < ν := by
    rw [hν_def]
    exact lt_min (half_pos hθ_pos) zero_lt_one
  have hν_le : ν ≤ θ / 2 := hν_def ▸ min_le_left _ _
  obtain ⟨R, hR_def⟩ : ∃ R : ℝ, R = max (2 * Real.sqrt M + 1) ‖v_pt‖ := ⟨_, rfl⟩
  have hR_nn : 0 ≤ R := (norm_nonneg v_pt).trans (hR_def ▸ le_max_right _ _)
  have hv_pt_R : ‖v_pt‖ ≤ R := hR_def ▸ le_max_right _ _
  have hR_gt_2sqrt : 2 * Real.sqrt M < R :=
    lt_of_lt_of_le (by linarith) (hR_def ▸ le_max_left _ _)
  obtain ⟨R₁, hR₁_def⟩ : ∃ R₁ : ℝ, R₁ = R + Real.sqrt (2 * M) + 1 := ⟨_, rfl⟩
  have hR₁_pos : 0 < R₁ := by
    rw [hR₁_def]
    linarith [Real.sqrt_nonneg (2 * M)]
  obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ,
      ε = min (θ / (4 * (‖x_pt‖ ^ 2 + 1))) ((ν / (2 * T₁ ^ 2)) ^ 2 / (8 * M * R₁ ^ 2 + 1)) :=
    ⟨_, rfl⟩
  have hε_pos : 0 < ε := by
    rw [hε_def]
    exact lt_min (div_pos hθ_pos (by positivity))
      (div_pos (sq_pos_of_pos (div_pos hν_pos (by positivity))) (by positivity))
  have hε_xstar : 2 * ε * ‖x_pt‖ ^ 2 ≤ θ / 2 := by
    have h1 : ε ≤ θ / (4 * (‖x_pt‖ ^ 2 + 1)) := hε_def ▸ min_le_left _ _
    have hd : 0 < 4 * (‖x_pt‖ ^ 2 + 1) := by positivity
    calc
      2 * ε * ‖x_pt‖ ^ 2 ≤ 2 * ε * (‖x_pt‖ ^ 2 + 1) := by linarith
      _ = ε * (2 * (‖x_pt‖ ^ 2 + 1)) := by ring
      _ ≤ (θ / (4 * (‖x_pt‖ ^ 2 + 1))) * (2 * (‖x_pt‖ ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = θ / 2 := by
          field_simp [hd.ne']
          ring
  have hε_cs : 8 * M * R₁ ^ 2 * ε ≤ (ν / (2 * T₁ ^ 2)) ^ 2 := by
    have h1 : ε ≤ (ν / (2 * T₁ ^ 2)) ^ 2 / (8 * M * R₁ ^ 2 + 1) := hε_def ▸ min_le_right _ _
    have hd : 0 < 8 * M * R₁ ^ 2 + 1 := by positivity
    calc
      8 * M * R₁ ^ 2 * ε ≤ (8 * M * R₁ ^ 2 + 1) * ε := by linarith
      _ ≤ (8 * M * R₁ ^ 2 + 1) * ((ν / (2 * T₁ ^ 2)) ^ 2 / (8 * M * R₁ ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left h1 hd.le
      _ = (ν / (2 * T₁ ^ 2)) ^ 2 := mul_div_cancel₀ _ hd.ne'
  obtain ⟨X_ε, hX_def⟩ : ∃ X_ε : ℝ, X_ε = Real.sqrt (2 * M / ε) + ‖x_pt‖ + 1 := ⟨_, rfl⟩
  have hX_ge : Real.sqrt (2 * M / ε) ≤ X_ε := by
    rw [hX_def]
    linarith [norm_nonneg x_pt]
  have hK_ε_comp : IsCompact (Metric.closedBall (0 : E) X_ε ×ˢ Metric.closedBall (0 : E) R₁) :=
    (isCompact_closedBall (0 : E) X_ε).prod (isCompact_closedBall (0 : E) R₁)
  obtain ⟨ρ, hρ_pos, hρ_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_ε_comp.uniformContinuousOn_of_continuous hcont_init.continuousOn) (θ / 3) (by positivity)
  obtain ⟨lam, hlam_def⟩ : ∃ lam : ℝ, lam = (4 * M + 2) / ρ ^ 2 := ⟨_, rfl⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hu₁_init _ hK_ε_comp (θ / 3) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hu₂_init _ hK_ε_comp (θ / 3) (by positivity)
  obtain ⟨δ₀, hδ₀_def⟩ : ∃ δ₀ : ℝ, δ₀ = min (T / 2) (min (δ₁ / 2) (δ₂ / 2)) := ⟨_, rfl⟩
  have hδ₀_pos : 0 < δ₀ := by
    rw [hδ₀_def]
    exact lt_min (half_pos hT) (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos))
  have hδ₀_T : δ₀ ≤ T := (hδ₀_def ▸ min_le_left _ _).trans (by linarith)
  have hδ₀_δ₁ : 2 * δ₀ ≤ δ₁ := by
    have hle : δ₀ ≤ δ₁ / 2 := (hδ₀_def ▸ min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hδ₀_δ₂ : 2 * δ₀ ≤ δ₂ := by
    have hle : δ₀ ≤ δ₂ / 2 := (hδ₀_def ▸ min_le_right _ _).trans (min_le_right _ _)
    linarith
  obtain ⟨T_hi, hT_hi_def⟩ : ∃ T_hi : ℝ, T_hi = max T (T₁ - ν / (2 * M + 1)) := ⟨_, rfl⟩
  have hT_le_hi : T ≤ T_hi := hT_hi_def ▸ le_max_left _ _
  have hT_hi_ge : T₁ - ν / (2 * M + 1) ≤ T_hi := hT_hi_def ▸ le_max_right _ _
  have hT_hi_lt : T_hi < T₁ := by
    rw [hT_hi_def]
    exact max_lt (by linarith) (sub_lt_self T₁ (div_pos hν_pos (by positivity)))
  obtain ⟨α, hα_def⟩ : ∃ α : ℝ, α = (4 * M + 2) / δ₀ ^ 2 := ⟨_, rfl⟩
  let Q : Set (ℝ × ℝ × E × E × E) :=
    Set.Icc δ₀ T_hi ×ˢ Set.Icc δ₀ T_hi ×ˢ
      Metric.closedBall (0 : E) X_ε ×ˢ Metric.closedBall (0 : E) X_ε ×ˢ
      Metric.closedBall (0 : E) R₁
  have hQ_comp : IsCompact Q :=
    isCompact_Icc.prod (isCompact_Icc.prod
      ((isCompact_closedBall (0 : E) X_ε).prod
        ((isCompact_closedBall (0 : E) X_ε).prod (isCompact_closedBall (0 : E) R₁))))
  have hq_pt_mem : (T, T, x_pt, x_pt, v_pt) ∈ Q := by
    refine ⟨⟨hδ₀_T, hT_le_hi⟩, ⟨hδ₀_T, hT_le_hi⟩, ?_, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, hX_def]
      linarith [Real.sqrt_nonneg (2 * M / ε)]
    · rw [Metric.mem_closedBall, dist_zero_right, hX_def]
      linarith [Real.sqrt_nonneg (2 * M / ε)]
    · rw [Metric.mem_closedBall, dist_zero_right, hR₁_def]
      linarith [Real.sqrt_nonneg (2 * M)]
  have hΦ_qstar : 5 * θ / 2 ≤ doublingObj u₁ u₂ T₁ ν α lam ε R T T x_pt x_pt v_pt := by
    have hψ_v : velCutoff R v_pt = 0 := velCutoff_eq_zero_of_le hv_pt_R
    have hT₁_sub : T₁ - T = 1 := by linarith
    have hpen_star : doublingPen T₁ ν α lam ε T T x_pt x_pt = 2 * ν + 2 * ε * ‖x_pt‖ ^ 2 := by
      dsimp only [doublingPen]
      simp only [hT₁_sub, sub_self, norm_zero]
      ring
    rw [doublingObj, hψ_v, hpen_star]
    linarith
  have hΦ_cont_Q : ContinuousOn
      (fun q : ℝ × ℝ × E × E × E ↦
        doublingObj u₁ u₂ T₁ ν α lam ε R q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) Q := by
    have hm1 : MapsTo
        (fun q : ℝ × ℝ × E × E × E ↦ (q.1, q.2.2.1, q.2.2.2.2))
        Q (Set.Ioi 0 ×ˢ Set.univ ×ˢ Set.univ) :=
      fun q hq ↦ ⟨lt_of_lt_of_le hδ₀_pos hq.1.1, Set.mem_univ _, Set.mem_univ _⟩
    have hm2 : MapsTo
        (fun q : ℝ × ℝ × E × E × E ↦ (q.2.1, q.2.2.2.1, q.2.2.2.2))
        Q (Set.Ioi 0 ×ˢ Set.univ ×ˢ Set.univ) :=
      fun q hq ↦ ⟨lt_of_lt_of_le hδ₀_pos hq.2.1.1, Set.mem_univ _, Set.mem_univ _⟩
    have hc_u1 : ContinuousOn (fun q : ℝ × ℝ × E × E × E ↦ u₁ q.1 q.2.2.1 q.2.2.2.2) Q :=
      hu₁_cont.comp
        (continuous_fst.prodMk
          ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
            (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
          |>.continuousOn) hm1
    have hc_u2 : ContinuousOn (fun q : ℝ × ℝ × E × E × E ↦ u₂ q.2.1 q.2.2.2.1 q.2.2.2.2) Q :=
      hu₂_cont.comp
        ((continuous_fst.comp continuous_snd).prodMk
          ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).prodMk
            (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
          |>.continuousOn) hm2
    have hc_t : Continuous (fun q : ℝ × ℝ × E × E × E ↦ q.1) := continuous_fst
    have hc_s : Continuous (fun q : ℝ × ℝ × E × E × E ↦ q.2.1) :=
      continuous_fst.comp continuous_snd
    have hc_x : Continuous (fun q : ℝ × ℝ × E × E × E ↦ q.2.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_snd)
    have hc_y : Continuous (fun q : ℝ × ℝ × E × E × E ↦ q.2.2.2.1) :=
      continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
    have hc_v : Continuous (fun q : ℝ × ℝ × E × E × E ↦ q.2.2.2.2) :=
      continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
    have hc_bt : ContinuousOn (fun q : ℝ × ℝ × E × E × E ↦ ν / (T₁ - q.1)) Q :=
      continuousOn_const.div (continuous_const.sub hc_t).continuousOn
        fun q hq ↦ (sub_pos.mpr (lt_of_le_of_lt hq.1.2 hT_hi_lt)).ne'
    have hc_bs : ContinuousOn (fun q : ℝ × ℝ × E × E × E ↦ ν / (T₁ - q.2.1)) Q :=
      continuousOn_const.div (continuous_const.sub hc_s).continuousOn
        fun q hq ↦ (sub_pos.mpr (lt_of_le_of_lt hq.2.1.2 hT_hi_lt)).ne'
    have hc_rest : Continuous (fun q : ℝ × ℝ × E × E × E ↦
        α / 2 * (q.1 - q.2.1) ^ 2 + lam / 2 * ‖q.2.2.1 - q.2.2.2.1‖ ^ 2 +
          ε * (‖q.2.2.1‖ ^ 2 + ‖q.2.2.2.1‖ ^ 2)) :=
      ((continuous_const.mul ((hc_t.sub hc_s).pow 2)).add
        (continuous_const.mul ((continuous_norm.comp (hc_x.sub hc_y)).pow 2))).add
        (continuous_const.mul (((continuous_norm.comp hc_x).pow 2).add
          ((continuous_norm.comp hc_y).pow 2)))
    have hc_pen : ContinuousOn
        (fun q : ℝ × ℝ × E × E × E ↦ doublingPen T₁ ν α lam ε q.1 q.2.1 q.2.2.1 q.2.2.2.1) Q := by
      have heq_p : (fun q : ℝ × ℝ × E × E × E ↦
          doublingPen T₁ ν α lam ε q.1 q.2.1 q.2.2.1 q.2.2.2.1) =
          fun q ↦ (ν / (T₁ - q.1) + ν / (T₁ - q.2.1)) +
            (α / 2 * (q.1 - q.2.1) ^ 2 + lam / 2 * ‖q.2.2.1 - q.2.2.2.1‖ ^ 2 +
              ε * (‖q.2.2.1‖ ^ 2 + ‖q.2.2.2.1‖ ^ 2)) := by
        ext q
        dsimp only [doublingPen]
        ring
      rw [heq_p]
      exact (hc_bt.add hc_bs).add hc_rest.continuousOn
    have hc_vel : Continuous (fun q : ℝ × ℝ × E × E × E ↦ velCutoff R q.2.2.2.2) :=
      (continuous_const.max ((continuous_norm.comp hc_v).sub continuous_const)).pow 2
    exact ((hc_u1.sub hc_u2).sub hc_pen).sub hc_vel.continuousOn
  obtain ⟨⟨tb, sb, xb, yb, v₀⟩, hmax_mem, hmax_Q⟩ :=
    hQ_comp.exists_isMaxOn ⟨(T, T, x_pt, x_pt, v_pt), hq_pt_mem⟩ hΦ_cont_Q
  obtain ⟨μ_max, hμ_def⟩ :
      ∃ μ_max : ℝ, μ_max = doublingObj u₁ u₂ T₁ ν α lam ε R tb sb xb yb v₀ := ⟨_, rfl⟩
  have hμ_gt_θ : θ < μ_max := by
    have hle : doublingObj u₁ u₂ T₁ ν α lam ε R T T x_pt x_pt v_pt ≤
        doublingObj u₁ u₂ T₁ ν α lam ε R tb sb xb yb v₀ := hmax_Q hq_pt_mem
    linarith
  have hbox : ∀ {t s : ℝ} {x y v : E},
      t ∈ Set.Ioo 0 T₁ → s ∈ Set.Ioo 0 T₁ →
      θ < doublingObj u₁ u₂ T₁ ν α lam ε R t s x y v →
      t ∈ Set.Icc δ₀ T_hi ∧ s ∈ Set.Icc δ₀ T_hi ∧
      x ∈ Metric.closedBall (0 : E) X_ε ∧ y ∈ Metric.closedBall (0 : E) X_ε ∧
      v ∈ Metric.closedBall (0 : E) R₁ ∧
      ε * ‖x‖ ^ 2 ≤ 2 * M ∧ ε * ‖y‖ ^ 2 ≤ 2 * M :=
    fun ht hs hgt_θ ↦ doubling_mem_box hM hθ_pos hν_pos hε_pos hρ_pos hδ₀_pos
      hR₁_def hX_ge hlam_def hα_def hδ₀_δ₁ hδ₀_δ₂ hT_hi_ge hdiff_2M hρ_uc hδ₁ hδ₂ ht hs hgt_θ
  have hglobal_max : ∀ {t s : ℝ} {x y v : E},
      t ∈ Set.Ioo 0 T₁ → s ∈ Set.Ioo 0 T₁ →
      doublingObj u₁ u₂ T₁ ν α lam ε R t s x y v ≤ μ_max := by
    intro t s x y v ht hs
    by_cases hgt_θ : θ < doublingObj u₁ u₂ T₁ ν α lam ε R t s x y v
    · obtain ⟨ht_Q, hs_Q, hx_Q, hy_Q, hv_Q, _, _⟩ := hbox ht hs hgt_θ
      have hq_mem : (t, s, x, y, v) ∈ Q := ⟨ht_Q, hs_Q, hx_Q, hy_Q, hv_Q⟩
      exact (hmax_Q hq_mem).trans_eq hμ_def.symm
    · exact (not_lt.mp hgt_θ).trans hμ_gt_θ.le
  have htb : tb ∈ Set.Ioo 0 T₁ :=
    ⟨lt_of_lt_of_le hδ₀_pos hmax_mem.1.1, lt_of_le_of_lt hmax_mem.1.2 hT_hi_lt⟩
  have hsb : sb ∈ Set.Ioo 0 T₁ :=
    ⟨lt_of_lt_of_le hδ₀_pos hmax_mem.2.1.1, lt_of_le_of_lt hmax_mem.2.1.2 hT_hi_lt⟩
  obtain ⟨_, _, _, _, hv₀_ball, hex_bar, hey_bar⟩ := hbox htb hsb (hμ_def ▸ hμ_gt_θ)
  by_cases hv₀_obs : u₂ sb yb v₀ - u₂ sb yb 0 - ‖v₀‖ ^ 2 / 2 < 0
  · have hv₀_R₁ : ‖v₀‖ ≤ R₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hv₀_ball
    exact doubling_transport_contra hM hT₁_pos hν_pos hε_pos hR₁_pos hε_cs hu₁_trans hu₂_trans
      htb hsb hv₀_R₁ hex_bar hey_bar
      (fun ht hs ↦ (hglobal_max ht hs).trans_eq hμ_def) hv₀_obs
  · have hobs_ge : 0 ≤ u₂ sb yb v₀ - u₂ sb yb 0 - ‖v₀‖ ^ 2 / 2 := not_lt.mp hv₀_obs
    have hψ0 : velCutoff R (0 : E) = 0 :=
      velCutoff_eq_zero_of_le (norm_zero.trans_le hR_nn)
    have h0_max : doublingObj u₁ u₂ T₁ ν α lam ε R tb sb xb yb 0 = μ_max := by
      have hle_up := hglobal_max (x := xb) (y := yb) (v := 0) htb hsb
      have hle_dn : μ_max ≤ doublingObj u₁ u₂ T₁ ν α lam ε R tb sb xb yb 0 := by
        rw [hμ_def]
        have h1 := hu₁_obs tb htb.1 xb v₀
        have hψv0 : 0 ≤ velCutoff R v₀ := velCutoff_nonneg R v₀
        rw [doublingObj, doublingObj, hψ0]
        linarith
      exact le_antisymm hle_up hle_dn
    by_cases huniq : ∀ w : E, u₂ sb yb w = u₂ sb yb 0 ↔ w = 0
    · exact doubling_min_contra hν_pos hu₁_min hu₂_min htb hsb
        (fun ht hs ↦ (hglobal_max ht hs).trans_eq h0_max.symm) huniq
    · have hex_w : ∃ w : E, w ≠ 0 ∧ u₂ sb yb w = u₂ sb yb 0 := by
        by_contra hno
        refine huniq fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ rfl⟩
        by_contra hw_ne
        exact hno ⟨w, hw_ne, hw⟩
      obtain ⟨w_alt, hw_ne, hw_eq⟩ := hex_w
      have hw_norm_R : ‖w_alt‖ ≤ R := by
        have hlo_w := (abs_le.mp (hu₂_bdd sb hsb.1 yb w_alt)).1
        have hhi_0 := (abs_le.mp (hu₂_bdd sb hsb.1 yb 0)).2
        rw [norm_zero] at hhi_0
        have hsq_4M : ‖w_alt‖ ^ 2 ≤ (2 * Real.sqrt M) ^ 2 := by
          have hsM : (2 * Real.sqrt M) ^ 2 = 4 * M := by
            calc
              (2 * Real.sqrt M) ^ 2 = 4 * Real.sqrt M ^ 2 := by ring
              _ = 4 * M := by rw [Real.sq_sqrt (by positivity)]
          rw [hsM]
          linarith
        have hle_2s : ‖w_alt‖ ≤ 2 * Real.sqrt M := by
          rw [← Real.sqrt_sq (norm_nonneg w_alt)]
          exact (Real.sqrt_le_sqrt hsq_4M).trans_eq (Real.sqrt_sq (by positivity))
        exact hle_2s.trans hR_gt_2sqrt.le
      have hw_max : doublingObj u₁ u₂ T₁ ν α lam ε R tb sb xb yb w_alt = μ_max := by
        have hle_up := hglobal_max (x := xb) (y := yb) (v := w_alt) htb hsb
        have hle_dn : μ_max ≤ doublingObj u₁ u₂ T₁ ν α lam ε R tb sb xb yb w_alt := by
          rw [← h0_max]
          have hu1_ge := hu₁_min_le tb htb.1 xb w_alt
          have hψw : velCutoff R w_alt = 0 := velCutoff_eq_zero_of_le hw_norm_R
          rw [doublingObj, doublingObj, hψ0, hψw, hw_eq]
          linarith
        exact le_antisymm hle_up hle_dn
      have hw_R₁ : ‖w_alt‖ ≤ R₁ := by
        rw [hR₁_def]
        linarith [Real.sqrt_nonneg (2 * M)]
      have hw_obs_neg : u₂ sb yb w_alt - u₂ sb yb 0 - ‖w_alt‖ ^ 2 / 2 < 0 := by
        have hw_pos : 0 < ‖w_alt‖ ^ 2 / 2 := by
          have hn : 0 < ‖w_alt‖ := norm_pos_iff.mpr hw_ne
          positivity
        linarith [hw_eq]
      exact doubling_transport_contra hM hT₁_pos hν_pos hε_pos hR₁_pos hε_cs hu₁_trans hu₂_trans
        htb hsb hw_R₁ hex_bar hey_bar
        (fun ht hs ↦ (hglobal_max ht hs).trans_eq hw_max.symm) hw_obs_neg

end PDE

end

end
