module

public import PaperLib.Analysis.ODE.PlanarSeparatrix

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.Monotone

/-!
# Planar Node Invariant-Curve Slope Dichotomy

One-sided slope dichotomy for $C^2$ planar singular ordinary differential equations
$$
  G(x, y)\,y'(x) = F(x, y)
$$
near a node $(x_0, y_0)$ with two distinct characteristic slopes $m_1 \neq m_2$ solving
$b m_i^2 + (a - d) m_i - c = 0$ and $(a + b m_2) / (a + b m_1) > 1$. Any solution $y$ distinct from
a fast invariant curve $\psi$ of slope $m_2$ whose secant slopes remain in a compact interval
$[L, R]$ avoiding zeros of $a + b s$ is repelled from $m_2$ and converges in both secant slope and
derivative to the slow slope $m_1$.

## Main declarations

- `ODE.tendsto_slope_of_planarNode_invariantCurve_Ioi`,
  `ODE.tendsto_slope_of_planarNode_invariantCurve_Iio`.

## References

* Juhi Jang, Jiaqi Liu, Nader Masmoudi, *Waiting Time Solutions in gas dynamics*,
  arXiv:2501.07831 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology

namespace ODE

/-! ### 1. Local $C^2$ Taylor Bounds, 1D Barrier Lemmas, and Reflections -/

section LocalHelpers

private abbrev linCLM (p q : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  p • ContinuousLinearMap.fst ℝ ℝ ℝ + q • ContinuousLinearMap.snd ℝ ℝ ℝ

private lemma eval_lin (p q : ℝ) (z : ℝ × ℝ) : linCLM p q z = p * z.1 + q * z.2 := by simp

private lemma tendsto_sub_self_Ioi (x₀ : ℝ) : Tendsto (fun x : ℝ ↦ x - x₀) (𝓝[>] x₀) (𝓝 0) :=
  (by simpa using (continuous_sub_right x₀).tendsto x₀ :
    Tendsto (fun x : ℝ ↦ x - x₀) (𝓝 x₀) (𝓝 0)).mono_left nhdsWithin_le_nhds

private lemma tendsto_sub_self_Ioi_within (x₀ : ℝ) :
    Tendsto (fun x : ℝ ↦ x - x₀) (𝓝[>] x₀) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_sub_self_Ioi x₀)
    (eventually_nhdsWithin_of_forall fun _ hx ↦ sub_pos.mpr hx)

private lemma tendsto_const_add_Ioi (x₀ : ℝ) : Tendsto (fun u : ℝ ↦ x₀ + u) (𝓝[>] 0) (𝓝[>] x₀) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((by simpa using (continuous_const_add x₀).tendsto (0 : ℝ) :
      Tendsto (fun u : ℝ ↦ x₀ + u) (𝓝 0) (𝓝 x₀)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ hu ↦ lt_add_of_pos_right x₀ hu)

private lemma tendsto_const_mul_zero_Ioi (C : ℝ) :
    Tendsto (fun u : ℝ ↦ C * u) (𝓝[>] 0) (𝓝 0) := by
  simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul C).mono_left nhdsWithin_le_nhds

private lemma eventually_mul_le_Ioi {C ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), C * u ≤ ε :=
  (tendsto_const_mul_zero_Ioi C).eventually (ge_mem_nhds hε)

private lemma mul_le_of_le_div_add_one {C κ u : ℝ} (hC : 0 ≤ C) (hu0 : 0 < u)
    (hu : u ≤ κ / (C + 1)) : C * u ≤ κ := by
  have h1 : (C + 1) * u ≤ κ :=
    (mul_le_mul_of_nonneg_left hu (by linarith)).trans (mul_div_cancel₀ _ (by linarith)).le
  nlinarith

private lemma exists_bound_sub_fderiv_of_contDiffAt_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : E → ℝ} {L : E →L[ℝ] ℝ} {p₀ : E}
    (hH : ContDiffAt ℝ 2 H p₀) (hdH : HasFDerivAt H L p₀) :
    ∃ r > 0, ∃ C ≥ 0, ∀ p ∈ ball p₀ r, ∀ q ∈ ball p₀ r,
      |H p - H q - L (p - q)| ≤ C * max ‖p - p₀‖ ‖q - p₀‖ * ‖p - q‖ := by
  obtain ⟨K, s, hs, hLip⟩ := (hH.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff_ball.mp (hH.eventually (by norm_num))
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, K, K.val_nonneg, fun p hp q hq ↦ ?_⟩
  let ρ : ℝ := max ‖p - p₀‖ ‖q - p₀‖
  have hS : closedBall p₀ ρ ⊆ ball p₀ (min r₁ r₂) := fun z hz ↦ (mem_closedBall.mp hz).trans_lt
    (max_lt (by simpa [mem_ball, dist_eq_norm] using hp)
      (by simpa [mem_ball, dist_eq_norm] using hq))
  have hmv := (convex_closedBall p₀ ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun w ↦ H w - L w) (f' := fun z ↦ fderiv ℝ H z - L) (C := (K : ℝ) * ρ)
    (fun z hz ↦ (((hball₂ z (ball_subset_ball (min_le_right _ _) (hS hz))).differentiableAt
      (by norm_num)).hasFDerivAt.fun_sub L.hasFDerivAt).hasFDerivWithinAt)
    (fun z hz ↦ by
      have hd := hLip.dist_le_mul z (hball₁ (ball_subset_ball (min_le_left _ _) (hS hz)))
        p₀ (hball₁ (mem_ball_self hr₁))
      rw [dist_eq_norm, dist_eq_norm, hdH.fderiv] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left
        (by simpa [mem_closedBall, dist_eq_norm] using hz) K.val_nonneg))
    (by rw [mem_closedBall, dist_eq_norm]; exact le_max_right _ _)
    (by rw [mem_closedBall, dist_eq_norm]; exact le_max_left _ _)
  simpa [Real.norm_eq_abs, map_sub, sub_sub_sub_comm] using hmv

private lemma exists_bound_self_fderiv_of_contDiffAt_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : E → ℝ} {L : E →L[ℝ] ℝ} {p₀ : E}
    (hH : ContDiffAt ℝ 2 H p₀) (hH0 : H p₀ = 0) (hdH : HasFDerivAt H L p₀) :
    ∃ r > 0, ∃ C ≥ 0, ∀ p ∈ ball p₀ r, |H p - L (p - p₀)| ≤ C * ‖p - p₀‖ ^ 2 := by
  obtain ⟨r, hr, C, hC, hbd⟩ := exists_bound_sub_fderiv_of_contDiffAt_two hH hdH
  refine ⟨r, hr, C, hC, fun p hp ↦ ?_⟩
  have h := hbd p hp p₀ (mem_ball_self hr)
  rwa [hH0, sub_zero, sub_self, norm_zero, max_eq_left (norm_nonneg _), mul_assoc, ← sq] at h

private lemma eventually_norm_and_ball_of_slope_bd {x₀ y₀ M : ℝ} (hM : 1 ≤ M) {y : ℝ → ℝ}
    (hq : ∀ᶠ x in 𝓝[>] x₀, |(y x - y₀) / (x - x₀)| ≤ M) :
    (∀ᶠ x in 𝓝[>] x₀, ‖((x, y x) : ℝ × ℝ) - (x₀, y₀)‖ ≤ M * (x - x₀)) ∧
      ∀ r > 0, ∀ᶠ x in 𝓝[>] x₀, ((x, y x) : ℝ × ℝ) ∈ ball (x₀, y₀) r := by
  have hnorm : ∀ᶠ x in 𝓝[>] x₀, ‖((x, y x) : ℝ × ℝ) - (x₀, y₀)‖ ≤ M * (x - x₀) := by
    filter_upwards [self_mem_nhdsWithin, hq] with x hx hqx
    have hx0 : 0 < x - x₀ := sub_pos.mpr hx
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub,
      abs_of_pos hx0]
    refine max_le (by nlinarith) ?_
    have := mul_le_mul_of_nonneg_right hqx hx0.le
    rwa [abs_div, abs_of_pos hx0, div_mul_cancel₀ _ hx0.ne'] at this
  refine ⟨hnorm, fun r hr ↦ ?_⟩
  filter_upwards [hnorm, ((by simpa using (tendsto_sub_self_Ioi x₀).const_mul M :
    Tendsto (fun x : ℝ ↦ M * (x - x₀)) (𝓝[>] x₀) (𝓝 0)).eventually (gt_mem_nhds hr))] with x h1 h2
  rw [mem_ball, dist_eq_norm]; exact h1.trans_lt h2

private lemma eventually_slope_abs_le_of_tendsto {x₀ y₀ m : ℝ} {y : ℝ → ℝ}
    (hslope : Tendsto (fun x ↦ (y x - y₀) / (x - x₀)) (𝓝[>] x₀) (𝓝 m)) :
    ∀ᶠ x in 𝓝[>] x₀, |(y x - y₀) / (x - x₀)| ≤ |m| + 1 :=
  (hslope.eventually (Metric.ball_mem_nhds m zero_lt_one)).mono fun x hx ↦ by
    rw [Real.dist_eq] at hx; linarith [abs_sub_abs_le_abs_sub ((y x - y₀) / (x - x₀)) m]

private lemma eventually_div_sub_lin_bound_Ioi {H : ℝ × ℝ → ℝ} {x₀ y₀ p q M : ℝ}
    (hH : ContDiffAt ℝ 2 H (x₀, y₀)) (hH0 : H (x₀, y₀) = 0)
    (hdH : HasFDerivAt H (linCLM p q) (x₀, y₀)) (hM : 1 ≤ M) {y : ℝ → ℝ}
    (hq : ∀ᶠ x in 𝓝[>] x₀, |(y x - y₀) / (x - x₀)| ≤ M) :
    ∃ C ≥ 0, ∀ᶠ x in 𝓝[>] x₀,
      |H (x, y x) / (x - x₀) - (p + q * ((y x - y₀) / (x - x₀)))| ≤ C * (x - x₀) := by
  obtain ⟨rH, hrH, CH, hCH, hbdH⟩ := exists_bound_self_fderiv_of_contDiffAt_two hH hH0 hdH
  obtain ⟨hnorm, hball⟩ := eventually_norm_and_ball_of_slope_bd hM hq
  refine ⟨CH * M ^ 2, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hball rH hrH, hnorm] with x hx hmem hn
  have hx0 : 0 < x - x₀ := sub_pos.mpr hx
  have h1 := hbdH (x, y x) hmem; rw [eval_lin] at h1
  rw [show H (x, y x) / (x - x₀) - (p + q * ((y x - y₀) / (x - x₀))) =
      (H (x, y x) - (p * (x - x₀) + q * (y x - y₀))) / (x - x₀) by field_simp [hx0.ne'],
    abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
  calc _ ≤ CH * ‖((x, y x) : ℝ × ℝ) - (x₀, y₀)‖ ^ 2 := h1
    _ ≤ CH * (M * (x - x₀)) ^ 2 := by gcongr
    _ = CH * M ^ 2 * (x - x₀) * (x - x₀) := by ring

private lemma tendsto_div_sub_of_contDiffAt_two_Ioi {H : ℝ × ℝ → ℝ} {x₀ y₀ p q m : ℝ}
    (hH : ContDiffAt ℝ 2 H (x₀, y₀)) (hH0 : H (x₀, y₀) = 0)
    (hdH : HasFDerivAt H (linCLM p q) (x₀, y₀)) {y : ℝ → ℝ}
    (hslope : Tendsto (fun x ↦ (y x - y₀) / (x - x₀)) (𝓝[>] x₀) (𝓝 m)) :
    Tendsto (fun x ↦ H (x, y x) / (x - x₀)) (𝓝[>] x₀) (𝓝 (p + q * m)) := by
  obtain ⟨C, _, hbd⟩ := eventually_div_sub_lin_bound_Ioi hH hH0 hdH (by linarith [abs_nonneg m])
    (eventually_slope_abs_le_of_tendsto hslope)
  have herr : Tendsto (fun x ↦ H (x, y x) / (x - x₀) - (p + q * ((y x - y₀) / (x - x₀))))
      (𝓝[>] x₀) (𝓝 0) :=
    squeeze_zero_norm' (a := fun x ↦ C * (x - x₀)) (hbd.mono fun _ h ↦ by rwa [Real.norm_eq_abs])
      (by simpa using (tendsto_sub_self_Ioi x₀).const_mul C)
  simpa using herr.add ((tendsto_const_nhds (x := p)).add (hslope.const_mul q))

private lemma tendsto_deriv_of_tendsto_slope_Ioi {F G : ℝ × ℝ → ℝ} {x₀ y₀ a b c d m : ℝ}
    (hF : ContDiffAt ℝ 2 F (x₀, y₀)) (hG : ContDiffAt ℝ 2 G (x₀, y₀))
    (hF0 : F (x₀, y₀) = 0) (hG0 : G (x₀, y₀) = 0)
    (hdG : HasFDerivAt G (linCLM a b) (x₀, y₀)) (hdF : HasFDerivAt F (linCLM c d) (x₀, y₀))
    (hm : b * m ^ 2 + (a - d) * m - c = 0) (hlam : a + b * m ≠ 0) {y : ℝ → ℝ}
    (hslope : Tendsto (fun x ↦ (y x - y₀) / (x - x₀)) (𝓝[>] x₀) (𝓝 m))
    (hsol : ∀ᶠ x in 𝓝[>] x₀, DifferentiableAt ℝ y x ∧ G (x, y x) * deriv y x = F (x, y x)) :
    Tendsto (deriv y) (𝓝[>] x₀) (𝓝 m) := by
  have hdivG := tendsto_div_sub_of_contDiffAt_two_Ioi hG hG0 hdG hslope
  have hquot := (tendsto_div_sub_of_contDiffAt_two_Ioi hF hF0 hdF hslope).div hdivG hlam
  rw [show (c + d * m) / (a + b * m) = m by rw [div_eq_iff hlam]; linarith] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hsol, hdivG.eventually_ne hlam] with x hx hsolx hGne
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ (sub_pos.mpr hx).ne', ← hsolx.2,
    mul_div_cancel_left₀ _ fun h0 ↦ hGne (by simp [h0])]

private lemma eventually_diff_ode_bound_Ioi {F G : ℝ × ℝ → ℝ} {x₀ y₀ a b c d M : ℝ}
    (hF : ContDiffAt ℝ 2 F (x₀, y₀)) (hG : ContDiffAt ℝ 2 G (x₀, y₀))
    (hdG : HasFDerivAt G (linCLM a b) (x₀, y₀)) (hdF : HasFDerivAt F (linCLM c d) (x₀, y₀))
    (hM : 1 ≤ M) {y₁ y₂ : ℝ → ℝ}
    (hq₁ : ∀ᶠ x in 𝓝[>] x₀, |(y₁ x - y₀) / (x - x₀)| ≤ M)
    (hq₂ : ∀ᶠ x in 𝓝[>] x₀, |(y₂ x - y₀) / (x - x₀)| ≤ M)
    (hd₂ : ∀ᶠ x in 𝓝[>] x₀, |deriv y₂ x| ≤ M)
    (hsol₁ : ∀ᶠ x in 𝓝[>] x₀, DifferentiableAt ℝ y₁ x ∧ G (x, y₁ x) * deriv y₁ x = F (x, y₁ x))
    (hsol₂ : ∀ᶠ x in 𝓝[>] x₀, DifferentiableAt ℝ y₂ x ∧ G (x, y₂ x) * deriv y₂ x = F (x, y₂ x)) :
    ∃ C ≥ 0, ∀ᶠ x in 𝓝[>] x₀,
      |G (x, y₁ x) * deriv (fun t ↦ y₁ t - y₂ t) x - (d - b * deriv y₂ x) * (y₁ x - y₂ x)| ≤
        C * (x - x₀) * |y₁ x - y₂ x| := by
  obtain ⟨rF, hrF, CF, hCF, hbdF⟩ := exists_bound_sub_fderiv_of_contDiffAt_two hF hdF
  obtain ⟨rG, hrG, CG, hCG, hbdG⟩ := exists_bound_sub_fderiv_of_contDiffAt_two hG hdG
  obtain ⟨hn₁, hb₁⟩ := eventually_norm_and_ball_of_slope_bd hM hq₁
  obtain ⟨hn₂, hb₂⟩ := eventually_norm_and_ball_of_slope_bd hM hq₂
  refine ⟨(CF + CG * M) * M, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hsol₁, hsol₂, hb₁ rF hrF, hb₂ rF hrF, hb₁ rG hrG, hb₂ rG hrG,
    hn₁, hn₂, hd₂] with x hx h1 h2 hp1F hp2F hp1G hp2G hn1 hn2 hd2b
  have hx0 : 0 ≤ x - x₀ := (sub_pos.mpr hx).le
  have hFdiff := hbdF (x, y₁ x) hp1F (x, y₂ x) hp2F
  have hGdiff := hbdG (x, y₁ x) hp1G (x, y₂ x) hp2G
  have hpdiff : ‖((x, y₁ x) : ℝ × ℝ) - (x, y₂ x)‖ = |y₁ x - y₂ x| := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; simp
  rw [eval_lin, hpdiff] at hFdiff hGdiff
  simp only [Prod.fst_sub, Prod.snd_sub, sub_self, mul_zero, zero_add] at hFdiff hGdiff
  have hmax := max_le hn1 hn2
  rw [show G (x, y₁ x) * deriv (fun t ↦ y₁ t - y₂ t) x - (d - b * deriv y₂ x) * (y₁ x - y₂ x) =
      (F (x, y₁ x) - F (x, y₂ x) - d * (y₁ x - y₂ x)) -
        (G (x, y₁ x) - G (x, y₂ x) - b * (y₁ x - y₂ x)) * deriv y₂ x by
    rw [deriv_fun_sub h1.1 h2.1]; linarith [h1.2, h2.2]]
  calc _ ≤ |F (x, y₁ x) - F (x, y₂ x) - d * (y₁ x - y₂ x)| +
          |G (x, y₁ x) - G (x, y₂ x) - b * (y₁ x - y₂ x)| * |deriv y₂ x| := by
        rw [← abs_mul]; exact abs_sub _ _
    _ ≤ CF * (M * (x - x₀)) * |y₁ x - y₂ x| + (CG * (M * (x - x₀)) * |y₁ x - y₂ x|) * M :=
        add_le_add (hFdiff.trans (by gcongr))
          (mul_le_mul (hGdiff.trans (by gcongr)) hd2b (abs_nonneg _) (by positivity))
    _ = (CF + CG * M) * M * (x - x₀) * |y₁ x - y₂ x| := by ring

private lemma tendsto_reflect_nhds (x₀ : ℝ) :
    Tendsto (fun x : ℝ ↦ 2 * x₀ - x) (𝓝 x₀) (𝓝 x₀) := by
  simpa [show 2 * x₀ - x₀ = x₀ by ring] using
    (tendsto_const_nhds (x := 2 * x₀)).sub (tendsto_id (x := 𝓝 x₀))

private lemma tendsto_reflect_Ioi_Iio (x₀ : ℝ) :
    Tendsto (fun x : ℝ ↦ 2 * x₀ - x) (𝓝[>] x₀) (𝓝[<] x₀) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((tendsto_reflect_nhds x₀).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ hx ↦ by change 2 * x₀ - _ < x₀; linarith [mem_Ioi.mp hx])

private lemma tendsto_reflect_Iio_Ioi (x₀ : ℝ) :
    Tendsto (fun x : ℝ ↦ 2 * x₀ - x) (𝓝[<] x₀) (𝓝[>] x₀) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((tendsto_reflect_nhds x₀).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ hx ↦ by change x₀ < 2 * x₀ - _; linarith [mem_Iio.mp hx])

private lemma hasDerivAt_reflect_comp {y : ℝ → ℝ} {x₀ x : ℝ}
    (hy : DifferentiableAt ℝ y (2 * x₀ - x)) :
    HasDerivAt (fun t ↦ y (2 * x₀ - t)) (-deriv y (2 * x₀ - x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * x₀ - t) (-1) x := by
    simpa using (hasDerivAt_const x (2 * x₀)).fun_sub (hasDerivAt_id' x)
  simpa [Function.comp_def] using hy.hasDerivAt.comp x hlin

private lemma hasFDerivAt_reflect_fst {H : ℝ × ℝ → ℝ} {x₀ y₀ p q : ℝ}
    (hdH : HasFDerivAt H (linCLM p q) (x₀, y₀)) :
    HasFDerivAt (fun z : ℝ × ℝ ↦ H (2 * x₀ - z.1, z.2)) (linCLM (-p) q) (x₀, y₀) := by
  have h1 : HasFDerivAt (fun z : ℝ × ℝ ↦ 2 * x₀ - z.1) (-ContinuousLinearMap.fst ℝ ℝ ℝ) (x₀, y₀) :=
    by simpa using (hasFDerivAt_const (2 * x₀) (x₀, y₀)).fun_sub hasFDerivAt_fst
  have hc := ((Prod.ext (by ring) rfl : (2 * x₀ - x₀, y₀) = (x₀, y₀)) ▸ hdH).comp (x₀, y₀)
    (h1.prodMk hasFDerivAt_snd)
  rwa [show linCLM (-p) q = (linCLM p q).comp
    ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) by ext <;> simp]

private lemma hasFDerivAt_reflect_fst_neg {H : ℝ × ℝ → ℝ} {x₀ y₀ p q : ℝ}
    (hdH : HasFDerivAt H (linCLM p q) (x₀, y₀)) :
    HasFDerivAt (fun z : ℝ × ℝ ↦ -H (2 * x₀ - z.1, z.2)) (linCLM p (-q)) (x₀, y₀) := by
  have h := (hasFDerivAt_reflect_fst hdH).fun_neg
  rwa [show linCLM p (-q) = -linCLM (-p) q by ext <;> simp]

private lemma contDiffAt_reflect_fst {H : ℝ × ℝ → ℝ} {x₀ y₀ : ℝ} (hH : ContDiffAt ℝ 2 H (x₀, y₀)) :
    ContDiffAt ℝ 2 (fun z : ℝ × ℝ ↦ H (2 * x₀ - z.1, z.2)) (x₀, y₀) :=
  (show ContDiffAt ℝ 2 H (2 * x₀ - x₀, y₀) by rwa [show 2 * x₀ - x₀ = x₀ by ring]).comp (x₀, y₀)
    ((contDiffAt_const.sub contDiffAt_fst).prodMk contDiffAt_snd)

private lemma reflect_slope_Iio_to_Ioi {x₀ y₀ m : ℝ} {y : ℝ → ℝ}
    (hsl : Tendsto (fun x ↦ (y x - y₀) / (x - x₀)) (𝓝[<] x₀) (𝓝 m)) :
    Tendsto (fun x ↦ (y (2 * x₀ - x) - y₀) / (x - x₀)) (𝓝[>] x₀) (𝓝 (-m)) :=
  (hsl.comp (tendsto_reflect_Ioi_Iio x₀)).neg.congr fun x ↦ by
    simp only [Function.comp_apply, show 2 * x₀ - x - x₀ = -(x - x₀) by ring, div_neg, neg_neg]

private lemma reflect_sol_Iio_to_Ioi {F G : ℝ × ℝ → ℝ} {x₀ : ℝ} {y : ℝ → ℝ}
    (hsol : ∀ᶠ x in 𝓝[<] x₀, DifferentiableAt ℝ y x ∧ G (x, y x) * deriv y x = F (x, y x)) :
    ∀ᶠ x in 𝓝[>] x₀, DifferentiableAt ℝ (fun t ↦ y (2 * x₀ - t)) x ∧
      G (2 * x₀ - x, y (2 * x₀ - x)) * deriv (fun t ↦ y (2 * x₀ - t)) x =
        -F (2 * x₀ - x, y (2 * x₀ - x)) :=
  ((tendsto_reflect_Ioi_Iio x₀).eventually hsol).mono fun x hx ↦
    let hd := hasDerivAt_reflect_comp hx.1
    ⟨hd.differentiableAt, by rw [hd.deriv]; linarith [hx.2]⟩

private lemma hasFDerivAt_reflect_snd {H : ℝ × ℝ → ℝ} {x₀ y₀ p q : ℝ}
    (hdH : HasFDerivAt H (linCLM p q) (x₀, y₀)) :
    HasFDerivAt (fun z : ℝ × ℝ ↦ H (z.1, 2 * y₀ - z.2)) (linCLM p (-q)) (x₀, y₀) := by
  have h2 : HasFDerivAt (fun z : ℝ × ℝ ↦ 2 * y₀ - z.2) (-ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀) :=
    by simpa using (hasFDerivAt_const (2 * y₀) (x₀, y₀)).fun_sub hasFDerivAt_snd
  have hc := ((Prod.ext rfl (by ring) : (x₀, 2 * y₀ - y₀) = (x₀, y₀)) ▸ hdH).comp (x₀, y₀)
    (hasFDerivAt_fst.prodMk h2)
  rwa [show linCLM p (-q) = (linCLM p q).comp
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)) by ext <;> simp]

private lemma contDiffAt_reflect_snd {H : ℝ × ℝ → ℝ} {x₀ y₀ : ℝ} (hH : ContDiffAt ℝ 2 H (x₀, y₀)) :
    ContDiffAt ℝ 2 (fun z : ℝ × ℝ ↦ H (z.1, 2 * y₀ - z.2)) (x₀, y₀) :=
  (show ContDiffAt ℝ 2 H (x₀, 2 * y₀ - y₀) by rwa [show 2 * y₀ - y₀ = y₀ by ring]).comp (x₀, y₀)
    (contDiffAt_fst.prodMk (contDiffAt_const.sub contDiffAt_snd))

private lemma not_forall_deriv_ge_div_Ioc {q : ℝ → ℝ} {u₀ L κ : ℝ} (hu₀ : 0 < u₀) (hκ : 0 < κ)
    (hdiff : ∀ u ∈ Ioc 0 u₀, DifferentiableAt ℝ q u) (hL : ∀ u ∈ Ioc 0 u₀, L ≤ q u)
    (hge : ∀ u ∈ Ioc 0 u₀, κ / u ≤ deriv q u) : False := by
  have hg_mono : MonotoneOn (fun u ↦ q u - κ * Real.log u) (Ioc 0 u₀) :=
    monotoneOn_of_deriv_nonneg (convex_Ioc 0 u₀)
      (fun u hu ↦ ((hdiff u hu).continuousAt.sub
        (continuousAt_const.mul (Real.continuousAt_log hu.1.ne'))).continuousWithinAt)
      (fun u hu ↦ ((hdiff u (interior_subset hu)).sub
        ((Real.differentiableAt_log
          (interior_subset hu).1.ne').const_mul κ)).differentiableWithinAt)
      (fun u hu ↦ by
        have hu' := interior_subset hu
        have hl : HasDerivAt (fun t ↦ κ * Real.log t) (κ / u) u := by
          simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hu'.1.ne').const_mul κ
        rw [((hdiff u hu').hasDerivAt.fun_sub hl).deriv]; linarith [hge u hu'])
  let u : ℝ := min (u₀ / 2) (Real.exp ((L - q u₀ + κ * Real.log u₀ - 1) / κ))
  have hu_pos : 0 < u := lt_min (half_pos hu₀) (Real.exp_pos _)
  have hu_le : u ≤ u₀ := (min_le_left _ _).trans (by linarith)
  have hmono := hg_mono ⟨hu_pos, hu_le⟩ ⟨hu₀, le_rfl⟩ hu_le
  have hmul : κ * Real.log u ≤ L - q u₀ + κ * Real.log u₀ - 1 := by
    have hlog : Real.log u ≤ (L - q u₀ + κ * Real.log u₀ - 1) / κ := by
      simpa [Real.log_exp] using Real.log_le_log hu_pos (min_le_right _ _)
    have := mul_le_mul_of_nonneg_left hlog hκ.le; rwa [mul_div_cancel₀ _ hκ.ne'] at this
  linarith [hL u ⟨hu_pos, hu_le⟩]

private lemma lt_of_deriv_pos_on_Ioc {q : ℝ → ℝ} {u₀ M : ℝ}
    (hdiff : ∀ u ∈ Ioc 0 u₀, DifferentiableAt ℝ q u) (hinit : q u₀ < M)
    (hpos : ∀ u ∈ Ioc 0 u₀, q u = M → 0 < deriv q u) : ∀ u ∈ Ioc 0 u₀, q u < M := by
  intro u₁ hu₁; by_contra hle; push Not at hle
  have hcont : ContinuousOn q (Icc u₁ u₀) := fun t ht ↦
    (hdiff t ⟨hu₁.1.trans_le ht.1, ht.2⟩).continuousAt.continuousWithinAt
  have hS : IsCompact (Icc u₁ u₀ ∩ q ⁻¹' Ici M) := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨t₀, ht₀, hmax⟩ := hS.exists_isMaxOn ⟨u₁, ⟨le_rfl, hu₁.2⟩, hle⟩ continuousOn_id
  have ht₀_lt : t₀ < u₀ := lt_of_le_of_ne ht₀.1.2 fun h ↦ absurd (h ▸ ht₀.2) (not_le_of_gt hinit)
  have ht₀_mem : t₀ ∈ Ioc 0 u₀ := ⟨hu₁.1.trans_le ht₀.1.1, ht₀.1.2⟩
  have hlt_r : ∀ t ∈ Ioo t₀ u₀, q t < M := fun t ht ↦ by
    by_contra hge; push Not at hge
    exact not_lt_of_ge (hmax ⟨⟨ht₀.1.1.trans ht.1.le, ht.2.le⟩, hge⟩) ht.1
  have hqt₀ : q t₀ = M := le_antisymm
    (le_of_tendsto ((hdiff t₀ ht₀_mem).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨u₀, ht₀_lt, fun t ht ↦ (hlt_r t ht).le⟩)) ht₀.2
  have hlim : Tendsto (fun t ↦ (q t - q t₀) / (t - t₀)) (𝓝[>] t₀) (𝓝 (deriv q t₀)) :=
    ((hasDerivAt_iff_tendsto_slope.mp (hdiff t₀ ht₀_mem).hasDerivAt).mono_left
      (nhdsWithin_mono t₀ fun _ ht ↦ ne_of_gt ht)).congr fun t ↦ by simp [slope_def_field]
  linarith [le_of_tendsto hlim (mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨u₀, ht₀_lt, fun t ht ↦
    div_nonpos_of_nonpos_of_nonneg (by linarith [hlt_r t ht, hqt₀]) (sub_pos.mpr ht.1).le⟩),
    hpos t₀ ht₀_mem hqt₀]

private lemma eventually_lt_of_deriv_ge_div_Ioc {q : ℝ → ℝ} {u₀ M L κ : ℝ}
    (hu₀ : 0 < u₀) (hκ : 0 < κ) (hdiff : ∀ u ∈ Ioc 0 u₀, DifferentiableAt ℝ q u)
    (hL : ∀ u ∈ Ioc 0 u₀, L ≤ q u) (hge : ∀ u ∈ Ioc 0 u₀, M ≤ q u → κ / u ≤ deriv q u) :
    ∃ u₁ ∈ Ioc 0 u₀, ∀ u ∈ Ioc 0 u₁, q u < M := by
  have hex : ∃ u₁ ∈ Ioc 0 u₀, q u₁ < M := by
    by_contra hall; push Not at hall
    exact not_forall_deriv_ge_div_Ioc hu₀ hκ hdiff hL fun u hu ↦ hge u hu (hall u hu)
  obtain ⟨u₁, hu₁, hqu₁⟩ := hex
  exact ⟨u₁, hu₁, lt_of_deriv_pos_on_Ioc (fun u hu ↦ hdiff u ⟨hu.1, hu.2.trans hu₁.2⟩) hqu₁
    (fun u hu hq ↦ (div_pos hκ hu.1).trans_le (hge u ⟨hu.1, hu.2.trans hu₁.2⟩ hq.ge))⟩

private lemma forall_lt_of_deriv_le_neg_div_Ioc {q : ℝ → ℝ} {u₀ M R κ : ℝ}
    (hκ : 0 < κ) (hdiff : ∀ u ∈ Ioc 0 u₀, DifferentiableAt ℝ q u)
    (hR : ∀ u ∈ Ioc 0 u₀, q u ≤ R) (hle : ∀ u ∈ Ioc 0 u₀, M ≤ q u → deriv q u ≤ -κ / u) :
    ∀ u ∈ Ioc 0 u₀, q u < M := by
  intro ua hua; by_contra hge; push Not at hge
  have hstay : ∀ u ∈ Ioc 0 ua, M ≤ q u := fun u₁ hu₁ ↦ by
    by_contra hlt; push Not at hlt
    have hcont : ContinuousOn q (Icc u₁ ua) := fun t ht ↦
      (hdiff t ⟨hu₁.1.trans_le ht.1, ht.2.trans hua.2⟩).continuousAt.continuousWithinAt
    have hS : IsCompact (Icc u₁ ua ∩ q ⁻¹' Ici M) := isCompact_Icc.of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
    obtain ⟨t₀, ht₀, hmin⟩ := hS.exists_isMinOn ⟨ua, ⟨hu₁.2, le_rfl⟩, hge⟩ continuousOn_id
    have hu₁_lt : u₁ < t₀ := lt_of_le_of_ne ht₀.1.1 fun h ↦ absurd (h ▸ ht₀.2) (not_le_of_gt hlt)
    have ht₀_mem : t₀ ∈ Ioc 0 u₀ := ⟨hu₁.1.trans_le ht₀.1.1, ht₀.1.2.trans hua.2⟩
    have hqt₀ : M ≤ q t₀ := ht₀.2
    have hlim : Tendsto (fun t ↦ (q t - q t₀) / (t - t₀)) (𝓝[<] t₀) (𝓝 (deriv q t₀)) :=
      ((hasDerivAt_iff_tendsto_slope.mp (hdiff t₀ ht₀_mem).hasDerivAt).mono_left
        (nhdsWithin_mono t₀ fun _ ht ↦ ne_of_lt ht)).congr fun t ↦ by simp [slope_def_field]
    have hnonneg : ∀ᶠ t in 𝓝[<] t₀, 0 ≤ (q t - q t₀) / (t - t₀) :=
      mem_nhdsLT_iff_exists_Ioo_subset.mpr ⟨u₁, hu₁_lt, fun t ht ↦ by
        have hqt : q t < M := by
          by_contra hqge; push Not at hqge
          exact not_lt_of_ge (hmin ⟨⟨ht.1.le, ht.2.le.trans ht₀.1.2⟩, hqge⟩) ht.2
        exact div_nonneg_of_nonpos (by linarith only [hqt, hqt₀]) (sub_neg.mpr ht.2).le⟩
    linarith [ge_of_tendsto hlim hnonneg,
      (hle t₀ ht₀_mem hqt₀).trans_lt (div_neg_of_neg_of_pos (neg_lt_zero.mpr hκ) ht₀_mem.1)]
  exact not_forall_deriv_ge_div_Ioc (q := fun u ↦ -q u) (L := -R) hua.1 hκ
    (fun u hu ↦ (hdiff u ⟨hu.1, hu.2.trans hua.2⟩).neg)
    (fun u hu ↦ neg_le_neg (hR u ⟨hu.1, hu.2.trans hua.2⟩))
    (fun u hu ↦ by
      rw [deriv.fun_neg]
      have h1 := hle u ⟨hu.1, hu.2.trans hua.2⟩ (hstay u hu)
      rw [neg_div] at h1; linarith)

private lemma deriv_rpow_mul_sq {w : ℝ → ℝ} {p u : ℝ} (hu : 0 < u) (hw : DifferentiableAt ℝ w u) :
    HasDerivAt (fun t ↦ t ^ (2 * p) * w t ^ 2)
      (2 * u ^ (2 * p - 1) * (u * deriv w u * w u + p * w u ^ 2)) u := by
  convert (Real.hasDerivAt_rpow_const (p := 2 * p) (Or.inl hu.ne')).fun_mul
    (by simpa [pow_one] using hw.hasDerivAt.fun_pow 2) using 1
  rw [show u ^ (2 * p) = u ^ (2 * p - 1) * u by rw [← Real.rpow_add_one hu.ne', sub_add_cancel]]
  ring

end LocalHelpers

/-! ### 2. Planar Node Invariant-Curve Dichotomy -/

section NodeDichotomy

private lemma node_blowup_nonpersist {q w : ℝ → ℝ} {u₂ m₂ δ₀ α B : ℝ} (hu₂ : 0 < u₂) (hα : 0 < α)
    (hw_ev : ∀ u ∈ Ioc 0 u₂, DifferentiableAt ℝ w u ∧ w u ≠ 0 ∧ |w u| ≤ B ∧
      (|q u - m₂| ≤ δ₀ → u * deriv w u * w u ≤ -α * w u ^ 2)) :
    ∃ u_star ∈ Ioc 0 u₂, ¬ |q u_star - m₂| ≤ δ₀ := by
  by_contra hall; push Not at hall
  let E : ℝ → ℝ := fun u ↦ u ^ (2 * α) * w u ^ 2
  have hE_anti : AntitoneOn E (Ioc 0 u₂) := antitoneOn_of_deriv_nonpos (convex_Ioc 0 u₂)
    (fun u hu ↦ ((Real.continuousAt_rpow_const _ _ (Or.inl hu.1.ne')).mul
      ((hw_ev u hu).1.continuousAt.pow 2)).continuousWithinAt)
    (fun u hu ↦ ((Real.differentiableAt_rpow_const_of_ne (2 * α) (interior_subset hu).1.ne').mul
      ((hw_ev u (interior_subset hu)).1.pow 2)).differentiableWithinAt)
    (fun u hu ↦ by
      have hu' := interior_subset hu
      rw [(deriv_rpow_mul_sq hu'.1 (hw_ev u hu').1).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg zero_le_two (Real.rpow_pos_of_pos hu'.1 _).le)
        (by linarith only [(hw_ev u hu').2.2.2 (hall u hu')]))
  have hpos_E : 0 < E u₂ :=
    mul_pos (Real.rpow_pos_of_pos hu₂ _) (sq_pos_of_ne_zero (hw_ev u₂ ⟨hu₂, le_rfl⟩).2.1)
  have hB2 : 0 < B ^ 2 + 1 := by positivity
  let u_s : ℝ := min (u₂ / 2) ((E u₂ / (B ^ 2 + 1)) ^ (1 / (2 * α)))
  have hus_pos : 0 < u_s := lt_min (half_pos hu₂) (Real.rpow_pos_of_pos (div_pos hpos_E hB2) _)
  have hus_le : u_s ≤ u₂ := (min_le_left _ _).trans (by linarith only [hu₂])
  have hpow_le : u_s ^ (2 * α) ≤ E u₂ / (B ^ 2 + 1) := by
    have h1 := Real.rpow_le_rpow hus_pos.le (min_le_right _ _) (by positivity : 0 ≤ 2 * α)
    rwa [← Real.rpow_mul (div_pos hpos_E hB2).le, one_div_mul_cancel (by positivity),
      Real.rpow_one] at h1
  have hw_sq : w u_s ^ 2 ≤ B ^ 2 := by
    have := (hw_ev u_s ⟨hus_pos, hus_le⟩).2.2.1; nlinarith [sq_abs (w u_s), abs_nonneg (w u_s)]
  have hE_lt : E u_s < E u₂ :=
    calc u_s ^ (2 * α) * w u_s ^ 2 ≤ (E u₂ / (B ^ 2 + 1)) * B ^ 2 :=
          mul_le_mul hpow_le hw_sq (sq_nonneg _) (div_pos hpos_E hB2).le
      _ < (E u₂ / (B ^ 2 + 1)) * (B ^ 2 + 1) :=
          mul_lt_mul_of_pos_left (by linarith only) (div_pos hpos_E hB2)
      _ = E u₂ := div_mul_cancel₀ _ hB2.ne'
  linarith only [hE_anti ⟨hus_pos, hus_le⟩ ⟨hu₂, le_rfl⟩ hus_le, hE_lt]

private lemma node_secant_ode_Ioi {F G : ℝ × ℝ → ℝ} {x₀ y₀ a b c d m₁ m₂ L R cab M : ℝ}
    (hF : ContDiffAt ℝ 2 F (x₀, y₀)) (hG : ContDiffAt ℝ 2 G (x₀, y₀))
    (hF0 : F (x₀, y₀) = 0) (hG0 : G (x₀, y₀) = 0)
    (hdG : HasFDerivAt G (linCLM a b) (x₀, y₀)) (hdF : HasFDerivAt F (linCLM c d) (x₀, y₀))
    (hm₁ : b * m₁ ^ 2 + (a - d) * m₁ - c = 0) (hvieta : b * (m₁ + m₂) = d - a)
    (hcab : 0 < cab) (hcab_le : ∀ s ∈ Icc L R, cab ≤ |a + b * s|) (hM1 : 1 ≤ M)
    (hLR_M : ∀ s ∈ Icc L R, |s| ≤ M) {y : ℝ → ℝ}
    (hy_sol : ∀ᶠ x in 𝓝[>] x₀, DifferentiableAt ℝ y x ∧ G (x, y x) * deriv y x = F (x, y x))
    (hy_mem : ∀ᶠ x in 𝓝[>] x₀, (y x - y₀) / (x - x₀) ∈ Icc L R) :
    ∃ Cq ≥ 0, ∀ᶠ u in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (fun t ↦ (y (x₀ + t) - y₀) / t) u ∧
      (y (x₀ + u) - y₀) / u ∈ Icc L R ∧
      |u * deriv (fun t ↦ (y (x₀ + t) - y₀) / t) u -
        (-b * ((y (x₀ + u) - y₀) / u - m₁) * ((y (x₀ + u) - y₀) / u - m₂)) /
          (a + b * ((y (x₀ + u) - y₀) / u))| ≤ Cq * u := by
  have hq_abs : ∀ᶠ x in 𝓝[>] x₀, |(y x - y₀) / (x - x₀)| ≤ M := hy_mem.mono fun _ h ↦ hLR_M _ h
  obtain ⟨CF, _, hFbd⟩ := eventually_div_sub_lin_bound_Ioi hF hF0 hdF hM1 hq_abs
  obtain ⟨CG, _, hGbd⟩ := eventually_div_sub_lin_bound_Ioi hG hG0 hdG hM1 hq_abs
  refine ⟨(CF + CG * ((|c| + |d| * M) / cab + M)) * (2 / cab), by positivity, ?_⟩
  have hadd := tendsto_const_add_Ioi x₀
  filter_upwards [self_mem_nhdsWithin, eventually_mul_le_Ioi (C := CG) (half_pos hcab),
    hadd.eventually hy_sol, hadd.eventually hy_mem, hadd.eventually hFbd, hadd.eventually hGbd]
    with u hu hsm hsol hmem hFb hGb
  have hu0 : 0 < u := hu
  let q : ℝ → ℝ := fun t ↦ (y (x₀ + t) - y₀) / t
  have hq_mem : q u ∈ Icc L R := by simpa [q, add_sub_cancel_left] using hmem
  have hFrem : |F (x₀ + u, y (x₀ + u)) / u - (c + d * q u)| ≤ CF * u := by
    simpa [q, add_sub_cancel_left] using hFb
  have hGrem : |G (x₀ + u, y (x₀ + u)) / u - (a + b * q u)| ≤ CG * u := by
    simpa [q, add_sub_cancel_left] using hGb
  have hy_d : HasDerivAt (fun t ↦ y (x₀ + t) - y₀) (deriv y (x₀ + u)) u := by
    simpa [Function.comp_def, mul_one] using
      (hsol.1.hasDerivAt.comp u ((hasDerivAt_id' u).const_add x₀)).sub_const y₀
  refine ⟨hy_d.differentiableAt.div differentiableAt_id hu0.ne', hq_mem, ?_⟩
  have hq_deriv : u * deriv q u = deriv y (x₀ + u) - q u := by
    rw [(hy_d.fun_div (hasDerivAt_id' u) hu0.ne').deriv]; dsimp only [q]; field_simp [hu0.ne']
  have hab_ge : cab ≤ |a + b * q u| := hcab_le (q u) hq_mem
  have hden_ne : a + b * q u ≠ 0 := abs_pos.mp (hcab.trans_le hab_ge)
  set fu := F (x₀ + u, y (x₀ + u)) / u; set gu := G (x₀ + u, y (x₀ + u)) / u
  have hGu_ge : cab / 2 ≤ |gu| := by
    have := abs_sub_abs_le_abs_sub (a + b * q u) gu
    rw [abs_sub_comm] at this; linarith only [this, hab_ge, hGrem, hsm]
  have hGu_ne : gu ≠ 0 := abs_pos.mp ((half_pos hcab).trans_le hGu_ge)
  have hdy_eq : deriv y (x₀ + u) = fu / gu := by
    dsimp only [fu, gu]
    rw [div_div_div_cancel_right₀ hu0.ne', ← hsol.2,
      mul_div_cancel_left₀ _ fun h0 ↦ hGu_ne (by simp [gu, h0])]
  have hpoly : (c + d * q u) / (a + b * q u) - q u =
      (-b * (q u - m₁) * (q u - m₂)) / (a + b * q u) := by
    have hbm : b * m₁ * m₂ = -c := by have h := congrArg (m₁ * ·) hvieta; linarith only [hm₁, h]
    rw [div_sub' hden_ne]; congr 1
    calc (c + d * q u) - (a + b * q u) * q u = -b * q u ^ 2 + (d - a) * q u + c := by ring
      _ = -b * q u ^ 2 + b * (m₁ + m₂) * q u - b * m₁ * m₂ := by rw [hvieta, hbm]; ring
      _ = -b * (q u - m₁) * (q u - m₂) := by ring
  have hdiff_id : u * deriv q u - (-b * (q u - m₁) * (q u - m₂)) / (a + b * q u) =
      ((fu - (c + d * q u)) - ((c + d * q u) / (a + b * q u)) * (gu - (a + b * q u))) / gu := by
    rw [hq_deriv, hdy_eq, ← hpoly, sub_sub_sub_cancel_right, eq_div_iff hGu_ne, sub_mul,
      div_mul_cancel₀ _ hGu_ne]
    linarith only [div_mul_cancel₀ (c + d * q u) hden_ne]
  have hcd_le : |(c + d * q u) / (a + b * q u)| ≤ (|c| + |d| * M) / cab + M := by
    have h1 : |c + d * q u| ≤ |c| + |d| * M :=
      (abs_add_le _ _).trans (by rw [abs_mul]; gcongr; exact hLR_M _ hq_mem)
    rw [abs_div]; exact (div_le_div₀ (by positivity) h1 hcab hab_ge).trans (by linarith only [hM1])
  have hnum_le : |(fu - (c + d * q u)) - ((c + d * q u) / (a + b * q u)) * (gu - (a + b * q u))| ≤
      (CF + CG * ((|c| + |d| * M) / cab + M)) * u := by
    calc _ ≤ |fu - (c + d * q u)| + |(c + d * q u) / (a + b * q u)| * |gu - (a + b * q u)| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ CF * u + ((|c| + |d| * M) / cab + M) * (CG * u) := by gcongr
      _ = _ := by ring
  rw [hdiff_id, abs_div]
  calc _ ≤ ((CF + CG * ((|c| + |d| * M) / cab + M)) * u) / (cab / 2) :=
        div_le_div₀ (by positivity) hnum_le (half_pos hcab) hGu_ge
    _ = (CF + CG * ((|c| + |d| * M) / cab + M)) * (2 / cab) * u := by ring

private lemma node_fast_repulsion_Ioi {F G : ℝ × ℝ → ℝ} {x₀ y₀ a b c d m₂ L R cab M α : ℝ}
    (hF : ContDiffAt ℝ 2 F (x₀, y₀)) (hG : ContDiffAt ℝ 2 G (x₀, y₀))
    (hF0 : F (x₀, y₀) = 0) (hG0 : G (x₀, y₀) = 0)
    (hdG : HasFDerivAt G (linCLM a b) (x₀, y₀)) (hdF : HasFDerivAt F (linCLM c d) (x₀, y₀))
    (hm₂ : b * m₂ ^ 2 + (a - d) * m₂ - c = 0) (hlam₂_ne : a + b * m₂ ≠ 0)
    (hval_rat : (d - b * m₂) / (a + b * m₂) - 1 < -2 * α) (hα : 0 < α)
    (hcab : 0 < cab) (hcab_le : ∀ s ∈ Icc L R, cab ≤ |a + b * s|) (hM1 : 1 ≤ M)
    (hLR_M : ∀ s ∈ Icc L R, |s| ≤ M) (hm₂_M : |m₂| + 1 ≤ M) {ψ y : ℝ → ℝ}
    (hψ_slope : Tendsto (fun x ↦ (ψ x - y₀) / (x - x₀)) (𝓝[>] x₀) (𝓝 m₂))
    (hψ_sol : ∀ᶠ x in 𝓝[>] x₀, DifferentiableAt ℝ ψ x ∧ G (x, ψ x) * deriv ψ x = F (x, ψ x))
    (hy_sol : ∀ᶠ x in 𝓝[>] x₀, DifferentiableAt ℝ y x ∧ G (x, y x) * deriv y x = F (x, y x))
    (hy_ne : ∀ᶠ x in 𝓝[>] x₀, y x ≠ ψ x)
    (hy_mem : ∀ᶠ x in 𝓝[>] x₀, (y x - y₀) / (x - x₀) ∈ Icc L R) :
    ∃ η > 0, ∀ᶠ u in 𝓝[>] (0 : ℝ),
      DifferentiableAt ℝ (fun t ↦ (y (x₀ + t) - ψ (x₀ + t)) / t) u ∧
      (y (x₀ + u) - ψ (x₀ + u)) / u ≠ 0 ∧ |(y (x₀ + u) - ψ (x₀ + u)) / u| ≤ 2 * M ∧
      (|(y (x₀ + u) - y₀) / u - m₂| < η →
        u * deriv (fun t ↦ (y (x₀ + t) - ψ (x₀ + t)) / t) u *
          ((y (x₀ + u) - ψ (x₀ + u)) / u) ≤ -α * ((y (x₀ + u) - ψ (x₀ + u)) / u) ^ 2) := by
  have hcont_rat : ContinuousAt (fun p : ℝ × ℝ ↦ (d - b * p.1) / (a + b * p.2)) (m₂, m₂) :=
    (continuousAt_const.sub (continuousAt_const.mul continuousAt_fst)).div
      (continuousAt_const.add (continuousAt_const.mul continuousAt_snd)) hlam₂_ne
  obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp hcont_rat (α / 2) (half_pos hα)
  have hq_abs : ∀ᶠ x in 𝓝[>] x₀, |(y x - y₀) / (x - x₀)| ≤ M := hy_mem.mono fun _ h ↦ hLR_M _ h
  have hψ_deriv :=
    tendsto_deriv_of_tendsto_slope_Ioi hF hG hF0 hG0 hdG hdF hm₂ hlam₂_ne hψ_slope hψ_sol
  have hψ_abs : ∀ᶠ x in 𝓝[>] x₀, |(ψ x - y₀) / (x - x₀)| ≤ M :=
    (eventually_slope_abs_le_of_tendsto hψ_slope).mono fun _ h ↦ h.trans hm₂_M
  have hψ_dabs : ∀ᶠ x in 𝓝[>] x₀, |deriv ψ x| ≤ M :=
    (hψ_deriv.eventually (Metric.ball_mem_nhds m₂ zero_lt_one)).mono fun x hx ↦ by
      rw [Real.dist_eq] at hx; linarith only [abs_sub_abs_le_abs_sub (deriv ψ x) m₂, hx, hm₂_M]
  obtain ⟨CG, _, hGbd⟩ := eventually_div_sub_lin_bound_Ioi hG hG0 hdG hM1 hq_abs
  obtain ⟨Cdiff, _, hdiff_bd⟩ := eventually_diff_ode_bound_Ioi hF hG hdG hdF hM1 hq_abs
    hψ_abs hψ_dabs hy_sol hψ_sol
  refine ⟨η, hη, ?_⟩
  have hadd := tendsto_const_add_Ioi x₀
  filter_upwards [self_mem_nhdsWithin, hadd.eventually hy_sol, hadd.eventually hψ_sol,
    hadd.eventually hy_ne, hadd.eventually hy_mem, hadd.eventually hq_abs, hadd.eventually hψ_abs,
    hadd.eventually hψ_dabs, hadd.eventually hdiff_bd, hadd.eventually hGbd,
    (hadd.eventually (hψ_deriv.eventually (Metric.ball_mem_nhds m₂ hη))).mono
      fun _ h ↦ by rwa [Real.dist_eq] at h,
    eventually_mul_le_Ioi (C := CG) (half_pos hcab),
    eventually_mul_le_Ioi (C := 2 * (|d| + |b| * M) * CG / cab ^ 2 + 2 * Cdiff / cab)
      (half_pos hα)]
    with u hu hsy hsψ hne hmem hqM hψM hdψM hdbd hGb hψcl hs1 hs2
  have hu0 : 0 < u := hu
  let q : ℝ := (y (x₀ + u) - y₀) / u
  let w : ℝ → ℝ := fun t ↦ (y (x₀ + t) - ψ (x₀ + t)) / t
  have hv_d : HasDerivAt (fun t ↦ y (x₀ + t) - ψ (x₀ + t))
      (deriv (fun t ↦ y t - ψ t) (x₀ + u)) u := by
    rw [deriv_fun_sub hsy.1 hsψ.1]
    simpa [Function.comp_def, mul_one] using
      (hsy.1.hasDerivAt.comp u ((hasDerivAt_id' u).const_add x₀)).fun_sub
        (hsψ.1.hasDerivAt.comp u ((hasDerivAt_id' u).const_add x₀))
  have hw_ne : w u ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) hu0.ne'
  refine ⟨hv_d.differentiableAt.div differentiableAt_id hu0.ne', hw_ne, ?_, fun hqcl ↦ ?_⟩
  · change |w u| ≤ 2 * M
    rw [show w u = (y (x₀ + u) - y₀) / u - (ψ (x₀ + u) - y₀) / u by dsimp only [w]; ring]
    have h1 : |(y (x₀ + u) - y₀) / u| ≤ M := by simpa [add_sub_cancel_left] using hqM
    have h2 : |(ψ (x₀ + u) - y₀) / u| ≤ M := by simpa [add_sub_cancel_left] using hψM
    exact (abs_sub _ _).trans (by linarith only [h1, h2])
  · have hq_mem : q ∈ Icc L R := by simpa [q, add_sub_cancel_left] using hmem
    have hGrem : |G (x₀ + u, y (x₀ + u)) / u - (a + b * q)| ≤ CG * u := by
      simpa [q, add_sub_cancel_left] using hGb
    have hab_ge : cab ≤ |a + b * q| := hcab_le q hq_mem
    have hden_ne : a + b * q ≠ 0 := abs_pos.mp (hcab.trans_le hab_ge)
    have hGu_ge : cab / 2 ≤ |G (x₀ + u, y (x₀ + u)) / u| := by
      have := abs_sub_abs_le_abs_sub (a + b * q) (G (x₀ + u, y (x₀ + u)) / u)
      rw [abs_sub_comm] at this; linarith only [this, hab_ge, hGrem, hs1]
    have hGu_ne : G (x₀ + u, y (x₀ + u)) / u ≠ 0 := abs_pos.mp ((half_pos hcab).trans_le hGu_ge)
    have hGx_ne : G (x₀ + u, y (x₀ + u)) ≠ 0 := fun h0 ↦ hGu_ne (by simp [h0])
    have hw_deriv : u * deriv w u = deriv (fun t ↦ y t - ψ t) (x₀ + u) - w u := by
      rw [(hv_d.fun_div (hasDerivAt_id' u) hu0.ne').deriv]; dsimp only [w]; field_simp [hu0.ne']
    let Rv : ℝ := G (x₀ + u, y (x₀ + u)) * deriv (fun t ↦ y t - ψ t) (x₀ + u) -
      (d - b * deriv ψ (x₀ + u)) * (y (x₀ + u) - ψ (x₀ + u))
    have hRv : |Rv| ≤ Cdiff * u * |y (x₀ + u) - ψ (x₀ + u)| := by
      simpa [Rv, add_sub_cancel_left] using hdbd
    have hratio : u * deriv w u / w u =
        ((d - b * deriv ψ (x₀ + u)) / (G (x₀ + u, y (x₀ + u)) / u) - 1) +
          Rv / (G (x₀ + u, y (x₀ + u)) * w u) := by
      have hdv : deriv (fun t ↦ y t - ψ t) (x₀ + u) =
          ((d - b * deriv ψ (x₀ + u)) * (y (x₀ + u) - ψ (x₀ + u)) + Rv) /
            G (x₀ + u, y (x₀ + u)) := by rw [eq_div_iff hGx_ne]; dsimp only [Rv]; ring
      rw [hw_deriv, hdv]; dsimp only [w] at hw_ne ⊢; field_simp [hGx_ne, hu0.ne', hw_ne]; ring
    have hrat_close : |(d - b * deriv ψ (x₀ + u)) / (a + b * q) - (d - b * m₂) / (a + b * m₂)| <
        α / 2 := by
      have hmem : ((deriv ψ (x₀ + u), q) : ℝ × ℝ) ∈ ball (m₂, m₂) η := by
        rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt hψcl hqcl
      simpa [Real.dist_eq] using hη_ball hmem
    have hrat_diff : |(d - b * deriv ψ (x₀ + u)) / (G (x₀ + u, y (x₀ + u)) / u) -
        (d - b * deriv ψ (x₀ + u)) / (a + b * q)| ≤ 2 * (|d| + |b| * M) * CG / cab ^ 2 * u := by
      rw [show (d - b * deriv ψ (x₀ + u)) / (G (x₀ + u, y (x₀ + u)) / u) -
          (d - b * deriv ψ (x₀ + u)) / (a + b * q) =
          (d - b * deriv ψ (x₀ + u)) * ((a + b * q) - G (x₀ + u, y (x₀ + u)) / u) /
            ((G (x₀ + u, y (x₀ + u)) / u) * (a + b * q)) by field_simp [hGu_ne, hden_ne],
        abs_div, abs_mul, abs_mul, abs_sub_comm (a + b * q)]
      have h1 : |d - b * deriv ψ (x₀ + u)| ≤ |d| + |b| * M :=
        (abs_sub _ _).trans (by rw [abs_mul]; gcongr)
      calc _ ≤ ((|d| + |b| * M) * (CG * u)) / (cab ^ 2 / 2) :=
            div_le_div₀ (by positivity) (mul_le_mul h1 hGrem (abs_nonneg _) (by positivity))
              (by positivity) (by nlinarith)
        _ = 2 * (|d| + |b| * M) * CG / cab ^ 2 * u := by ring
    have hRv_bd : |Rv / (G (x₀ + u, y (x₀ + u)) * w u)| ≤ 2 * Cdiff / cab * u := by
      rw [abs_div, abs_mul]
      have hnum : |Rv| ≤ Cdiff * u * (u * |w u|) := by
        have : |y (x₀ + u) - ψ (x₀ + u)| = u * |w u| := by
          dsimp only [w]; rw [abs_div, abs_of_pos hu0, mul_div_cancel₀ _ hu0.ne']
        rwa [← this]
      have hden_ge : cab / 2 * (u * |w u|) ≤ |G (x₀ + u, y (x₀ + u))| * |w u| := by
        rw [show |G (x₀ + u, y (x₀ + u))| = |G (x₀ + u, y (x₀ + u)) / u| * u by
          rw [abs_div, abs_of_pos hu0, div_mul_cancel₀ _ hu0.ne']]
        nlinarith [hGu_ge, mul_nonneg hu0.le (abs_nonneg (w u))]
      calc _ ≤ (Cdiff * u * (u * |w u|)) / (cab / 2 * (u * |w u|)) :=
            div_le_div₀ (by positivity) hnum (mul_pos (half_pos hcab)
              (mul_pos hu0 (abs_pos.mpr hw_ne))) hden_ge
        _ = 2 * Cdiff / cab * u := by field_simp [hcab.ne', hu0.ne', (abs_pos.mpr hw_ne).ne']
    have hratio_le : u * deriv w u / w u ≤ -α := by
      rw [hratio]
      linarith only [(abs_lt.mp hrat_close).2, hval_rat, (abs_le.mp hrat_diff).2,
        (abs_le.mp hRv_bd).2, show _ + _ ≤ α / 2 by rwa [← add_mul]]
    have hmul := mul_le_mul_of_nonneg_right hratio_le (sq_nonneg (w u))
    rwa [show u * deriv w u / w u * w u ^ 2 = u * deriv w u * w u by field_simp [hw_ne]] at hmul

private lemma tendsto_slope_of_planarNode_invariantCurve_Ioi_lt
    {F G : ℝ × ℝ → ℝ} {x₀ y₀ a b c d m₁ m₂ L R : ℝ}
    (hF : ContDiffAt ℝ 2 F (x₀, y₀)) (hG : ContDiffAt ℝ 2 G (x₀, y₀))
    (hF0 : F (x₀, y₀) = 0) (hG0 : G (x₀, y₀) = 0)
    (hdG : HasFDerivAt G (linCLM a b) (x₀, y₀)) (hdF : HasFDerivAt F (linCLM c d) (x₀, y₀))
    (hm₁ : b * m₁ ^ 2 + (a - d) * m₁ - c = 0) (hlam₁ : a + b * m₁ ≠ 0)
    (hm₂ : b * m₂ ^ 2 + (a - d) * m₂ - c = 0) (hlt : m₁ < m₂)
    (hbeta : 1 < (a + b * m₂) / (a + b * m₁))
    (hm₁_mem : m₁ ∈ Icc L R) (hm₂_mem : m₂ ∈ Icc L R)
    (hden : ∀ s ∈ Icc L R, a + b * s ≠ 0) {ψ y : ℝ → ℝ}
    (hψ_slope : Tendsto (fun x ↦ (ψ x - y₀) / (x - x₀)) (𝓝[>] x₀) (𝓝 m₂))
    (hψ_sol : ∀ᶠ x in 𝓝[>] x₀, DifferentiableAt ℝ ψ x ∧ G (x, ψ x) * deriv ψ x = F (x, ψ x))
    (hy_sol : ∀ᶠ x in 𝓝[>] x₀, DifferentiableAt ℝ y x ∧ G (x, y x) * deriv y x = F (x, y x))
    (hy_ne : ∀ᶠ x in 𝓝[>] x₀, y x ≠ ψ x)
    (hy_mem : ∀ᶠ x in 𝓝[>] x₀, (y x - y₀) / (x - x₀) ∈ Icc L R) :
    Tendsto (fun x ↦ (y x - y₀) / (x - x₀)) (𝓝[>] x₀) (𝓝 m₁) := by
  have hvieta : b * (m₁ + m₂) = d - a := by
    have hdiff : (m₂ - m₁) * (b * (m₁ + m₂) + (a - d)) = 0 := by linarith only [hm₁, hm₂]
    linarith only [(mul_eq_zero.mp hdiff).resolve_left (sub_pos.mpr hlt).ne']
  have hlam₂_ne : a + b * m₂ ≠ 0 := hden m₂ hm₂_mem
  have hb_ratio_pos : 0 < b / (a + b * m₁) := pos_of_mul_pos_left (by
    rw [show (b / (a + b * m₁)) * (m₂ - m₁) = (a + b * m₂) / (a + b * m₁) - 1 by
      field_simp [hlam₁]; ring]; exact sub_pos.mpr hbeta) (sub_pos.mpr hlt).le
  have hb_pos : ∀ s ∈ Icc L R, 0 < b / (a + b * s) := fun s hs ↦ by
    have hsame : 0 < (a + b * s) * (a + b * m₁) := by
      by_contra hle; push Not at hle
      obtain ⟨t, ht, ht0⟩ := intermediate_value_uIcc
        (((continuous_const.add (continuous_const.mul continuous_id)).mul
          continuous_const).continuousOn :
          ContinuousOn (fun t ↦ (a + b * t) * (a + b * m₁)) (uIcc s m₁))
        (mem_uIcc.mpr (Or.inl ⟨(lt_of_le_of_ne hle (mul_ne_zero (hden s hs) hlam₁)).le,
          (mul_self_pos.mpr hlam₁).le⟩))
      exact mul_ne_zero (hden t (uIcc_subset_Icc hs hm₁_mem ht)) hlam₁ ht0
    rw [show b / (a + b * s) = (b / (a + b * m₁)) * ((a + b * m₁) ^ 2 /
      ((a + b * s) * (a + b * m₁))) by field_simp [hlam₁, hden s hs]]
    exact mul_pos hb_ratio_pos (div_pos (sq_pos_of_ne_zero hlam₁) hsame)
  obtain ⟨s₀, hs₀, hmin_ab⟩ := (isCompact_Icc : IsCompact (Icc L R)).exists_isMinOn ⟨m₁, hm₁_mem⟩
    ((continuous_const.add (continuous_const.mul continuous_id)).abs.continuousOn :
      ContinuousOn (fun s : ℝ ↦ |a + b * s|) (Icc L R))
  set cab : ℝ := |a + b * s₀|
  have hcab : 0 < cab := abs_pos.mpr (hden s₀ hs₀)
  let M : ℝ := max (max |L| |R|) |m₂| + 1
  have hM1 : 1 ≤ M := by linarith only [abs_nonneg m₂, le_max_right (max |L| |R|) |m₂|]
  have hLR_M : ∀ s ∈ Icc L R, |s| ≤ M := fun s hs ↦ by
    have h1 : |s| ≤ max |L| |R| := abs_le.mpr
      ⟨by linarith only [neg_abs_le L, le_max_left |L| |R|, hs.1],
       by linarith only [le_abs_self R, le_max_right |L| |R|, hs.2]⟩
    linarith only [h1, le_max_left (max |L| |R|) |m₂|]
  have hMab_pos : 0 < |a| + |b| * M := lt_of_lt_of_le hcab
    ((abs_add_le _ _).trans (by rw [abs_mul]; gcongr; exact hLR_M s₀ hs₀))
  obtain ⟨κ₀, hκ₀_def⟩ : ∃ κ₀, κ₀ = |b| / (|a| + |b| * M) := ⟨_, rfl⟩
  have hκ₀ : 0 < κ₀ :=
    hκ₀_def ▸ div_pos (abs_pos.mpr fun h0 ↦ by simp [h0] at hb_ratio_pos) hMab_pos
  have hb_ge : ∀ s ∈ Icc L R, κ₀ ≤ b / (a + b * s) := fun s hs ↦ by
    rw [hκ₀_def, ← abs_of_pos (hb_pos s hs), abs_div]
    exact div_le_div_of_nonneg_left (abs_nonneg b) (abs_pos.mpr (hden s hs))
      ((abs_add_le _ _).trans (by rw [abs_mul]; gcongr; exact hLR_M s hs))
  obtain ⟨r_inv, hr_def⟩ : ∃ r_inv, r_inv = 1 / ((a + b * m₂) / (a + b * m₁)) := ⟨_, rfl⟩
  have hr_lt : r_inv < 1 := hr_def ▸ (div_lt_one (zero_lt_one.trans hbeta)).mpr hbeta
  obtain ⟨α, hα3⟩ : ∃ α, 3 * α = 1 - r_inv := ⟨(1 - r_inv) / 3, by ring⟩
  have hα : 0 < α := by linarith only [hr_lt, hα3]
  have hval_rat : (d - b * m₂) / (a + b * m₂) - 1 < -2 * α := by
    have h1β : (d - b * m₂) / (a + b * m₂) = r_inv := by
      rw [show d - b * m₂ = a + b * m₁ by linarith only [hvieta], hr_def]
      field_simp [hlam₁, hlam₂_ne]
    rw [h1β]; linarith only [hα, hα3]
  obtain ⟨Cq, hCq, hq_ode⟩ := node_secant_ode_Ioi hF hG hF0 hG0 hdG hdF hm₁ hvieta hcab
    (fun s hs ↦ hmin_ab hs) hM1 hLR_M hy_sol hy_mem
  obtain ⟨η, hη, hw_ev⟩ := node_fast_repulsion_Ioi hF hG hF0 hG0 hdG hdF hm₂ hlam₂_ne hval_rat hα
    hcab (fun s hs ↦ hmin_ab hs) hM1 hLR_M
    (by linarith only [le_max_right (max |L| |R|) |m₂|]) hψ_slope hψ_sol hy_sol hy_ne hy_mem
  obtain ⟨d₃, hd₃_eq⟩ : ∃ d₃, 3 * d₃ = m₂ - m₁ := ⟨(m₂ - m₁) / 3, by ring⟩
  have hd₃_pos : 0 < d₃ := by linarith only [hlt, hd₃_eq]
  obtain ⟨δ₀, hδ₀_def⟩ : ∃ δ₀, δ₀ = min d₃ (η / 2) := ⟨_, rfl⟩
  have hδ₀ : 0 < δ₀ := hδ₀_def ▸ lt_min hd₃_pos (half_pos hη)
  have hδ_le : δ₀ ≤ d₃ := hδ₀_def ▸ min_le_left _ _
  have hδ_lt_η : δ₀ < η := hδ₀_def ▸ (min_le_right _ _).trans_lt (half_lt_self hη)
  obtain ⟨u₀, hu₀, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hq_ode.and hw_ev)
  let q : ℝ → ℝ := fun u ↦ (y (x₀ + u) - y₀) / u
  have hderiv_lb : ∀ u ∈ Ioo 0 u₀, ∀ p r κ : ℝ, 0 ≤ p → p ≤ q u - m₁ → 0 ≤ r → r ≤ m₂ - q u →
      2 * κ = κ₀ * p * r → Cq * u ≤ κ → κ ≤ u * deriv q u :=
      fun u hu p r κ hp hps hr hrs hκ2 hCu ↦ by
    have hc := (hIoo hu).1
    have hG : κ₀ * p * r ≤ (-b * (q u - m₁) * (q u - m₂)) / (a + b * q u) := by
      rw [show (-b * (q u - m₁) * (q u - m₂)) / (a + b * q u) =
        (b / (a + b * q u)) * ((q u - m₁) * (m₂ - q u)) by ring, mul_assoc]
      exact mul_le_mul (hb_ge _ hc.2.1) (mul_le_mul hps hrs hr (hp.trans hps))
        (by positivity) (hb_pos _ hc.2.1).le
    have hode1 : -(Cq * u) ≤ u * deriv q u - (-b * (q u - m₁) * (q u - m₂)) / (a + b * q u) :=
      (abs_le.mp hc.2.2).1
    linarith only [hode1, hG, hCu, hκ2]
  have hderiv_ub : ∀ u ∈ Ioo 0 u₀, ∀ p r κ : ℝ, 0 ≤ p → 0 ≤ r →
      (p ≤ q u - m₁ ∧ r ≤ q u - m₂ ∨ p ≤ m₁ - q u ∧ r ≤ m₂ - q u) →
      2 * κ = κ₀ * p * r → Cq * u ≤ κ → u * deriv q u ≤ -κ := fun u hu p r κ hp hr hpr hκ2 hCu ↦ by
    have hc := (hIoo hu).1
    have hprod : p * r ≤ (q u - m₁) * (q u - m₂) := by
      rcases hpr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mul_le_mul h1 h2 hr (hp.trans h1)
      · rw [show (q u - m₁) * (q u - m₂) = (m₁ - q u) * (m₂ - q u) by ring]
        exact mul_le_mul h1 h2 hr (hp.trans h1)
    have hG : (-b * (q u - m₁) * (q u - m₂)) / (a + b * q u) ≤ -(κ₀ * p * r) := by
      rw [show (-b * (q u - m₁) * (q u - m₂)) / (a + b * q u) =
        -((b / (a + b * q u)) * ((q u - m₁) * (q u - m₂))) by ring]
      linarith only [mul_le_mul (hb_ge _ hc.2.1) hprod (mul_nonneg hp hr) (hb_pos _ hc.2.1).le]
    have hode2 : u * deriv q u - (-b * (q u - m₁) * (q u - m₂)) / (a + b * q u) ≤ Cq * u :=
      (abs_le.mp hc.2.2).2
    linarith only [hode2, hG, hCu, hκ2]
  obtain ⟨κ_A, hκ_A2⟩ : ∃ κ_A, 2 * κ_A = κ₀ * (m₂ - m₁ + δ₀) * δ₀ :=
    ⟨κ₀ * (m₂ - m₁ + δ₀) * δ₀ / 2, by ring⟩
  obtain ⟨κ_C1, hκ_C12⟩ : ∃ κ_C1, 2 * κ_C1 = κ₀ * d₃ * δ₀ := ⟨κ₀ * d₃ * δ₀ / 2, by ring⟩
  have hκ_A : 0 < κ_A := by
    have : 0 < κ₀ * (m₂ - m₁ + δ₀) * δ₀ := mul_pos (mul_pos hκ₀ (by linarith only [hlt, hδ₀])) hδ₀
    linarith only [hκ_A2, this]
  have hκ_C1 : 0 < κ_C1 := by
    have : 0 < κ₀ * d₃ * δ₀ := by positivity
    linarith only [hκ_C12, this]
  let u_A : ℝ := min (u₀ / 2) (min κ_A κ_C1 / (Cq + 1))
  have hu_A : 0 < u_A :=
    lt_min (half_pos hu₀) (div_pos (lt_min hκ_A hκ_C1) (by linarith only [hCq]))
  have hu_A_lt : u_A < u₀ := (min_le_left _ _).trans_lt (half_lt_self hu₀)
  have hstepA : ∀ u ∈ Ioc 0 u_A, q u < m₂ + δ₀ :=
    forall_lt_of_deriv_le_neg_div_Ioc hκ_A
      (fun u hu ↦ (hIoo ⟨hu.1, hu.2.trans_lt hu_A_lt⟩).1.1)
      (fun u hu ↦ (hIoo ⟨hu.1, hu.2.trans_lt hu_A_lt⟩).1.2.1.2)
      (fun u hu hge ↦ by
        rw [le_div_iff₀ hu.1, mul_comm]
        exact hderiv_ub u ⟨hu.1, hu.2.trans_lt hu_A_lt⟩ (m₂ - m₁ + δ₀) δ₀ κ_A
          (by linarith only [hlt, hδ₀]) hδ₀.le
          (Or.inl ⟨by linarith only [hge], by linarith only [hge]⟩) hκ_A2
          ((mul_le_of_le_div_add_one hCq hu.1 (hu.2.trans (min_le_right _ _))).trans
            (min_le_left _ _)))
  obtain ⟨u_s, hu_s, hnot_cl⟩ := node_blowup_nonpersist hu_A hα
    (fun u hu ↦ let hw := (hIoo ⟨hu.1, hu.2.trans_lt hu_A_lt⟩).2
      ⟨hw.1, hw.2.1, hw.2.2.1, fun hcl ↦ hw.2.2.2 (hcl.trans_lt hδ_lt_η)⟩)
  have hqu_s : q u_s < m₂ - δ₀ := by
    have hltA := hstepA u_s hu_s
    by_contra hge; push Not at hge
    exact hnot_cl (abs_le.mpr ⟨by linarith only [hge], by linarith only [hltA]⟩)
  have hstay_below : ∀ u ∈ Ioc 0 u_s, q u < m₂ - δ₀ :=
    lt_of_deriv_pos_on_Ioc (fun u hu ↦ (hIoo ⟨hu.1, hu.2.trans_lt (hu_s.2.trans_lt hu_A_lt)⟩).1.1)
      hqu_s fun u hu hqeq ↦ pos_of_mul_pos_right (hκ_C1.trans_le
        (hderiv_lb u ⟨hu.1, hu.2.trans_lt (hu_s.2.trans_lt hu_A_lt)⟩ d₃ δ₀ κ_C1 hd₃_pos.le
          (by linarith only [hqeq, hδ_le, hd₃_eq, hd₃_pos]) hδ₀.le (by linarith only [hqeq]) hκ_C12
          ((mul_le_of_le_div_add_one hCq hu.1 ((hu.2.trans hu_s.2).trans (min_le_right _ _))).trans
            (min_le_right _ _)))) hu.1.le
  have hq_lim : Tendsto q (𝓝[>] 0) (𝓝 m₁) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨ε₂, hε₂_eq⟩ : ∃ ε₂, 2 * ε₂ = ε := ⟨ε / 2, by ring⟩
    have hε₂ : 0 < ε₂ := by linarith only [hε, hε₂_eq]
    obtain ⟨ε', hε'_def⟩ : ∃ ε', ε' = min ε₂ d₃ := ⟨_, rfl⟩
    have hε' : 0 < ε' := hε'_def ▸ lt_min hε₂ hd₃_pos
    have hε'_le : ε' ≤ d₃ := hε'_def ▸ min_le_right _ _
    have hε'_le2 : ε' ≤ ε₂ := hε'_def ▸ min_le_left _ _
    obtain ⟨κ_ε, hκε2⟩ : ∃ κ_ε, 2 * κ_ε = κ₀ * ε' * δ₀ := ⟨κ₀ * ε' * δ₀ / 2, by ring⟩
    have hκ_ε : 0 < κ_ε := by
      have : 0 < κ₀ * ε' * δ₀ := by positivity
      linarith only [hκε2, this]
    let u_ε : ℝ := min u_s (κ_ε / (Cq + 1))
    have hu_ε : 0 < u_ε := lt_min hu_s.1 (div_pos hκ_ε (by linarith only [hCq]))
    have hsub : ∀ u ∈ Ioc 0 u_ε, u ∈ Ioo 0 u₀ := fun u hu ↦
      ⟨hu.1, hu.2.trans_lt ((min_le_left _ _).trans_lt (hu_s.2.trans_lt hu_A_lt))⟩
    obtain ⟨u₁, hu₁, hupper⟩ := eventually_lt_of_deriv_ge_div_Ioc (q := q) (M := m₁ + ε') (L := L)
      hu_ε hκ_ε (fun u hu ↦ (hIoo (hsub u hu)).1.1) (fun u hu ↦ (hIoo (hsub u hu)).1.2.1.1)
      (fun u hu hge ↦ by
        have hsb := hstay_below u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
        rw [div_le_iff₀ hu.1, mul_comm]
        exact hderiv_lb u (hsub u hu) ε' δ₀ κ_ε hε'.le (by linarith only [hge]) hδ₀.le
          (by linarith only [hsb]) hκε2
          (mul_le_of_le_div_add_one hCq hu.1 (hu.2.trans (min_le_right _ _))))
    obtain ⟨u₂, hu₂, hlower⟩ := eventually_lt_of_deriv_ge_div_Ioc (q := fun u ↦ -q u)
      (M := -(m₁ - ε')) (L := -R) hu_ε hκ_ε (fun u hu ↦ (hIoo (hsub u hu)).1.1.neg)
      (fun u hu ↦ neg_le_neg (hIoo (hsub u hu)).1.2.1.2)
      (fun u hu hge ↦ by
        rw [deriv.fun_neg, div_le_iff₀ hu.1, mul_comm]
        have h1 : ε' ≤ m₁ - q u := by linarith only [hge]
        have hub := hderiv_ub u (hsub u hu) ε' δ₀ κ_ε hε'.le hδ₀.le
          (Or.inr ⟨h1, by linarith only [h1, hε', hε'_le, hδ_le, hd₃_eq]⟩) hκε2
          (mul_le_of_le_div_add_one hCq hu.1 (hu.2.trans (min_le_right _ _)))
        linarith only [hub])
    refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨min u₁ u₂, lt_min hu₁.1 hu₂.1, fun u hu ↦ ?_⟩
    have h1 := hupper u ⟨hu.1, hu.2.le.trans (min_le_left _ _)⟩
    have h2 := hlower u ⟨hu.1, hu.2.le.trans (min_le_right _ _)⟩
    change dist (q u) m₁ < ε
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith only [h2, hε₂, hε₂_eq, hε'_le2], by linarith only [h1, hε₂, hε₂_eq, hε'_le2]⟩
  exact (hq_lim.comp (tendsto_sub_self_Ioi_within x₀)).congr fun x ↦ by simp [q, add_sub_cancel]

/-- **Right-sided planar node invariant-curve dichotomy.** -/
theorem tendsto_slope_of_planarNode_invariantCurve_Ioi
    {F G : ℝ × ℝ → ℝ} {x₀ y₀ a b c d m₁ m₂ L R : ℝ}
    (hF : ContDiffAt ℝ 2 F (x₀, y₀)) (hG : ContDiffAt ℝ 2 G (x₀, y₀))
    (hF0 : F (x₀, y₀) = 0) (hG0 : G (x₀, y₀) = 0)
    (hdG : HasFDerivAt G
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hdF : HasFDerivAt F
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hm₁ : b * m₁ ^ 2 + (a - d) * m₁ - c = 0) (hlam₁ : a + b * m₁ ≠ 0)
    (hm₂ : b * m₂ ^ 2 + (a - d) * m₂ - c = 0) (hne : m₂ ≠ m₁)
    (hbeta : 1 < (a + b * m₂) / (a + b * m₁))
    (hm₁_mem : m₁ ∈ Icc L R) (hm₂_mem : m₂ ∈ Icc L R)
    (hden : ∀ s ∈ Icc L R, a + b * s ≠ 0) {ψ y : ℝ → ℝ}
    (hψ_slope : Tendsto (fun x ↦ (ψ x - y₀) / (x - x₀)) (𝓝[>] x₀) (𝓝 m₂))
    (hψ_sol : ∀ᶠ x in 𝓝[>] x₀, DifferentiableAt ℝ ψ x ∧ G (x, ψ x) * deriv ψ x = F (x, ψ x))
    (hy_sol : ∀ᶠ x in 𝓝[>] x₀, DifferentiableAt ℝ y x ∧ G (x, y x) * deriv y x = F (x, y x))
    (hy_ne : ∀ᶠ x in 𝓝[>] x₀, y x ≠ ψ x)
    (hy_mem : ∀ᶠ x in 𝓝[>] x₀, (y x - y₀) / (x - x₀) ∈ Icc L R) :
    Tendsto (fun x ↦ (y x - y₀) / (x - x₀)) (𝓝[>] x₀) (𝓝 m₁) ∧
      Tendsto (deriv y) (𝓝[>] x₀) (𝓝 m₁) := by
  have hslope : Tendsto (fun x ↦ (y x - y₀) / (x - x₀)) (𝓝[>] x₀) (𝓝 m₁) := by
    rcases lt_or_gt_of_ne hne.symm with hlt | hgt
    · exact tendsto_slope_of_planarNode_invariantCurve_Ioi_lt hF hG hF0 hG0 hdG hdF hm₁ hlam₁
        hm₂ hlt hbeta hm₁_mem hm₂_mem hden hψ_slope hψ_sol hy_sol hy_ne hy_mem
    · have hFd : HasFDerivAt (fun z : ℝ × ℝ ↦ -F (z.1, 2 * y₀ - z.2)) (linCLM (-c) d) (x₀, y₀) := by
        convert (hasFDerivAt_reflect_snd hdF).fun_neg using 1; ext <;> simp
      have hsol_r : ∀ {u : ℝ → ℝ},
          (∀ᶠ x in 𝓝[>] x₀, DifferentiableAt ℝ u x ∧ G (x, u x) * deriv u x = F (x, u x)) →
          ∀ᶠ x in 𝓝[>] x₀, DifferentiableAt ℝ (fun t ↦ 2 * y₀ - u t) x ∧
            G (x, 2 * y₀ - (2 * y₀ - u x)) * deriv (fun t ↦ 2 * y₀ - u t) x =
              -F (x, 2 * y₀ - (2 * y₀ - u x)) := fun {u} hsu ↦ hsu.mono fun x hx ↦ by
        have hd : HasDerivAt (fun t ↦ 2 * y₀ - u t) (-deriv u x) x := by
          simpa using (hasDerivAt_const x (2 * y₀)).fun_sub hx.1.hasDerivAt
        exact ⟨hd.differentiableAt, by
          rw [hd.deriv, show 2 * y₀ - (2 * y₀ - u x) = u x by ring]; linarith only [hx.2]⟩
      have hres := tendsto_slope_of_planarNode_invariantCurve_Ioi_lt
        (contDiffAt_reflect_snd hF).neg (contDiffAt_reflect_snd hG)
        (by simp [show 2 * y₀ - y₀ = y₀ by ring, hF0])
        (by simp [show 2 * y₀ - y₀ = y₀ by ring, hG0]) (hasFDerivAt_reflect_snd hdG) hFd
        (by linarith only [hm₁]) (by simpa [mul_neg, neg_mul] using hlam₁)
        (by linarith only [hm₂]) (neg_lt_neg hgt) (by simpa [mul_neg, neg_mul] using hbeta)
        ⟨neg_le_neg hm₁_mem.2, neg_le_neg hm₁_mem.1⟩ ⟨neg_le_neg hm₂_mem.2, neg_le_neg hm₂_mem.1⟩
        (fun s hs ↦ by
          simpa [mul_neg, neg_mul] using hden (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
        (hψ_slope.neg.congr fun x ↦ by ring) (hsol_r hψ_sol) (hsol_r hy_sol)
        (hy_ne.mono fun x hx h ↦ hx (by linarith only [h]))
        (hy_mem.mono fun x hx ↦ by
          rw [show (2 * y₀ - y x - y₀) / (x - x₀) = -((y x - y₀) / (x - x₀)) by ring]
          exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩)
      exact (neg_neg m₁ ▸ hres.neg).congr fun x ↦ by ring
  exact ⟨hslope, tendsto_deriv_of_tendsto_slope_Ioi hF hG hF0 hG0 hdG hdF hm₁ hlam₁ hslope hy_sol⟩

/-- **Left-sided planar node invariant-curve dichotomy.** -/
theorem tendsto_slope_of_planarNode_invariantCurve_Iio
    {F G : ℝ × ℝ → ℝ} {x₀ y₀ a b c d m₁ m₂ L R : ℝ}
    (hF : ContDiffAt ℝ 2 F (x₀, y₀)) (hG : ContDiffAt ℝ 2 G (x₀, y₀))
    (hF0 : F (x₀, y₀) = 0) (hG0 : G (x₀, y₀) = 0)
    (hdG : HasFDerivAt G
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hdF : HasFDerivAt F
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hm₁ : b * m₁ ^ 2 + (a - d) * m₁ - c = 0) (hlam₁ : a + b * m₁ ≠ 0)
    (hm₂ : b * m₂ ^ 2 + (a - d) * m₂ - c = 0) (hne : m₂ ≠ m₁)
    (hbeta : 1 < (a + b * m₂) / (a + b * m₁))
    (hm₁_mem : m₁ ∈ Icc L R) (hm₂_mem : m₂ ∈ Icc L R)
    (hden : ∀ s ∈ Icc L R, a + b * s ≠ 0) {ψ y : ℝ → ℝ}
    (hψ_slope : Tendsto (fun x ↦ (ψ x - y₀) / (x - x₀)) (𝓝[<] x₀) (𝓝 m₂))
    (hψ_sol : ∀ᶠ x in 𝓝[<] x₀, DifferentiableAt ℝ ψ x ∧ G (x, ψ x) * deriv ψ x = F (x, ψ x))
    (hy_sol : ∀ᶠ x in 𝓝[<] x₀, DifferentiableAt ℝ y x ∧ G (x, y x) * deriv y x = F (x, y x))
    (hy_ne : ∀ᶠ x in 𝓝[<] x₀, y x ≠ ψ x)
    (hy_mem : ∀ᶠ x in 𝓝[<] x₀, (y x - y₀) / (x - x₀) ∈ Icc L R) :
    Tendsto (fun x ↦ (y x - y₀) / (x - x₀)) (𝓝[<] x₀) (𝓝 m₁) ∧
      Tendsto (deriv y) (𝓝[<] x₀) (𝓝 m₁) := by
  have hy_m : ∀ᶠ x in 𝓝[>] x₀, (y (2 * x₀ - x) - y₀) / (x - x₀) ∈ Icc (-R) (-L) :=
    ((tendsto_reflect_Ioi_Iio x₀).eventually hy_mem).mono fun x hx ↦ by
      rw [show (y (2 * x₀ - x) - y₀) / (x - x₀) = -((y (2 * x₀ - x) - y₀) / (2 * x₀ - x - x₀)) by
        rw [show 2 * x₀ - x - x₀ = -(x - x₀) by ring, div_neg, neg_neg]]
      exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
  obtain ⟨hsl, hder⟩ := tendsto_slope_of_planarNode_invariantCurve_Ioi
    (contDiffAt_reflect_fst hF).neg (contDiffAt_reflect_fst hG)
    (by simp [show 2 * x₀ - x₀ = x₀ by ring, hF0])
    (by simp [show 2 * x₀ - x₀ = x₀ by ring, hG0])
    (hasFDerivAt_reflect_fst hdG) (hasFDerivAt_reflect_fst_neg hdF)
    (by linarith only [hm₁]) (by intro h; exact hlam₁ (by linarith only [h]))
    (by linarith only [hm₂]) (neg_inj.not.mpr hne)
    (by rw [show -a + b * (-m₂) = -(a + b * m₂) by ring,
      show -a + b * (-m₁) = -(a + b * m₁) by ring, neg_div_neg_eq]; exact hbeta)
    ⟨neg_le_neg hm₁_mem.2, neg_le_neg hm₁_mem.1⟩ ⟨neg_le_neg hm₂_mem.2, neg_le_neg hm₂_mem.1⟩
    (fun s hs h0 ↦ hden (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by linarith [h0]))
    (reflect_slope_Iio_to_Ioi hψ_slope) (reflect_sol_Iio_to_Ioi hψ_sol)
    (reflect_sol_Iio_to_Ioi hy_sol) ((tendsto_reflect_Ioi_Iio x₀).eventually hy_ne) hy_m
  refine ⟨(neg_neg m₁ ▸ (hsl.comp (tendsto_reflect_Iio_Ioi x₀)).neg).congr fun x ↦ by
      simp only [Function.comp_apply, show 2 * x₀ - (2 * x₀ - x) = x by ring,
        show 2 * x₀ - x - x₀ = -(x - x₀) by ring, div_neg, neg_neg],
    (neg_neg m₁ ▸ (hder.comp (tendsto_reflect_Iio_Ioi x₀)).neg).congr' (hy_sol.mono fun x hx ↦ ?_)⟩
  have hd : HasDerivAt (fun t ↦ y (2 * x₀ - t)) (-deriv y x) (2 * x₀ - x) := by
    simpa [show 2 * x₀ - (2 * x₀ - x) = x by ring] using
      hasDerivAt_reflect_comp (y := y) (x₀ := x₀) (x := 2 * x₀ - x) (by
        simpa [show 2 * x₀ - (2 * x₀ - x) = x by ring] using hx.1)
  rw [Function.comp_apply, hd.deriv, neg_neg]

end NodeDichotomy

end ODE

end
