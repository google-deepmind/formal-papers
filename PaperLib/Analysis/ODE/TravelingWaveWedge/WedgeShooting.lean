module

public import PaperLib.Analysis.ODE.TravelingWaveWedge.Basic

import PaperLib.Analysis.ODE.GlobalLipschitzFlow
import PaperLib.Analysis.ODE.TravelingWaveWedge.EquilibriumManifold
import PaperLib.Analysis.ODE.TravelingWaveWedge.WedgeDynamics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Two-Dimensional Brouwer Shooting for Huang's Supercritical Traveling-Wave Wedge

This module proves the strictly supercritical case `4 * d * g (u₁, 0) < c ^ 2` of Huang's
four-dimensional traveling-wave wedge orbit theorem under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), using a two-dimensional Brouwer fixed-point shooting
contradiction on the unit square `[0, 1] × [0, 1]`.

## Main results

* `PaperLib.ODE.huang_predatorPrey_wedge_orbit_strict`: existence of a global traveling-wave
  trajectory `Φ : ℝ → ℝ × ℝ × ℝ × ℝ` of `ODE.travWave4DField` confined to Huang's wedge box
  `a ≤ X ≤ u₁`, `0 < W ≤ 2 * huangWedgeSlope c d * W₀`, `W / 2 ≤ Z ≤ huangWedgeSlope c d * W`,
  with uniformly bounded `Y`-coordinate and `Φ t → (u₁, u₁, 0, 0)` as `t → -∞`.

## References

* W. Huang, *A geometric approach in the study of traveling wave solutions for some classes of
  non-monotone reaction–diffusion systems*, J. Differential Equations **260**(3) (2016),
  2190–2224, doi:10.1016/j.jde.2015.09.060.
* Subrata Dey, S Ghorai, Malay Banerjee, *Analytical detection of stationary and dynamic
  patterns in a prey-predator model with reproductive Allee effect in prey growth*,
  arXiv:2302.02582 (2023) (source licensed under CC0 1.0).
-/

public section

open Filter Metric Set Topology

noncomputable section

namespace PaperLib.ODE

open _root_.ODE

private abbrev E4 := ℝ × ℝ × ℝ × ℝ

private lemma coord_dist_le_E4 (q q' : E4) :
    |q.1 - q'.1| ≤ dist q q' ∧ |q.2.2.1 - q'.2.2.1| ≤ dist q q' ∧
      |q.2.2.2 - q'.2.2.2| ≤ dist q q' := by
  have h1 : dist q.1 q'.1 ≤ dist q q' := by rw [Prod.dist_eq]; exact le_max_left _ _
  have h2 : dist q.2.2 q'.2.2 ≤ dist q q' :=
    (by rw [Prod.dist_eq]; exact le_max_right _ _ : dist q.2.2 q'.2.2 ≤ dist q.2 q'.2).trans
      (by rw [Prod.dist_eq]; exact le_max_right _ _)
  exact ⟨by rwa [← Real.dist_eq],
    by rw [← Real.dist_eq]; exact (by rw [Prod.dist_eq]; exact le_max_left _ _ : dist _ _ ≤
      _).trans h2,
    by rw [← Real.dist_eq]; exact (by rw [Prod.dist_eq]; exact le_max_right _ _ : dist _ _ ≤
      _).trans h2⟩

/-! ### 1. Pure 2D Brouwer Square Exit Contradiction -/

private lemma brouwer_square_exit_contradiction {E : ℝ × ℝ → ℝ × ℝ}
    (hE_cont : ContinuousOn E (Icc 0 1 ×ˢ Icc 0 1))
    (hE_mem : ∀ u ∈ Icc 0 1 ×ˢ Icc 0 1, E u ∈ Icc 0 1 ×ˢ Icc 0 1)
    (hE_bdry : ∀ u ∈ Icc 0 1 ×ˢ Icc 0 1, (E u).1 = 0 ∨ (E u).1 = 1 ∨ (E u).2 = 0 ∨ (E u).2 = 1)
    (hE_left : ∀ u ∈ Icc 0 1 ×ˢ Icc 0 1, u.1 = 0 → (E u).1 < 1)
    (hE_right : ∀ u ∈ Icc 0 1 ×ˢ Icc 0 1, u.1 = 1 → (E u).1 = 1)
    (hE_bot : ∀ u ∈ Icc 0 1 ×ˢ Icc 0 1, u.2 = 0 → (E u).2 = 0)
    (hE_top : ∀ u ∈ Icc 0 1 ×ˢ Icc 0 1, u.2 = 1 → (E u).2 = 1) : False := by
  let C : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  let f : ℝ × ℝ → ℝ × ℝ := fun u ↦ (1 - (E u).1, 1 - (E u).2)
  have hf_cont : ContinuousOn f C :=
    (continuousOn_const.sub (continuous_fst.comp_continuousOn hE_cont)).prodMk
      (continuousOn_const.sub (continuous_snd.comp_continuousOn hE_cont))
  have hf_maps : MapsTo f C C := fun u hu ↦ let h := hE_mem u hu
    ⟨⟨by linarith [h.1.2], by linarith [h.1.1]⟩, ⟨by linarith [h.2.2], by linarith [h.2.1]⟩⟩
  obtain ⟨u, hu, hfix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    (isCompact_Icc.prod isCompact_Icc) ((convex_Icc 0 1).prod (convex_Icc 0 1))
    ⟨(0, 0), by simp [C]⟩ hf_cont hf_maps
  have h1 : 1 - (E u).1 = u.1 := congrArg Prod.fst hfix
  have h2 : 1 - (E u).2 = u.2 := congrArg Prod.snd hfix
  rcases hE_bdry u hu with h | h | h | h
  · have := hE_right u hu (by linarith); linarith
  · have := hE_left u hu (by linarith); linarith
  · have := hE_top u hu (by linarith); linarith
  · have := hE_bot u hu (by linarith); linarith

/-! ### 2. Local Sign of `F₁` to the Right of `(u₁, 0)` -/

private lemma exists_F1_neg_right_near {F₁ : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {u₁ W_max : ℝ}
    (hW_max : 0 < W_max) (hΩ_open : IsOpen Ω) (hu₁_mem : (u₁, 0) ∈ Ω)
    (hF₁_cd : ContDiffOn ℝ 1 F₁ Ω) (hF₁_deriv : deriv (fun u ↦ F₁ (u, 0)) u₁ < 0)
    (hF₁_right : ∀ W ∈ Ioc 0 W_max, F₁ (u₁, W) < 0) :
    ∃ δ_F > 0, δ_F ≤ W_max ∧ ∀ X ∈ Icc u₁ (u₁ + δ_F), ∀ W ∈ Ioc 0 δ_F, F₁ (X, W) < 0 := by
  have hF₁_diff : ∀ q ∈ Ω, DifferentiableAt ℝ F₁ q := fun q hq ↦
    (hF₁_cd.differentiableOn one_ne_zero q hq).differentiableAt (hΩ_open.mem_nhds hq)
  have hfd_val : fderiv ℝ F₁ (u₁, 0) (1, 0) < 0 := by
    have hd := ((hF₁_diff (u₁, 0) hu₁_mem).hasFDerivAt.comp_hasDerivAt u₁
      ((hasDerivAt_id u₁).prodMk (hasDerivAt_const u₁ (0 : ℝ)))).deriv
    change deriv (fun u ↦ F₁ (u, 0)) u₁ = fderiv ℝ F₁ (u₁, 0) (1, 0) at hd; linarith
  have hfd_cont : ContinuousOn (fun q ↦ fderiv ℝ F₁ q (1, 0)) Ω :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
      (hF₁_cd.continuousOn_fderiv_of_isOpen hΩ_open le_rfl)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp <|
    Filter.inter_mem (hΩ_open.mem_nhds hu₁_mem)
      ((hfd_cont.continuousAt (hΩ_open.mem_nhds hu₁_mem)).preimage_mem_nhds (Iio_mem_nhds hfd_val))
  let δ_F : ℝ := min (r / 2) W_max
  refine ⟨δ_F, lt_min (half_pos hr_pos) hW_max, min_le_right _ _, fun X hX W hW ↦ ?_⟩
  have hW_max_mem : W ∈ Ioc 0 W_max := ⟨hW.1, hW.2.trans (min_le_right _ _)⟩
  rcases eq_or_lt_of_le hX.1 with rfl | hlt
  · exact hF₁_right W hW_max_mem
  · have hball : ∀ s ∈ Icc u₁ X, (s, W) ∈ Metric.ball (u₁, (0 : ℝ)) r := fun s hs ↦ by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero,
        abs_of_nonneg (sub_nonneg.mpr hs.1), abs_of_pos hW.1]
      have hδ_lt : δ_F < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
      exact max_lt (by linarith [hs.2, hX.2]) (hW.2.trans_lt hδ_lt)
    have hderiv : ∀ s ∈ Icc u₁ X,
        HasDerivAt (fun u ↦ F₁ (u, W)) (fderiv ℝ F₁ (s, W) (1, 0)) s := fun s hs ↦
      (hF₁_diff (s, W) (hr_sub (hball s hs)).1).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s W))
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun u ↦ F₁ (u, W))
      (fun s ↦ fderiv ℝ F₁ (s, W) (1, 0)) hlt
      (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hderiv s (Ioo_subset_Icc_self hs))
    have hneg : fderiv ℝ F₁ (ξ, W) (1, 0) < 0 := (hr_sub (hball ξ (Ioo_subset_Icc_self hξ_mem))).2
    rw [hξ_eq, div_neg_iff] at hneg
    have hFX_lt : F₁ (X, W) < F₁ (u₁, W) := by rcases hneg with ⟨_, h1⟩ | ⟨h1, _⟩ <;> linarith
    exact hFX_lt.trans (hF₁_right W hW_max_mem)

/-! ### 3. Predator-Free Invariance and Left-Crossing Neighborhood -/

private lemma clampedFlow_predatorFree {F₁ g : ℝ × ℝ → ℝ} {c d x₀ x₁ w₀ w₁ : ℝ} {K : NNReal}
    (hw₀ : w₀ ≤ 0) (hw₁ : 0 ≤ w₁)
    (hV_lip : LipschitzWith K (clampedTravWave4DField F₁ g c d x₀ x₁ w₀ w₁))
    {p₀ : E4} (hp₀_wz : p₀.2.2.1 = 0 ∧ p₀.2.2.2 = 0) :
    ∀ t : ℝ, (odeFlow (clampedTravWave4DField F₁ g c d x₀ x₁ w₀ w₁) t p₀).2.2.1 = 0 ∧
      (odeFlow (clampedTravWave4DField F₁ g c d x₀ x₁ w₀ w₁) t p₀).2.2.2 = 0 := by
  let V := clampedTravWave4DField F₁ g c d x₀ x₁ w₀ w₁
  let V₂ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (c ^ 2 * (q.1 - q.2), F₁ (clampRect2D x₀ x₁ w₀ w₁ (q.1, 0)))
  have hV_embed : ∀ q : ℝ × ℝ, V (q.1, q.2, 0, 0) = ((V₂ q).1, (V₂ q).2, 0, 0) := fun q ↦ by
    have hcl2 : (clampRect2D x₀ x₁ w₀ w₁ (q.1, 0)).2 = 0 := by
      simp only [clampRect2D_apply, min_eq_right hw₁, max_eq_right hw₀]
    simp only [V, V₂, clampedTravWave4DField_apply, hcl2, sub_self, mul_zero, zero_mul]
  have hV₂_lip : LipschitzWith K V₂ := lipschitzWith_iff_dist_le_mul.mpr fun p q ↦ by
    have h1 := hV_lip.dist_le_mul (p.1, p.2, (0 : ℝ), (0 : ℝ)) (q.1, q.2, (0 : ℝ), (0 : ℝ))
    change dist (V (p.1, p.2, 0, 0)) (V (q.1, q.2, 0, 0)) ≤ _ at h1
    rw [hV_embed p, hV_embed q] at h1
    simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using h1
  let γ₂ : ℝ → ℝ × ℝ := fun t ↦ odeFlow V₂ t (p₀.1, p₀.2.1)
  let γ : ℝ → E4 := fun t ↦ ((γ₂ t).1, (γ₂ t).2, 0, 0)
  have hγ0 : γ 0 = p₀ := by
    have h0 : γ₂ 0 = (p₀.1, p₀.2.1) := odeFlow_zero V₂ (p₀.1, p₀.2.1)
    rcases p₀ with ⟨x, y, w, z⟩; simp only at hp₀_wz; simp only [γ, h0, hp₀_wz.1, hp₀_wz.2]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (V (γ t)) t := fun t ↦ by
    have hd₂ := hasDerivAt_odeFlow hV₂_lip (p₀.1, p₀.2.1) t
    rw [show V (γ t) = ((V₂ (γ₂ t)).1, (V₂ (γ₂ t)).2, 0, 0) from hV_embed (γ₂ t)]
    exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd₂).prodMk
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd₂).prodMk
        ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_const t 0)))
  intro t; rw [← eq_odeFlow_of_hasDerivAt hV_lip hγ0 hγ_deriv t]; exact ⟨rfl, rfl⟩

private lemma exists_left_crossing_ball {V : E4 → E4} {K : NNReal} {a u₁ T₀ : ℝ} {p₀ : E4}
    (hV_lip : LipschitzWith K V) (hT₀ : 0 < T₀) (hcross : (odeFlow V T₀ p₀).1 < a)
    (hlt : ∀ t ∈ Icc 0 T₀, (odeFlow V t p₀).1 < u₁) :
    ∃ η_left > 0, ∀ q : E4, dist q p₀ < η_left →
      (odeFlow V T₀ q).1 < a ∧ ∀ t ∈ Icc 0 T₀, (odeFlow V t q).1 < u₁ := by
  obtain ⟨t_max, ht_max, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT₀.le)
    (continuous_fst.comp (continuous_odeFlow_fst hV_lip p₀)).continuousOn
  let gap1 : ℝ := a - (odeFlow V T₀ p₀).1; let gap2 : ℝ := u₁ - (odeFlow V t_max p₀).1
  let E_T : ℝ := Real.exp ((K : ℝ) * T₀); have hET_pos : 0 < E_T := Real.exp_pos _
  refine ⟨min gap1 gap2 / E_T,
    div_pos (lt_min (sub_pos.mpr hcross) (sub_pos.mpr (hlt t_max ht_max))) hET_pos, fun q hq ↦ ?_⟩
  have hdist_le : ∀ t ∈ Icc 0 T₀,
      |(odeFlow V t q).1 - (odeFlow V t p₀).1| < min gap1 gap2 := fun t ht ↦ by
    have h1 := (coord_dist_le_E4 (odeFlow V t q) (odeFlow V t p₀)).1
    have h2 := dist_odeFlow_le hV_lip t q p₀
    have hexp : Real.exp ((K : ℝ) * |t|) ≤ E_T := by
      rw [abs_of_nonneg ht.1]; exact Real.exp_le_exp.mpr <|
        mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg
    have h3 := mul_le_mul_of_nonneg_left hexp (dist_nonneg (x := q) (y := p₀))
    have h4 : dist q p₀ * E_T < min gap1 gap2 := (lt_div_iff₀ hET_pos).mp hq
    linarith
  refine ⟨?_, fun t ht ↦ ?_⟩
  · have h := (abs_lt.mp (hdist_le T₀ (right_mem_Icc.mpr hT₀.le))).2
    have hmin : min gap1 gap2 ≤ gap1 := min_le_left _ _; dsimp only [gap1] at hmin; linarith
  · have h := (abs_lt.mp (hdist_le t ht)).2
    have hle : (odeFlow V t p₀).1 ≤ (odeFlow V t_max p₀).1 := hmax ht
    have hmin : min gap1 gap2 ≤ gap2 := min_le_right _ _; dsimp only [gap2] at hmin; linarith

/-! ### 4. Backward Trajectory Properties on the Unstable Manifold Slice -/

private lemma backward_slice_properties {F₁ g : ℝ × ℝ → ℝ} {V : E4 → E4} {K : NNReal}
    {d c a u₁ W₀ δ₁ δ δ_F δ_g M_g : ℝ}
    (hd : 0 < d) (hc : 0 < c) (hau : a < u₁) (hW₀ : 0 < W₀) (hM_g : 0 ≤ M_g)
    (hδ_le₁ : δ ≤ δ₁) (hδ_le_a : δ ≤ (u₁ - a) / 2) (hδ_le_W₀ : δ ≤ W₀ / 2)
    (hδ_le_F : δ ≤ δ_F) (hδ_le_g : δ ≤ δ_g) (hV_lip : LipschitzWith K V)
    (hV_ball : ∀ q ∈ Metric.ball (u₁, u₁, (0 : ℝ), (0 : ℝ)) δ₁,
      V q = travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c d q)
    (hF₁_right_near : ∀ X ∈ Icc u₁ (u₁ + δ_F), ∀ W ∈ Ioc 0 δ_F, F₁ (X, W) < 0)
    (hg_ball : ∀ q ∈ Metric.ball (u₁, (0 : ℝ)) δ_g, -1 < g q ∧ g q ≤ c ^ 2 / (4 * d))
    (hg_bdd_ball : ∀ q ∈ Metric.ball (u₁, (0 : ℝ)) δ₁, |g q| ≤ M_g)
    {q₀ : E4} (hq₀_X : q₀.1 ≤ u₁) (hq₀_W : 0 < q₀.2.2.1)
    (hq₀_Zlo : q₀.2.2.1 / 2 ≤ q₀.2.2.2) (hq₀_Zhi : q₀.2.2.2 ≤ huangWedgeSlope c d * q₀.2.2.1)
    {y : ℝ → E4} (hy0 : y 0 = q₀)
    (hy_within : ∀ t ≤ (0 : ℝ), HasDerivWithinAt y (V (y t)) (Iic 0) t)
    (hy_norm : ∀ t ≤ (0 : ℝ), ‖y t - (u₁, u₁, 0, 0)‖ < δ)
    (hy_lim : Tendsto y atBot (𝓝 (u₁, u₁, 0, 0))) :
    let Φ : ℝ → E4 := fun t ↦ odeFlow V t q₀
    (∀ t ≤ (0 : ℝ), HasDerivAt Φ
      (travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c d (Φ t)) t) ∧
    (∀ t ≤ (0 : ℝ), a < (Φ t).1 ∧ (Φ t).1 ≤ u₁ ∧
      0 < (Φ t).2.2.1 ∧ (Φ t).2.2.1 < 2 * huangWedgeSlope c d * W₀ ∧
      (Φ t).2.2.1 / 2 ≤ (Φ t).2.2.2 ∧ (Φ t).2.2.2 ≤ huangWedgeSlope c d * (Φ t).2.2.1) ∧
    Tendsto Φ atBot (𝓝 (u₁, u₁, 0, 0)) := by
  intro Φ
  have hm_gt : 1 < huangWedgeSlope c d := one_lt_huangWedgeSlope hc hd
  have hΦ_eq_y : ∀ t ≤ (0 : ℝ), Φ t = y t := fun t ht ↦
    (eqOn_odeFlow_of_hasDerivWithinAt_Icc hV_lip ht le_rfl hy0
      (fun s hs ↦ (hy_within s hs.2).mono Icc_subset_Iic_self) t (left_mem_Icc.mpr ht)).symm
  have hΦ_norm : ∀ t ≤ (0 : ℝ), ‖Φ t - (u₁, u₁, 0, 0)‖ < δ := fun t ht ↦ by
    rw [hΦ_eq_y t ht]; exact hy_norm t ht
  have hΦ_lim : Tendsto Φ atBot (𝓝 (u₁, u₁, 0, 0)) :=
    hy_lim.congr' ((eventually_le_atBot 0).mono fun t ht ↦ (hΦ_eq_y t ht).symm)
  have hΦ_deriv : ∀ t ≤ (0 : ℝ), HasDerivAt Φ
      (travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c d (Φ t)) t := fun t ht ↦
    (hasDerivAt_odeFlow hV_lip q₀ t).congr_deriv <| hV_ball (Φ t) <| by
      rw [Metric.mem_ball, dist_eq_norm]; exact (hΦ_norm t ht).trans_le hδ_le₁
  have hΦ_2d_dist : ∀ t ≤ (0 : ℝ), dist ((Φ t).1, (Φ t).2.2.1) (u₁, (0 : ℝ)) < δ := fun t ht ↦ by
    have hcd := coord_dist_le_E4 (Φ t) (u₁, u₁, 0, 0)
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]; rw [dist_eq_norm] at hcd
    exact (max_le hcd.1 (by simpa using hcd.2.1)).trans_lt (hΦ_norm t ht)
  have hWZ : ∀ t ≤ (0 : ℝ), 0 < (Φ t).2.2.1 ∧ (Φ t).2.2.1 / 2 ≤ (Φ t).2.2.2 ∧
      (Φ t).2.2.2 ≤ huangWedgeSlope c d * (Φ t).2.2.1 := fun t ht ↦
    huangWedge_backward_WZ_invariant hd hc ht hM_g
      (fun s hs ↦ (hΦ_deriv s hs.2).hasDerivWithinAt)
      (fun s hs ↦ (hg_ball _ ((hΦ_2d_dist s hs.2).trans_le hδ_le_g)).1)
      (fun s hs ↦ (hg_ball _ ((hΦ_2d_dist s hs.2).trans_le hδ_le_g)).2)
      (fun s hs ↦ hg_bdd_ball _ ((hΦ_2d_dist s hs.2).trans_le hδ_le₁))
      (by simpa [Φ, odeFlow_zero] using hq₀_W) (by simpa [Φ, odeFlow_zero] using hq₀_Zlo)
      (by simpa [Φ, odeFlow_zero] using hq₀_Zhi) t (left_mem_Icc.mpr ht)
  have hX_lt : ∀ t < (0 : ℝ), (Φ t).1 < u₁ := by
    refine huangWedge_backward_X_le hc (fun s hs ↦ (hΦ_deriv s hs).hasDerivWithinAt)
      (continuous_fst.continuousAt.tendsto.comp hΦ_lim)
      (by simpa [Φ, odeFlow_zero] using hq₀_X) fun s hs hXs ↦ ?_
    have hd2 := hΦ_2d_dist s hs; simp only [Prod.dist_eq, Real.dist_eq, sub_zero] at hd2
    exact hF₁_right_near _ ⟨hXs, by linarith [(abs_lt.mp ((le_max_left _ _).trans_lt hd2)).2]⟩
      _ ⟨(hWZ s hs).1, by linarith [(abs_lt.mp ((le_max_right _ _).trans_lt hd2)).2]⟩
  refine ⟨hΦ_deriv, fun t ht ↦ ?_, hΦ_lim⟩
  have hd2 := hΦ_2d_dist t ht; simp only [Prod.dist_eq, Real.dist_eq, sub_zero] at hd2
  have ha_lt : a < (Φ t).1 := by linarith [(abs_lt.mp ((le_max_left _ _).trans_lt hd2)).1]
  have hX_le : (Φ t).1 ≤ u₁ := (eq_or_lt_of_le ht).elim
    (fun h ↦ by simpa [h, Φ, odeFlow_zero] using hq₀_X) (fun h ↦ (hX_lt t h).le)
  have hW_small : (Φ t).2.2.1 < W₀ / 2 := by
    linarith [(abs_lt.mp ((le_max_right _ _).trans_lt hd2)).2]
  exact ⟨ha_lt, hX_le, (hWZ t ht).1, by nlinarith, (hWZ t ht).2.1, (hWZ t ht).2.2⟩

/-! ### 5. Strict Egress, Exit Time Properties, and Continuity -/

private def shootingBox (a u₁ W_max m : ℝ) : Set E4 :=
  {q | q.1 ∈ Icc a u₁ ∧ q.2.2.1 ∈ Icc 0 W_max ∧ q.2.2.1 / 2 ≤ q.2.2.2 ∧ q.2.2.2 ≤ m * q.2.2.1}

private def shootingBoxOpen (a u₁ W_max m : ℝ) : Set E4 :=
  {q | a < q.1 ∧ q.1 < u₁ ∧ 0 < q.2.2.1 ∧ q.2.2.1 < W_max ∧
    q.2.2.1 / 2 < q.2.2.2 ∧ q.2.2.2 < m * q.2.2.1}

private lemma isClosed_shootingBox (a u₁ W_max m : ℝ) : IsClosed (shootingBox a u₁ W_max m) := by
  have hW : Continuous (fun q : E4 ↦ q.2.2.1) := by fun_prop
  have hZ : Continuous (fun q : E4 ↦ q.2.2.2) := by fun_prop
  exact (isClosed_Icc.preimage continuous_fst).inter ((isClosed_Icc.preimage hW).inter
    ((isClosed_le (hW.div_const 2) hZ).inter (isClosed_le hZ (continuous_const.mul hW))))

private lemma isOpen_shootingBoxOpen (a u₁ W_max m : ℝ) :
    IsOpen (shootingBoxOpen a u₁ W_max m) := by
  have hW : Continuous (fun q : E4 ↦ q.2.2.1) := by fun_prop
  have hZ : Continuous (fun q : E4 ↦ q.2.2.2) := by fun_prop
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter ((isOpen_lt continuous_const hW).inter
      ((isOpen_lt hW continuous_const).inter
        ((isOpen_lt (hW.div_const 2) hZ).inter (isOpen_lt hZ (continuous_const.mul hW))))))

private lemma strict_egress_of_pos_deriv {f : ℝ → ℝ} {t₀ d₀ : ℝ}
    (hf : HasDerivAt f d₀ t₀) (hf0 : f t₀ = 0) (hd₀ : 0 < d₀) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, 0 < f (t₀ + ε) := by
  have hev := (hasDerivAt_iff_tendsto_slope.mp hf).eventually (Ioi_mem_nhds hd₀)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  have hdist : dist (t₀ + ε) t₀ < ε₀ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε.1]; exact hε.2
  have hsl := hball hdist (by linarith [hε.1] : t₀ + ε ≠ t₀)
  rwa [slope_def_field, hf0, sub_zero, add_sub_cancel_left, div_pos_iff_of_pos_right hε.1] at hsl

private lemma strict_egress_on_faces {F₁ g : ℝ × ℝ → ℝ} {d c a u₁ W_max T : ℝ}
    (hd : 0 < d) (hc : 0 < c)
    (hF₁_left : ∀ W ∈ Icc 0 W_max, 0 < F₁ (a, W))
    (hF₁_right : ∀ W ∈ Ioc 0 W_max, F₁ (u₁, W) < 0)
    (hg_bounds : ∀ X ∈ Icc a u₁, ∀ W ∈ Icc 0 W_max, -1 < g (X, W) ∧ g (X, W) < c ^ 2 / (4 * d))
    {Φ : ℝ → E4}
    (hΦ_deriv : ∀ t ∈ Icc (-1) T, HasDerivAt Φ
      (travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c d (Φ t)) t)
    (hΦ_box : ∀ t ∈ Icc (-1) T, Φ t ∈ shootingBox a u₁ W_max (huangWedgeSlope c d))
    (hX₀_gt : a < (Φ 0).1) (hW_pos : ∀ t ∈ Icc 0 T, 0 < (Φ t).2.2.1)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) :
    ((Φ t₀).2.2.2 = huangWedgeSlope c d * (Φ t₀).2.2.1 ∨
     (Φ t₀).2.2.2 = (Φ t₀).2.2.1 / 2 ∨ (Φ t₀).1 = u₁ ∨ (Φ t₀).1 = a) →
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, Φ (t₀ + ε) ∉ shootingBox a u₁ W_max (huangWedgeSlope c d) := by
  set m : ℝ := huangWedgeSlope c d
  have hm_eq : (c ^ 2 / d) * m * (m - 1) = 1 := huangWedgeSlope_eq hc hd
  have ht₀_mem : t₀ ∈ Icc (-1) T := ⟨by linarith [ht₀.1], ht₀.2⟩
  have hΦt₀ := hΦ_deriv t₀ ht₀_mem; have hbox_t₀ := hΦ_box t₀ ht₀_mem; have hWt₀ := hW_pos t₀ ht₀
  have hXd : HasDerivAt (fun s ↦ (Φ s).1) (c ^ 2 * ((Φ t₀).1 - (Φ t₀).2.1)) t₀ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t₀ hΦt₀
  have h23 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t₀
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t₀ hΦt₀)
  have hWd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t₀ h23
  have hZd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t₀ h23
  rintro (hZ_top | hZ_bot | hX_right | hX_left)
  · have hd_top : HasDerivAt (fun s ↦ (Φ s).2.2.2 - m * (Φ s).2.2.1)
        ((Φ t₀).2.2.1 * (g ((Φ t₀).1, (Φ t₀).2.2.1) + 1)) t₀ := by
      refine (hZd.sub (hWd.const_mul m)).congr_deriv ?_
      change (Φ t₀).2.2.1 * g ((Φ t₀).1, (Φ t₀).2.2.1) -
        m * ((c ^ 2 / d) * ((Φ t₀).2.2.1 - (Φ t₀).2.2.2)) = _
      rw [hZ_top]; linear_combination (Φ t₀).2.2.1 * hm_eq
    obtain ⟨ε₀, hε₀, hε⟩ := strict_egress_of_pos_deriv hd_top (sub_eq_zero.mpr hZ_top)
      (mul_pos hWt₀ (by linarith [(hg_bounds _ hbox_t₀.1 _ hbox_t₀.2.1).1]))
    exact ⟨ε₀, hε₀, fun ε hmem hK ↦ by linarith [hε ε hmem, hK.2.2.2]⟩
  · have hd_bot : HasDerivAt (fun s ↦ (Φ s).2.2.1 / 2 - (Φ s).2.2.2)
        ((Φ t₀).2.2.1 * (c ^ 2 / (4 * d) - g ((Φ t₀).1, (Φ t₀).2.2.1))) t₀ := by
      refine ((hWd.div_const 2).sub hZd).congr_deriv ?_
      change ((c ^ 2 / d) * ((Φ t₀).2.2.1 - (Φ t₀).2.2.2)) / 2 -
        (Φ t₀).2.2.1 * g ((Φ t₀).1, (Φ t₀).2.2.1) = _
      rw [hZ_bot]; field_simp [hd.ne']; ring
    obtain ⟨ε₀, hε₀, hε⟩ := strict_egress_of_pos_deriv hd_bot (sub_eq_zero.mpr hZ_bot.symm)
      (mul_pos hWt₀ (sub_pos.mpr (hg_bounds _ hbox_t₀.1 _ hbox_t₀.2.1).2))
    exact ⟨ε₀, hε₀, fun ε hmem hK ↦ by linarith [hε ε hmem, hK.2.2.1]⟩
  · have hY_lt := huangWedge_hit_right_Y_lt hc (by linarith [ht₀.1])
      (fun t ht ↦ (hΦ_deriv t ⟨ht.1, ht.2.trans ht₀.2⟩).hasDerivWithinAt)
      (fun t ht ↦ (hΦ_box t ⟨ht.1, ht.2.trans ht₀.2⟩).1.2) hX_right
      (hF₁_right _ ⟨hWt₀, hbox_t₀.2.1.2⟩)
    obtain ⟨ε₀, hε₀, hε⟩ := strict_egress_of_pos_deriv (hXd.sub_const u₁)
      (sub_eq_zero.mpr hX_right) (mul_pos (sq_pos_of_pos hc) (by linarith [hX_right, hY_lt]))
    exact ⟨ε₀, hε₀, fun ε hmem hK ↦ by linarith [hε ε hmem, hK.1.2]⟩
  · have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1 fun h ↦ by rw [← h] at hX_left; linarith
    have hY_gt := huangWedge_hit_left_Y_gt hc ht₀_pos
      (fun t ht ↦ (hΦ_deriv t ⟨by linarith [ht.1], ht.2.trans ht₀.2⟩).hasDerivWithinAt)
      (fun t ht ↦ (hΦ_box t ⟨by linarith [ht.1], ht.2.trans ht₀.2⟩).1.1) hX_left
      (hF₁_left _ hbox_t₀.2.1)
    have hpos : 0 < -(c ^ 2 * ((Φ t₀).1 - (Φ t₀).2.1)) := by
      have := mul_pos (sq_pos_of_pos hc) (sub_pos.mpr hY_gt); rw [hX_left]; linarith
    obtain ⟨ε₀, hε₀, hε⟩ := strict_egress_of_pos_deriv (hXd.const_sub a)
      (sub_eq_zero.mpr hX_left.symm) hpos
    exact ⟨ε₀, hε₀, fun ε hmem hK ↦ by linarith [hε ε hmem, hK.1.1]⟩

private lemma exitTime_analysis {F₁ g : ℝ × ℝ → ℝ} {V : E4 → E4} {K_lip : NNReal}
    {d c a u₁ W₀ M_g : ℝ}
    (hd : 0 < d) (hc : 0 < c) (hW₀ : 0 < W₀) (hM_g : 0 ≤ M_g) (hV_lip : LipschitzWith K_lip V)
    (hV_box : ∀ q ∈ shootingBox a u₁ (2 * huangWedgeSlope c d * W₀) (huangWedgeSlope c d),
      V q = travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c d q)
    (hF₁_left : ∀ W ∈ Icc 0 (2 * huangWedgeSlope c d * W₀), 0 < F₁ (a, W))
    (hF₁_right : ∀ W ∈ Ioc 0 (2 * huangWedgeSlope c d * W₀), F₁ (u₁, W) < 0)
    (hg_bounds : ∀ X ∈ Icc a u₁, ∀ W ∈ Icc 0 (2 * huangWedgeSlope c d * W₀),
      -1 < g (X, W) ∧ g (X, W) < c ^ 2 / (4 * d) ∧ |g (X, W)| ≤ M_g)
    (hg_nonpos : ∀ X ∈ Icc a u₁, ∀ W ∈ Icc W₀ (2 * huangWedgeSlope c d * W₀), g (X, W) ≤ 0)
    {q₀ : E4} (hq₀_X : a < q₀.1) (hq₀_W : q₀.2.2.1 < W₀) (hq₀_Wpos : 0 < q₀.2.2.1)
    (hback_box : ∀ t ≤ (0 : ℝ),
      odeFlow V t q₀ ∈ shootingBox a u₁ (2 * huangWedgeSlope c d * W₀) (huangWedgeSlope c d))
    (hexit : ∃ t ≥ (0 : ℝ),
      odeFlow V t q₀ ∉ shootingBox a u₁ (2 * huangWedgeSlope c d * W₀) (huangWedgeSlope c d)) :
    let m := huangWedgeSlope c d; let W_max := 2 * m * W₀
    let Φ : ℝ → E4 := fun t ↦ odeFlow V t q₀
    let τ : ℝ := sInf {t : ℝ | 0 ≤ t ∧ Φ t ∉ shootingBox a u₁ W_max m}
    0 ≤ τ ∧
    (∀ t ∈ Icc 0 τ, Φ t ∈ shootingBox a u₁ W_max m ∧ 0 < (Φ t).2.2.1 ∧ (Φ t).2.2.1 < W_max) ∧
    (∀ t ∈ Ico 0 τ, Φ t ∈ shootingBoxOpen a u₁ W_max m) ∧
    ((Φ τ).1 = a ∨ (Φ τ).1 = u₁ ∨ (Φ τ).2.2.2 = (Φ τ).2.2.1 / 2 ∨
      (Φ τ).2.2.2 = m * (Φ τ).2.2.1) ∧
    (∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, Φ (τ + ε) ∉ shootingBox a u₁ W_max m) ∧
    ((q₀.1 = u₁ ∨ q₀.2.2.2 = q₀.2.2.1 / 2 ∨ q₀.2.2.2 = m * q₀.2.2.1) → τ = 0) := by
  intro m W_max Φ τ
  let K := shootingBox a u₁ W_max m; let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ Φ t ∉ K}
  have hS_ne : S.Nonempty := hexit; have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
  have hτ_nn : 0 ≤ τ := le_csInf hS_ne fun _ ht ↦ ht.1
  have hΦ_cont : Continuous Φ := continuous_odeFlow_fst hV_lip q₀
  have hIco_mem : ∀ t ∈ Ico 0 τ, Φ t ∈ K := fun t ht ↦ by
    by_contra hnot; exact not_le_of_gt ht.2 (csInf_le hS_bdd ⟨ht.1, hnot⟩)
  have hτ_mem : Φ τ ∈ K := by
    rcases eq_or_lt_of_le hτ_nn with h0 | hpos
    · rw [← h0]; exact hback_box 0 le_rfl
    · have hne : (𝓝[Ico 0 τ] τ).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot,
          closure_Ico hpos.ne]; exact right_mem_Icc.mpr hpos.le
      exact (isClosed_shootingBox a u₁ W_max m).mem_of_tendsto
        (hΦ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall hIco_mem)
  have hIcc_mem : ∀ t ∈ Icc 0 τ, Φ t ∈ K := fun t ht ↦
    (eq_or_lt_of_le ht.2).elim (fun h ↦ h ▸ hτ_mem) (fun h ↦ hIco_mem t ⟨ht.1, h⟩)
  have hIcc_neg_mem : ∀ t ∈ Icc (-1) τ, Φ t ∈ K := fun t ht ↦
    (le_total t 0).elim (hback_box t) (fun h ↦ hIcc_mem t ⟨h, ht.2⟩)
  have hΦ_deriv : ∀ t ∈ Icc (-1) τ, HasDerivAt Φ
      (travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c d (Φ t)) t := fun t ht ↦
    (hasDerivAt_odeFlow hV_lip q₀ t).congr_deriv (hV_box (Φ t) (hIcc_neg_mem t ht))
  have hW_pos : ∀ t ∈ Icc 0 τ, 0 < (Φ t).2.2.1 := huangWedge_W_pos_on_Icc hd hc hτ_nn hM_g
    (fun t ht ↦ (hΦ_deriv t ⟨by linarith [ht.1], ht.2⟩).hasDerivWithinAt)
    (fun t ht ↦ (hg_bounds _ (hIcc_mem t ht).1 _ (hIcc_mem t ht).2.1).2.2)
    (fun t ht ↦ (hIcc_mem t ht).2.1.1) (fun t ht ↦ (hIcc_mem t ht).2.2.1)
    (fun t ht ↦ (hIcc_mem t ht).2.2.2)
    ⟨0, left_mem_Icc.mpr hτ_nn, by simpa [Φ, odeFlow_zero] using hq₀_Wpos⟩
  have hEgress := fun {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 τ) ↦
    strict_egress_on_faces hd hc hF₁_left hF₁_right
      (fun X hX W hW ↦ ⟨(hg_bounds X hX W hW).1, (hg_bounds X hX W hW).2.1⟩)
      hΦ_deriv hIcc_neg_mem (by simpa [Φ, odeFlow_zero] using hq₀_X) hW_pos ht₀
  have hno_face_lt : ∀ t ∈ Ico 0 τ, (Φ t).2.2.2 ≠ m * (Φ t).2.2.1 ∧
      (Φ t).2.2.2 ≠ (Φ t).2.2.1 / 2 ∧ (Φ t).1 ≠ u₁ ∧ (Φ t).1 ≠ a := fun t ht ↦ by
    have hcontra : ((Φ t).2.2.2 = m * (Φ t).2.2.1 ∨ (Φ t).2.2.2 = (Φ t).2.2.1 / 2 ∨
        (Φ t).1 = u₁ ∨ (Φ t).1 = a) → False := fun h ↦ by
      obtain ⟨ε₀, hε₀, hε⟩ := hEgress ⟨ht.1, ht.2.le⟩ h
      let ε : ℝ := min (ε₀ / 2) ((τ - t) / 2)
      have hε_pos : 0 < ε := lt_min (half_pos hε₀) (half_pos (sub_pos.mpr ht.2))
      have hε_le : ε ≤ (τ - t) / 2 := min_le_right _ _
      exact hε ε ⟨hε_pos, (min_le_left _ _).trans_lt (half_lt_self hε₀)⟩
        (hIcc_mem (t + ε) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    exact ⟨fun h ↦ hcontra (Or.inl h), fun h ↦ hcontra (Or.inr (Or.inl h)),
      fun h ↦ hcontra (Or.inr (Or.inr (Or.inl h))), fun h ↦ hcontra (Or.inr (Or.inr (Or.inr h)))⟩
  have hW_lt : ∀ t ∈ Icc 0 τ, (Φ t).2.2.1 < W_max := fun t ht ↦
    huangWedge_W_lt_ceiling hd hc hW₀ ht.1
      (fun s hs ↦ (hΦ_deriv s ⟨by linarith [hs.1], hs.2.trans ht.2⟩).hasDerivWithinAt)
      (fun s hs ↦ (hIcc_mem s ⟨hs.1, hs.2.trans ht.2⟩).1) (by simpa [Φ, odeFlow_zero] using hq₀_W)
      (fun s hs ↦ ⟨hW_pos s ⟨hs.1, hs.2.trans ht.2⟩, (hIcc_mem s ⟨hs.1, hs.2.trans ht.2⟩).2.1.2⟩)
      (fun s hs ↦ (hIcc_mem s ⟨hs.1, hs.2.trans ht.2⟩).2.2.1)
      (fun s hs ↦ lt_of_le_of_ne (hIcc_mem s ⟨hs.1, hs.2.le.trans ht.2⟩).2.2.2
        (hno_face_lt s ⟨hs.1, hs.2.trans_le ht.2⟩).1) hg_nonpos
  have hIco_open : ∀ t ∈ Ico 0 τ, Φ t ∈ shootingBoxOpen a u₁ W_max m := fun t ht ↦ by
    have hm_t := hIcc_mem t ⟨ht.1, ht.2.le⟩; have hnf := hno_face_lt t ht
    exact ⟨lt_of_le_of_ne hm_t.1.1 hnf.2.2.2.symm, lt_of_le_of_ne hm_t.1.2 hnf.2.2.1,
      hW_pos t ⟨ht.1, ht.2.le⟩, hW_lt t ⟨ht.1, ht.2.le⟩,
      lt_of_le_of_ne hm_t.2.2.1 hnf.2.1.symm, lt_of_le_of_ne hm_t.2.2.2 hnf.1⟩
  have hnot_open_τ : Φ τ ∉ shootingBoxOpen a u₁ W_max m := fun hopen ↦ by
    obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhds_iff.mp <| hΦ_cont.continuousAt.preimage_mem_nhds
      ((isOpen_shootingBoxOpen a u₁ W_max m).mem_nhds hopen)
    have hlb : ∀ s ∈ S, τ + ε / 2 ≤ s := fun s hs ↦ by
      by_contra hlt; push Not at hlt
      rcases le_total s τ with hle | hge
      · exact hs.2 (hIcc_mem s ⟨hs.1, hle⟩)
      · have hm : Φ s ∈ shootingBoxOpen a u₁ W_max m := hε (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
        exact hs.2 ⟨⟨hm.1.le, hm.2.1.le⟩, ⟨hm.2.2.1.le, hm.2.2.2.1.le⟩,
          hm.2.2.2.2.1.le, hm.2.2.2.2.2.le⟩
    linarith [le_csInf hS_ne hlb]
  have hbdry_τ : (Φ τ).1 = a ∨ (Φ τ).1 = u₁ ∨ (Φ τ).2.2.2 = (Φ τ).2.2.1 / 2 ∨
      (Φ τ).2.2.2 = m * (Φ τ).2.2.1 := by
    by_contra hnot; push Not at hnot
    exact hnot_open_τ ⟨lt_of_le_of_ne hτ_mem.1.1 hnot.1.symm, lt_of_le_of_ne hτ_mem.1.2 hnot.2.1,
      hW_pos τ (right_mem_Icc.mpr hτ_nn), hW_lt τ (right_mem_Icc.mpr hτ_nn),
      lt_of_le_of_ne hτ_mem.2.2.1 hnot.2.2.1.symm, lt_of_le_of_ne hτ_mem.2.2.2 hnot.2.2.2⟩
  have hegress_τ : ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, Φ (τ + ε) ∉ K :=
    hEgress (right_mem_Icc.mpr hτ_nn) <| by
      rcases hbdry_τ with h | h | h | h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
  refine ⟨hτ_nn, fun t ht ↦ ⟨hIcc_mem t ht, hW_pos t ht, hW_lt t ht⟩,
    hIco_open, hbdry_τ, hegress_τ, fun h0 ↦ ?_⟩
  by_contra hne
  have hnf0 := hno_face_lt 0 ⟨le_rfl, lt_of_le_of_ne hτ_nn (Ne.symm hne)⟩
  simp only [Φ, odeFlow_zero] at hnf0
  rcases h0 with h | h | h
  · exact hnf0.2.2.1 h
  · exact hnf0.2.1 h
  · exact hnf0.1 h

private lemma continuousOn_exitTime {V : E4 → E4} {K_lip : NNReal}
    {a u₁ W_max m : ℝ} (hm : 1 < m) (hV_lip : LipschitzWith K_lip V)
    {Q : Set (ℝ × ℝ)} {qOf : ℝ × ℝ → E4} (hqOf_cont : ContinuousOn qOf Q)
    (hexit : ∀ u ∈ Q, ∃ t ≥ (0 : ℝ), odeFlow V t (qOf u) ∉ shootingBox a u₁ W_max m)
    (hIco_open : ∀ u ∈ Q, ∀ t ∈ Ico 0
      (sInf {s : ℝ | 0 ≤ s ∧ odeFlow V s (qOf u) ∉ shootingBox a u₁ W_max m}),
      odeFlow V t (qOf u) ∈ shootingBoxOpen a u₁ W_max m)
    (hegress : ∀ u ∈ Q, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      odeFlow V (sInf {s : ℝ | 0 ≤ s ∧ odeFlow V s (qOf u) ∉ shootingBox a u₁ W_max m} + ε)
        (qOf u) ∉ shootingBox a u₁ W_max m) :
    ContinuousOn
      (fun u ↦ sInf {s : ℝ | 0 ≤ s ∧ odeFlow V s (qOf u) ∉ shootingBox a u₁ W_max m}) Q := by
  let K := shootingBox a u₁ W_max m
  let τ : ℝ × ℝ → ℝ := fun u ↦ sInf {s : ℝ | 0 ≤ s ∧ odeFlow V s (qOf u) ∉ K}
  have hτ_nn : ∀ u ∈ Q, 0 ≤ τ u := fun u hu ↦ le_csInf (hexit u hu) fun _ hs ↦ hs.1
  let gapFun : E4 → ℝ := fun q ↦ min (q.1 - a) (min (u₁ - q.1) (min q.2.2.1
    (min (W_max - q.2.2.1) (min (q.2.2.2 - q.2.2.1 / 2) (m * q.2.2.1 - q.2.2.2)))))
  have hgap_cont : Continuous gapFun := by dsimp only [gapFun]; fun_prop
  have hgap_pos : ∀ q ∈ shootingBoxOpen a u₁ W_max m, 0 < gapFun q := fun q hq ↦
    lt_min (sub_pos.mpr hq.1) (lt_min (sub_pos.mpr hq.2.1) (lt_min hq.2.2.1
      (lt_min (sub_pos.mpr hq.2.2.2.1)
        (lt_min (sub_pos.mpr hq.2.2.2.2.1) (sub_pos.mpr hq.2.2.2.2.2)))))
  have hmem_of_dist : ∀ {q q' : E4} {μ : ℝ}, μ ≤ gapFun q' →
      dist q q' < μ / (m + 1) → q ∈ K := fun {q q' μ} hμ hdist ↦ by
    have ⟨hX_d, hW_d, hZ_d⟩ := coord_dist_le_E4 q q'
    have hμ_b : (m + 1) * dist q q' < μ := by
      have := (lt_div_iff₀ (by linarith : (0 : ℝ) < m + 1)).mp hdist; linarith
    have hX_abs := abs_le.mp hX_d; have hW_abs := abs_le.mp hW_d; have hZ_abs := abs_le.mp hZ_d
    have hd_nn : 0 ≤ dist q q' := dist_nonneg
    have hm1 : dist q q' < μ := by nlinarith
    have hm2 : 2 * dist q q' < μ := by nlinarith
    rcases (by simpa only [gapFun, le_min_iff] using hμ) with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by nlinarith⟩
  intro u₀ hu₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨ε₀, hε₀, hegr⟩ := hegress u₀ hu₀
  let s₁ : ℝ := min (ε₀ / 2) (ε / 2); let t_out : ℝ := τ u₀ + s₁
  have hs₁_pos : 0 < s₁ := lt_min (half_pos hε₀) (half_pos hε)
  have hupper : ∀ᶠ u in 𝓝[Q] u₀, τ u < τ u₀ + ε := by
    have hout : odeFlow V t_out (qOf u₀) ∈ Kᶜ :=
      hegr s₁ ⟨hs₁_pos, (min_le_left _ _).trans_lt (half_lt_self hε₀)⟩
    have hfc : ContinuousWithinAt (fun u ↦ odeFlow V t_out (qOf u)) Q u₀ :=
      ((continuous_odeFlow hV_lip).comp
        (continuous_const.prodMk continuous_id)).continuousAt.comp_continuousWithinAt
          (hqOf_cont u₀ hu₀)
    filter_upwards [hfc.preimage_mem_nhdsWithin
      ((isClosed_shootingBox a u₁ W_max m).isOpen_compl.mem_nhds hout)] with u hu
    have hle : τ u ≤ t_out := csInf_le ⟨0, fun _ hs ↦ hs.1⟩ ⟨by linarith [hτ_nn u₀ hu₀], hu⟩
    have hs₁_lt : s₁ < ε := (min_le_right _ _).trans_lt (half_lt_self hε); linarith
  have hlower : ∀ᶠ u in 𝓝[Q] u₀, τ u₀ - ε < τ u := by
    by_cases hsmall : τ u₀ ≤ ε / 2
    · filter_upwards [self_mem_nhdsWithin] with u hu; linarith [hτ_nn u hu]
    · push Not at hsmall
      let T₁ : ℝ := τ u₀ - ε / 2; have hT₁_pos : 0 < T₁ := sub_pos.mpr hsmall
      obtain ⟨t_min, ht_min, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT₁_pos.le)
        (hgap_cont.comp (continuous_odeFlow_fst hV_lip (qOf u₀))).continuousOn
      let μ₀ : ℝ := gapFun (odeFlow V t_min (qOf u₀))
      have hμ₀_pos := hgap_pos _ (hIco_open u₀ hu₀ t_min
        ⟨ht_min.1, ht_min.2.trans_lt (by dsimp [T₁]; linarith)⟩)
      let E_T : ℝ := Real.exp ((K_lip : ℝ) * T₁); have hET_pos : 0 < E_T := Real.exp_pos _
      let rad : ℝ := (μ₀ / (m + 1)) / E_T
      have hrad_pos : 0 < rad := div_pos (div_pos hμ₀_pos (by linarith)) hET_pos
      filter_upwards [self_mem_nhdsWithin,
        (hqOf_cont u₀ hu₀).preimage_mem_nhdsWithin (Metric.ball_mem_nhds (qOf u₀) hrad_pos)]
        with u hu hqdist
      have hstay : ∀ t ∈ Icc 0 T₁, odeFlow V t (qOf u) ∈ K := fun t ht ↦ by
        have h1 := dist_odeFlow_le hV_lip t (qOf u) (qOf u₀)
        have hexp : Real.exp ((K_lip : ℝ) * |t|) ≤ E_T := by
          rw [abs_of_nonneg ht.1]; exact Real.exp_le_exp.mpr <|
            mul_le_mul_of_nonneg_left ht.2 K_lip.coe_nonneg
        have h2 := mul_le_mul_of_nonneg_left hexp (dist_nonneg (x := qOf u) (y := qOf u₀))
        have h3 : dist (qOf u) (qOf u₀) * E_T < μ₀ / (m + 1) :=
          (lt_div_iff₀ hET_pos).mp (Metric.mem_ball.mp hqdist)
        exact hmem_of_dist (μ := μ₀) (hmin ht) (by linarith)
      have hge : T₁ ≤ τ u := le_csInf (hexit u hu) fun s hs ↦ by
        by_contra hlt; push Not at hlt; exact hs.2 (hstay s ⟨hs.1, hlt.le⟩)
      dsimp only [T₁] at hge; linarith
  obtain ⟨δ_u, hδ_u, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hupper.and hlower)
  exact ⟨δ_u, hδ_u, fun {u} hu hdist ↦ by
    have ⟨h1, h2⟩ := hball ⟨hdist, hu⟩; rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩⟩

/-! ### 6. Main Supercritical Traveling-Wave Wedge Orbit Theorem -/

/-- **Huang's supercritical four-dimensional traveling-wave wedge orbit theorem**.
For `0 < d`, `0 < c`, `0 < a < u₁`, `0 < W₀`, and `C¹` reaction functions `F₁, g` on an open
neighborhood `Ω` of `[a, u₁] × [0, 2 * huangWedgeSlope c d * W₀]` satisfying the predator–prey
sign conditions and the strictly supercritical speed condition `4 * d * g (u₁, 0) < c ^ 2`, there
exists a global `C¹` solution `Φ : ℝ → ℝ × ℝ × ℝ × ℝ` of `ODE.travWave4DField` confined to
Huang's wedge box `a ≤ X ≤ u₁`, `0 < W ≤ 2 * huangWedgeSlope c d * W₀`,
`W / 2 ≤ Z ≤ huangWedgeSlope c d * W`, with uniformly bounded `Y`-coordinate and
`Φ t → (u₁, u₁, 0, 0)` as `t → -∞`. Proved under standard Lean axioms. -/
theorem huang_predatorPrey_wedge_orbit_strict (F₁ g : ℝ × ℝ → ℝ) {d c a u₁ W₀ : ℝ}
    {Ω : Set (ℝ × ℝ)}
    (hd : 0 < d) (hc : 0 < c) (ha : 0 < a) (hau : a < u₁) (hW₀ : 0 < W₀)
    (hΩ_open : IsOpen Ω)
    (hΩ_sub : Icc a u₁ ×ˢ Icc 0 (2 * huangWedgeSlope c d * W₀) ⊆ Ω)
    (hF₁_cd : ContDiffOn ℝ 1 F₁ Ω) (hg_cd : ContDiffOn ℝ 1 g Ω)
    (hF₁_left : ∀ W ∈ Icc 0 (2 * huangWedgeSlope c d * W₀), 0 < F₁ (a, W))
    (hF₁_bot : ∀ X ∈ Ico a u₁, 0 < F₁ (X, 0))
    (hF₁_zero : F₁ (u₁, 0) = 0)
    (hF₁_deriv : deriv (fun u ↦ F₁ (u, 0)) u₁ < 0)
    (hF₁_right : ∀ W ∈ Ioc 0 (2 * huangWedgeSlope c d * W₀), F₁ (u₁, W) < 0)
    (hg_pos : 0 < g (u₁, 0))
    (hg_speed_strict : 4 * d * g (u₁, 0) < c ^ 2)
    (hg_bounds : ∀ X ∈ Icc a u₁, ∀ W ∈ Icc 0 (2 * huangWedgeSlope c d * W₀),
      -1 < g (X, W) ∧ g (X, W) ≤ g (u₁, 0))
    (hg_nonpos : ∀ X ∈ Icc a u₁, ∀ W ∈ Icc W₀ (2 * huangWedgeSlope c d * W₀),
      g (X, W) ≤ 0) :
    ∃ Φ : ℝ → ℝ × ℝ × ℝ × ℝ,
      (∀ t : ℝ, HasDerivAt Φ
        (travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c d (Φ t)) t) ∧
      (∀ t : ℝ, (Φ t).1 ∈ Icc a u₁ ∧
        (Φ t).2.2.1 ∈ Ioc 0 (2 * huangWedgeSlope c d * W₀) ∧
        (Φ t).2.2.2 ∈ Icc ((Φ t).2.2.1 / 2) (huangWedgeSlope c d * (Φ t).2.2.1)) ∧
      (∃ B : ℝ, ∀ t : ℝ, |(Φ t).2.1| ≤ B) ∧
      Tendsto Φ atBot (nhds (u₁, u₁, 0, 0)) := by
  set m : ℝ := huangWedgeSlope c d; set W_max : ℝ := 2 * m * W₀; let E₁ : E4 := (u₁, u₁, 0, 0)
  have hm_gt : 1 < m := one_lt_huangWedgeSlope hc hd; have hm_pos : 0 < m := zero_lt_one.trans hm_gt
  have hW_max : 0 < W_max := by positivity
  have hu₁_mem : (u₁, (0 : ℝ)) ∈ Ω := hΩ_sub ⟨⟨hau.le, le_rfl⟩, ⟨le_rfl, hW_max.le⟩⟩
  have hgu₁_lt : g (u₁, 0) < c ^ 2 / (4 * d) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨δ₁, hδ₁, L, hL, hR_sub, hV_lip_norm, _⟩ :=
    exists_clampedTravWave4DField_lipschitz hd hc hau hW_max hΩ_open hΩ_sub hF₁_cd hg_cd
  let V : E4 → E4 := clampedTravWave4DField F₁ g c d (a - δ₁) (u₁ + δ₁) (-δ₁) (W_max + δ₁)
  let K_lip : NNReal := Real.toNNReal L
  have hV_lip : LipschitzWith K_lip V := lipschitzWith_iff_dist_le_mul.mpr fun p q ↦ by
    simpa only [dist_eq_norm, K_lip, Real.coe_toNNReal L hL.le] using hV_lip_norm p q
  let R_δ₁ : Set (ℝ × ℝ) := Icc (a - δ₁) (u₁ + δ₁) ×ˢ Icc (-δ₁) (W_max + δ₁)
  have hbox_R : ∀ X ∈ Icc a u₁, ∀ W ∈ Icc 0 W_max, (X, W) ∈ R_δ₁ := fun _ hX _ hW ↦
    ⟨⟨by linarith [hX.1], by linarith [hX.2]⟩, ⟨by linarith [hW.1], by linarith [hW.2]⟩⟩
  have hball_R : ∀ q ∈ Metric.ball (u₁, (0 : ℝ)) δ₁, q ∈ R_δ₁ := fun q hq ↦ by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero] at hq
    have h1 := abs_lt.mp ((le_max_left _ _).trans_lt hq)
    have h2 := abs_lt.mp ((le_max_right _ _).trans_lt hq)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hV_ball : ∀ q ∈ Metric.ball E₁ δ₁,
      V q = travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c d q := fun q hq ↦ by
    refine clampedTravWave4DField_eq_travWave4DField (hball_R (q.1, q.2.2.1) ?_)
    have hcd := coord_dist_le_E4 q E₁
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    exact (max_le hcd.1 (by simpa [E₁] using hcd.2.1)).trans_lt hq
  have hV_box : ∀ q ∈ shootingBox a u₁ W_max m,
      V q = travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c d q := fun q hq ↦
    clampedTravWave4DField_eq_travWave4DField (hbox_R _ hq.1 _ hq.2.1)
  obtain ⟨δ_F, hδ_F, _, hF₁_right_near⟩ :=
    exists_F1_neg_right_near hW_max hΩ_open hu₁_mem hF₁_cd hF₁_deriv hF₁_right
  have hg_cont_at := hg_cd.continuousOn.continuousAt (hΩ_open.mem_nhds hu₁_mem)
  obtain ⟨δ_g, hδ_g, hg_ball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
    (hg_cont_at.preimage_mem_nhds (Ioi_mem_nhds (by linarith : (-1 : ℝ) < g (u₁, 0))))
    (hg_cont_at.preimage_mem_nhds (Iio_mem_nhds hgu₁_lt)))
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hF₁_cd.continuousOn.mono hR_sub)
  obtain ⟨C_g, hCg⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hg_cd.continuousOn.mono hR_sub)
  let M₁ : ℝ := max C₁ 0; let M_g : ℝ := max C_g 0
  have hF₁_bdd_R : ∀ q ∈ R_δ₁, |F₁ q| ≤ M₁ := fun q hq ↦
    (Real.norm_eq_abs _ ▸ hC₁ q hq).trans (le_max_left _ _)
  have hg_bdd_R : ∀ q ∈ R_δ₁, |g q| ≤ M_g := fun q hq ↦
    (Real.norm_eq_abs _ ▸ hCg q hq).trans (le_max_left _ _)
  let δ : ℝ := min (min δ₁ ((u₁ - a) / 2)) (min (W₀ / 2) (min δ_F δ_g))
  have hδ : 0 < δ := lt_min (lt_min hδ₁ (half_pos (sub_pos.mpr hau)))
    (lt_min (half_pos hW₀) (lt_min hδ_F hδ_g))
  obtain ⟨p, x_max, x_star, r₀, hx_star, hr₀, hp_cont, hx_max_cont, hp_wz, hp_left, hslice,
    htrajs⟩ := exists_huangWedge_unstableManifold_slice (U := Metric.ball E₁ δ₁) hd hc hau hδ
      Metric.isOpen_ball (Metric.mem_ball_self hδ₁) hV_ball
      (hF₁_cd.contDiffAt (hΩ_open.mem_nhds hu₁_mem))
      (hg_cd.contDiffAt (hΩ_open.mem_nhds hu₁_mem)) hF₁_zero hF₁_deriv hg_pos hg_speed_strict
  let p₀ : E4 := p (x_star, 0, 0)
  obtain ⟨T₀, hT₀, hT₀_cross, hT₀_lt⟩ := huangWedge_predatorFree_crosses_left hd hc hau hW_max hδ₁
    hF₁_bot (hasDerivAt_odeFlow hV_lip p₀)
    (clampedFlow_predatorFree (by linarith) (by linarith) hV_lip (hp_wz x_star 0 0))
    (by simpa [odeFlow_zero] using hp_left.1) (by simpa [odeFlow_zero] using hp_left.2.1)
    (by simpa [odeFlow_zero] using hp_left.2.2)
  obtain ⟨η_left, hη_left, hleft_ball⟩ := exists_left_crossing_ball hV_lip hT₀ hT₀_cross hT₀_lt
  obtain ⟨η_w, hη_w, hη_w_ball⟩ := Metric.mem_nhds_iff.mp <|
    ((hp_cont.comp (continuous_const.prodMk continuous_id)).continuousAt
      (x := ((0 : ℝ), (0 : ℝ)))).preimage_mem_nhds (Metric.ball_mem_nhds p₀ hη_left)
  let w_star : ℝ := min (min r₀ (W₀ / 2)) (η_w / (2 * m))
  have hw_pos : 0 < w_star := lt_min (lt_min hr₀ (half_pos hW₀)) (div_pos hη_w (by positivity))
  have hw_le_r₀ : w_star ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hw_lt_W₀ : w_star < W₀ :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hW₀)
  have hmw_lt_η : m * w_star < η_w := by
    have := mul_le_mul_of_nonneg_left (min_le_right (min r₀ (W₀ / 2)) (η_w / (2 * m))) hm_pos.le
    rw [show m * (η_w / (2 * m)) = η_w / 2 by field_simp [hm_pos.ne']] at this; linarith
  let Q : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  let zOf : ℝ → ℝ := fun σ ↦ (1 / 2 + σ * (m - 1 / 2)) * w_star
  let xOf : ℝ × ℝ → ℝ := fun u ↦ (1 - u.1) * x_star + u.1 * x_max (w_star, zOf u.2)
  let qOf : ℝ × ℝ → E4 := fun u ↦ p (xOf u, w_star, zOf u.2)
  let Φ : ℝ × ℝ → ℝ → E4 := fun u t ↦ odeFlow V t (qOf u)
  have hzOf_mem : ∀ σ ∈ Icc (0 : ℝ) 1,
      zOf σ ∈ Icc (w_star / 2) (m * w_star) ∧ zOf σ ∈ Icc 0 (m * r₀) := fun σ hσ ↦ by
    have h1 : 0 ≤ σ * (m - 1 / 2) := mul_nonneg hσ.1 (by linarith)
    have h2 : σ * (m - 1 / 2) ≤ m - 1 / 2 := mul_le_of_le_one_left (by linarith) hσ.2
    have hlo : w_star / 2 ≤ zOf σ := by dsimp only [zOf]; nlinarith
    have hhi : zOf σ ≤ m * w_star := by dsimp only [zOf]; nlinarith
    exact ⟨⟨hlo, hhi⟩, ⟨by linarith, hhi.trans (mul_le_mul_of_nonneg_left hw_le_r₀ hm_pos.le)⟩⟩
  have hqOf_cont : ContinuousOn qOf Q := by
    have hz_c : Continuous zOf := by dsimp only [zOf]; fun_prop
    have hxmax_c : ContinuousOn (fun u : ℝ × ℝ ↦ x_max (w_star, zOf u.2)) Q :=
      hx_max_cont.comp (continuous_const.prodMk (hz_c.comp continuous_snd)).continuousOn fun u hu ↦
        ⟨⟨hw_pos.le, hw_le_r₀⟩, (hzOf_mem u.2 hu.2).2⟩
    have hx_c : ContinuousOn xOf Q :=
      ((continuousOn_const.sub continuous_fst.continuousOn).mul continuousOn_const).add
        (continuous_fst.continuousOn.mul hxmax_c)
    exact hp_cont.comp_continuousOn
      (hx_c.prodMk (continuousOn_const.prodMk (hz_c.comp continuous_snd).continuousOn))
  have hxOf_mem : ∀ u ∈ Q, xOf u ∈ Icc x_star (-x_star) ∧
      xOf u ≤ x_max (w_star, zOf u.2) := fun u hu ↦ by
    have hsl := hslice w_star ⟨hw_pos.le, hw_le_r₀⟩ (zOf u.2) (hzOf_mem u.2 hu.2).2
    have hle1 : x_star ≤ xOf u := by dsimp only [xOf]; nlinarith [hu.1.1, hsl.1]
    have hle2 : xOf u ≤ x_max (w_star, zOf u.2) := by dsimp only [xOf]; nlinarith [hu.1.2, hsl.1]
    exact ⟨⟨hle1, hle2.trans hsl.2.1.le⟩, hle2⟩
  have hqOf_props : ∀ u ∈ Q, a < (qOf u).1 ∧ (qOf u).1 ≤ u₁ ∧
      (qOf u).2.2.1 = w_star ∧ (qOf u).2.2.2 = zOf u.2 ∧
      (qOf u).2.2.1 / 2 ≤ (qOf u).2.2.2 ∧ (qOf u).2.2.2 ≤ m * (qOf u).2.2.1 := fun u hu ↦ by
    have hz := hzOf_mem u.2 hu.2; have hx := hxOf_mem u hu
    have hsl := hslice w_star ⟨hw_pos.le, hw_le_r₀⟩ (zOf u.2) hz.2
    have htr := htrajs (xOf u) hx.1 w_star ⟨hw_pos.le, hw_le_r₀⟩ (zOf u.2) hz.2
    have hwz := hp_wz (xOf u) w_star (zOf u.2)
    have hdiff := hsl.2.2.2 (xOf u) hx.1 (x_max (w_star, zOf u.2)) ⟨hsl.1.le, hsl.2.1.le⟩ hx.2
    exact ⟨htr.1, by linarith [hsl.2.2.1], hwz.1, hwz.2,
      by rw [hwz.1, hwz.2]; exact hz.1.1, by rw [hwz.1, hwz.2]; exact hz.1.2⟩
  have hback_all : ∀ u ∈ Q,
      (∀ t ≤ (0 : ℝ), Φ u t ∈ shootingBox a u₁ W_max m ∧ 0 < (Φ u t).2.2.1) ∧
      Tendsto (Φ u) atBot (𝓝 E₁) := fun u hu ↦ by
    have hz := hzOf_mem u.2 hu.2; have hx := hxOf_mem u hu; have hqp := hqOf_props u hu
    obtain ⟨_, y, hy0, hy_within, _, hy_norm, hy_lim⟩ :=
      htrajs (xOf u) hx.1 w_star ⟨hw_pos.le, hw_le_r₀⟩ (zOf u.2) hz.2
    obtain ⟨_, h2, h4⟩ := backward_slice_properties hd hc hau hW₀ (le_max_right C_g 0)
      ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
      ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      hV_lip hV_ball hF₁_right_near (fun q hq ↦ ⟨(hg_ball hq).1, (hg_ball hq).2.le⟩)
      (fun q hq ↦ hg_bdd_R q (hball_R q hq)) hqp.2.1 (by rw [hqp.2.2.1]; exact hw_pos)
      hqp.2.2.2.2.1 hqp.2.2.2.2.2 hy0 hy_within hy_norm hy_lim
    exact ⟨fun t ht ↦ let ⟨ha', hu', hWp, hWl, hZ1, hZ2⟩ := h2 t ht
      ⟨⟨⟨ha'.le, hu'⟩, ⟨hWp.le, hWl.le⟩, hZ1, hZ2⟩, hWp⟩, h4⟩
  by_cases hglobal : ∃ u ∈ Q, ∀ t ≥ (0 : ℝ), Φ u t ∈ shootingBox a u₁ W_max m
  · obtain ⟨u, hu, hforw⟩ := hglobal
    have hall_box : ∀ t : ℝ, Φ u t ∈ shootingBox a u₁ W_max m := fun t ↦
      (le_total t 0).elim (fun h ↦ ((hback_all u hu).1 t h).1) (hforw t)
    have hΦ_deriv : ∀ t : ℝ, HasDerivAt (Φ u)
        (travWave4DField (fun x v ↦ F₁ (x, v)) (fun x v ↦ v * g (x, v)) c d (Φ u t)) t :=
      fun t ↦ (hasDerivAt_odeFlow hV_lip (qOf u) t).congr_deriv (hV_box (Φ u t) (hall_box t))
    have hW_pos_all : ∀ t : ℝ, 0 < (Φ u t).2.2.1 := fun t ↦
      (le_total t 0).elim (fun h ↦ ((hback_all u hu).1 t h).2) fun hge ↦
        huangWedge_W_pos_on_Icc hd hc hge (le_max_right C_g 0)
          (fun s _ ↦ (hΦ_deriv s).hasDerivWithinAt)
          (fun s _ ↦ hg_bdd_R _ (hbox_R _ (hall_box s).1 _ (hall_box s).2.1))
          (fun s _ ↦ (hall_box s).2.1.1) (fun s _ ↦ (hall_box s).2.2.1)
          (fun s _ ↦ (hall_box s).2.2.2)
          ⟨0, left_mem_Icc.mpr hge, by simp [Φ, odeFlow_zero, (hqOf_props u hu).2.2.1, hw_pos]⟩
          t (right_mem_Icc.mpr hge)
    refine ⟨Φ u, hΦ_deriv, fun t ↦ ⟨(hall_box t).1, ⟨hW_pos_all t, (hall_box t).2.1.2⟩,
      ⟨(hall_box t).2.2.1, (hall_box t).2.2.2⟩⟩,
      ⟨u₁ + (u₁ - a) / c ^ 2 + M₁, abs_Y_le_of_travWave4D_box hc ha.le hau.le (le_max_right C₁ 0)
        hΦ_deriv (fun t ↦ (hall_box t).1) (fun t ↦ (hall_box t).2.1)
        (fun X hX W hW ↦ hF₁_bdd_R (X, W) (hbox_R X hX W hW))⟩, (hback_all u hu).2⟩
  · exfalso; push Not at hglobal
    let τ : ℝ × ℝ → ℝ := fun u ↦ sInf {t : ℝ | 0 ≤ t ∧ Φ u t ∉ shootingBox a u₁ W_max m}
    have hτ_info := fun u (hu : u ∈ Q) ↦ exitTime_analysis hd hc hW₀ (le_max_right C_g 0) hV_lip
      hV_box hF₁_left hF₁_right
      (fun X hX W hW ↦ ⟨(hg_bounds X hX W hW).1, (hg_bounds X hX W hW).2.trans_lt hgu₁_lt,
        hg_bdd_R (X, W) (hbox_R X hX W hW)⟩)
      hg_nonpos (hqOf_props u hu).1 (by rw [(hqOf_props u hu).2.2.1]; exact hw_lt_W₀)
      (by rw [(hqOf_props u hu).2.2.1]; exact hw_pos)
      (fun t ht ↦ ((hback_all u hu).1 t ht).1) (hglobal u hu)
    have hτ_cont : ContinuousOn τ Q := continuousOn_exitTime hm_gt hV_lip hqOf_cont hglobal
      (fun u hu ↦ (hτ_info u hu).2.2.1) (fun u hu ↦ (hτ_info u hu).2.2.2.2.1)
    let E : ℝ × ℝ → ℝ × ℝ := fun u ↦ (((Φ u (τ u)).1 - a) / (u₁ - a),
      ((Φ u (τ u)).2.2.2 / (Φ u (τ u)).2.2.1 - 1 / 2) / (m - 1 / 2))
    have hΦτ_c : ContinuousOn (fun u ↦ Φ u (τ u)) Q :=
      (continuous_odeFlow hV_lip).comp_continuousOn (hτ_cont.prodMk hqOf_cont)
    have hE_cont : ContinuousOn E Q :=
      (((continuous_fst.comp_continuousOn hΦτ_c).sub continuousOn_const).div_const (u₁ - a)).prodMk
        (((((show Continuous (fun q : E4 ↦ q.2.2.2) by fun_prop).comp_continuousOn hΦτ_c).div
          ((show Continuous (fun q : E4 ↦ q.2.2.1) by fun_prop).comp_continuousOn hΦτ_c)
          fun u hu ↦ ((hτ_info u hu).2.1 (τ u) (right_mem_Icc.mpr (hτ_info u hu).1)).2.1.ne').sub
          continuousOn_const).div_const (m - 1 / 2))
    have hE_mem : ∀ u ∈ Q, E u ∈ Q := fun u hu ↦ by
      have hi := (hτ_info u hu).2.1 (τ u) (right_mem_Icc.mpr (hτ_info u hu).1)
      have hZ1 : 1 / 2 ≤ (Φ u (τ u)).2.2.2 / (Φ u (τ u)).2.2.1 :=
        (le_div_iff₀ hi.2.1).mpr (by linarith [hi.1.2.2.1])
      have hZ2 := (div_le_iff₀ hi.2.1).mpr hi.1.2.2.2
      exact ⟨⟨div_nonneg (sub_nonneg.mpr hi.1.1.1) (sub_pos.mpr hau).le,
        (div_le_one (sub_pos.mpr hau)).mpr (by linarith [hi.1.1.2])⟩,
        ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩⟩
    have hE_bdry : ∀ u ∈ Q, (E u).1 = 0 ∨ (E u).1 = 1 ∨ (E u).2 = 0 ∨ (E u).2 = 1 := fun u hu ↦ by
      have hWne : (Φ u (τ u)).2.2.1 ≠ 0 :=
        ((hτ_info u hu).2.1 (τ u) (right_mem_Icc.mpr (hτ_info u hu).1)).2.1.ne'
      rcases (hτ_info u hu).2.2.2.1 with h | h | h | h
      · exact Or.inl (by dsimp only [E]; rw [h, sub_self, zero_div])
      · exact Or.inr (Or.inl (by dsimp only [E]; rw [h, div_self (sub_pos.mpr hau).ne']))
      · exact Or.inr (Or.inr (Or.inl (by dsimp only [E]; rw [h]; field_simp [hWne]; ring)))
      · exact Or.inr (Or.inr (Or.inr (by
          dsimp only [E]; rw [h, mul_div_cancel_right₀ m hWne, div_self (by linarith)])))
    refine brouwer_square_exit_contradiction hE_cont hE_mem hE_bdry (fun u hu hu1 ↦ ?_)
      (fun u hu hu1 ↦ ?_) (fun u hu hu2 ↦ ?_) (fun u hu hu2 ↦ ?_)
    · have hwz_dist : (w_star, zOf u.2) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) η_w := by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
          abs_of_pos hw_pos, abs_of_pos (lt_of_lt_of_le (half_pos hw_pos) (hzOf_mem u.2 hu.2).1.1)]
        exact max_lt (by nlinarith) ((hzOf_mem u.2 hu.2).1.2.trans_lt hmw_lt_η)
      obtain ⟨hcross, hlt⟩ := hleft_ball (qOf u)
        (by rw [show qOf u = p (x_star, w_star, zOf u.2) by simp [qOf, xOf, hu1]]
            exact hη_w_ball hwz_dist)
      have hτ_le : τ u ≤ T₀ := csInf_le ⟨0, fun _ hs ↦ hs.1⟩
        ⟨hT₀.le, fun hK ↦ not_lt_of_ge hK.1.1 hcross⟩
      have hX_lt := hlt (τ u) ⟨(hτ_info u hu).1, hτ_le⟩
      dsimp only [E]; rw [div_lt_one (sub_pos.mpr hau)]; linarith
    · have hqX : (qOf u).1 = u₁ := by
        have hsl := hslice w_star ⟨hw_pos.le, hw_le_r₀⟩ (zOf u.2) (hzOf_mem u.2 hu.2).2
        dsimp only [qOf]; rw [show xOf u = x_max (w_star, zOf u.2) by simp [xOf, hu1]]
        exact hsl.2.2.1
      dsimp only [E]; rw [show τ u = 0 from (hτ_info u hu).2.2.2.2.2 (Or.inl hqX)]
      simp only [Φ, odeFlow_zero, hqX, div_self (sub_pos.mpr hau).ne']
    · have hqZ : (qOf u).2.2.2 = (qOf u).2.2.1 / 2 := by
        rw [(hqOf_props u hu).2.2.1, (hqOf_props u hu).2.2.2.1]; simp [zOf, hu2]; ring
      dsimp only [E]; rw [show τ u = 0 from (hτ_info u hu).2.2.2.2.2 (Or.inr (Or.inl hqZ))]
      simp only [Φ, odeFlow_zero, hqZ, (hqOf_props u hu).2.2.1]; field_simp [hw_pos.ne']; ring
    · have hqZ : (qOf u).2.2.2 = m * (qOf u).2.2.1 := by
        rw [(hqOf_props u hu).2.2.1, (hqOf_props u hu).2.2.2.1]; simp [zOf, hu2]
      dsimp only [E]; rw [show τ u = 0 from (hτ_info u hu).2.2.2.2.2 (Or.inr (Or.inr hqZ))]
      simp only [Φ, odeFlow_zero, hqZ, (hqOf_props u hu).2.2.1,
        mul_div_cancel_right₀ m hw_pos.ne', div_self (by linarith : m - 1 / 2 ≠ 0)]

end PaperLib.ODE
end
