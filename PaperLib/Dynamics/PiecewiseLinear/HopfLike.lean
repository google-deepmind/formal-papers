module

public import PaperLib.Dynamics.PiecewiseLinear.Lienard

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Parametric Half-Return Curves for Two-Zone Piecewise-Linear Focus-Focus Systems

This module develops the parametric half-return curves at switching offset $z_0 = 1$ for planar
continuous two-zone piecewise-linear Liénard systems $\dot{x} = f(x) - y$, $\dot{y} = x - z_0$ on
`EuclideanSpace ℝ (Fin 2)` in the opposite-stability focus-focus regime $-2 < t_L < 0 < t_R < 2$.

## Main declarations

* `Dynamics.hopfLikeLeftEntry`, `Dynamics.hopfLikeLeftExit`: parametric entry height and exit depth
  on $\{x = 0\}$ at $z_0 = 1$ as functions of the left-zone transit time
  $s \in (0, \pi / \xi_L)$.
* `Dynamics.hopfLikeRightEntry`, `Dynamics.hopfLikeRightExit`: parametric entry depth and exit
  height on $\{x = 0\}$ at $z_0 = 1$ as functions of the right-zone transit time
  $\tau \in (\pi / \xi_R, 2\pi / \xi_R)$, together with reflection identities
  `Dynamics.hopfLikeRightEntry_eq_neg_hopfLikeLeftEntry` and
  `Dynamics.hopfLikeRightExit_eq_neg_hopfLikeLeftExit`.
* `Dynamics.hopfLikeLeftEntry_pos`, `Dynamics.hopfLikeLeftExit_pos`,
  `Dynamics.planarFocusSol_one_hopfLikeLeftEntry_ofLp_zero_neg`,
  `Dynamics.planarTwoZoneFlow_one_half_return_left`: positivity, strict left-half-plane confinement
  on $(0, s)$, and exact left half-return formula at $z_0 = 1$.
* `Dynamics.hopfLikeRightExit_pos`,
  `Dynamics.planarFocusSol_one_hopfLikeRightEntry_ofLp_zero_pos`,
  `Dynamics.planarTwoZoneFlow_one_half_return_right`: positivity, strict right-half-plane
  confinement on $(0, \tau)$, and exact right half-return formula at $z_0 = 1$.
* `Dynamics.continuousOn_hopfLikeLeftEntry`, `Dynamics.continuousOn_hopfLikeLeftExit`,
  `Dynamics.continuousOn_hopfLikeRightEntry`, `Dynamics.continuousOn_hopfLikeRightExit`,
  `Dynamics.tendsto_hopfLikeLeftEntry_nhdsGT_zero`, `Dynamics.tendsto_hopfLikeLeftEntry_nhdsLT_pi`,
  `Dynamics.tendsto_hopfLikeLeftExit_nhdsLT_pi`,
  `Dynamics.tendsto_hopfLikeRightEntry_nhdsGT_pi`,
  `Dynamics.tendsto_hopfLikeRightEntry_nhdsLT_two_pi`, `Dynamics.hasDerivAt_hopfLikeRightEntry`,
  `Dynamics.strictAntiOn_hopfLikeRightEntry_Icc`, `Dynamics.exists_hopfLikeRightEntry_eq`:
  continuity, boundary limits, derivative, strict anti-monotonicity, and surjectivity of
  `hopfLikeRightEntry tR` onto $\mathbb{R}$.

## References

* Jordi Penalva, Mathieu Desroches, Antonio E. Teruel, Catalina Vich, *Slow passage through a
  Hopf-like bifurcation in piecewise linear systems: application to elliptic bursting*,
  arXiv:2111.12416 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set
open scoped Topology

namespace Dynamics

/-! ### Private coordinate, algebraic, and Sturm comparison helpers -/

private theorem euclideanTwo_ext {u v : EuclideanSpace ℝ (Fin 2)}
    (h0 : u.ofLp 0 = v.ofLp 0) (h1 : u.ofLp 1 = v.ofLp 1) : u = v := by
  ext i; fin_cases i; exacts [h0, h1]

private theorem four_sub_sq_pos {s : ℝ} (hs : |s| < 2) : 0 < 4 - s ^ 2 := by
  have hsq : s ^ 2 < 2 ^ 2 := sq_lt_sq.2 (by simpa using hs); linarith

private theorem mul_focusFreq_pos_lt_pi {s t : ℝ} (hs : |s| < 2)
    (ht : t ∈ Set.Ioo 0 (Real.pi / focusFreq s)) :
    0 < focusFreq s * t ∧ focusFreq s * t < Real.pi := by
  have hξ := focusFreq_pos hs
  exact ⟨mul_pos hξ ht.1,
    (mul_lt_mul_of_pos_left ht.2 hξ).trans_eq (mul_div_cancel₀ Real.pi hξ.ne')⟩

private theorem mul_focusFreq_pi_lt_two_pi {s τ : ℝ} (hs : |s| < 2)
    (hτ : τ ∈ Set.Ioo (Real.pi / focusFreq s) (2 * Real.pi / focusFreq s)) :
    Real.pi < focusFreq s * τ ∧ focusFreq s * τ < 2 * Real.pi := by
  have hξ := focusFreq_pos hs
  exact ⟨(mul_div_cancel₀ Real.pi hξ.ne').symm.trans_lt (mul_lt_mul_of_pos_left hτ.1 hξ),
    (mul_lt_mul_of_pos_left hτ.2 hξ).trans_eq (mul_div_cancel₀ (2 * Real.pi) hξ.ne')⟩

private theorem sin_neg_of_pi_lt_of_lt_two_pi {x : ℝ}
    (h1 : Real.pi < x) (h2 : x < 2 * Real.pi) : Real.sin x < 0 := by
  have hpos : 0 < Real.sin (x - Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 h1) (by linarith)
  rw [Real.sin_sub_pi] at hpos
  linarith

private theorem cos_neg_of_pi_div_two_lt_of_lt_pi {x : ℝ}
    (h1 : Real.pi / 2 < x) (h2 : x < Real.pi) : Real.cos x < 0 := by
  have hpos : 0 < Real.cos (Real.pi - x) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [Real.cos_pi_sub] at hpos
  linarith

private theorem cos_neg_of_pi_lt_of_lt_three_pi_div_two {x : ℝ}
    (h1 : Real.pi < x) (h2 : x < 3 * Real.pi / 2) : Real.cos x < 0 := by
  have hpos : 0 < Real.cos (x - Real.pi) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [Real.cos_sub_pi] at hpos
  linarith

private theorem mul_one_sub_half_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x * (1 - x / 2) ≤ Real.sin x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · rcases le_or_gt x 3 with hx_le | hx_gt
    · have h1 := (Real.sin_gt_sub_cube hx_pos).le
      have : x ^ 3 / 6 ≤ x ^ 2 / 2 := by
        have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
        nlinarith
      linarith
    · have hsin_ge : -1 ≤ Real.sin x := Real.neg_one_le_sin x
      have hquad : x * (1 - x / 2) ≤ -1 := by nlinarith
      linarith

private theorem tendsto_div_nhdsWithin_ne_of_hasDerivAt {f g : ℝ → ℝ} {a f' g' : ℝ}
    (hf0 : f a = 0) (hg0 : g a = 0) (hf : HasDerivAt f f' a) (hg : HasDerivAt g g' a)
    (hg' : g' ≠ 0) :
    Tendsto (fun t ↦ f t / g t) (𝓝[≠] a) (𝓝 (f' / g')) := by
  have hdiv : Tendsto (fun t ↦ slope f a t / slope g a t) (𝓝[≠] a) (𝓝 (f' / g')) :=
    (hasDerivAt_iff_tendsto_slope.1 hf).div (hasDerivAt_iff_tendsto_slope.1 hg) hg'
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hta : t - a ≠ 0 := sub_ne_zero.2 ht
  simp only [slope_def_field, hf0, hg0, sub_zero]
  rw [div_div_div_cancel_right₀ hta]

private theorem hasDerivAt_mul_const_sub {ξ τ t : ℝ} :
    HasDerivAt (fun u ↦ ξ * (τ - u)) (-ξ) t := by
  refine (((hasDerivAt_const t τ).sub (hasDerivAt_id t)).const_mul ξ).congr_deriv ?_
  ring

private theorem sturm_neg_of_lower_zero {g g' g'' : ℝ → ℝ} {ξ b : ℝ}
    (hξ : 0 < ξ) (hb : 0 < b) (hξb : ξ * b < Real.pi)
    (hg0 : g 0 = 0) (hgb : g b = 0)
    (hd1 : ∀ t, HasDerivAt g (g' t) t) (hd2 : ∀ t, HasDerivAt g' (g'' t) t)
    (hpos : ∀ t ∈ Set.Ioo 0 b, 0 < g'' t + ξ ^ 2 * g t) :
    ∀ t ∈ Set.Ioo 0 b, g t < 0 := by
  let W : ℝ → ℝ := fun t ↦ g' t * Real.sin (ξ * t) - ξ * g t * Real.cos (ξ * t)
  have hW_deriv : ∀ t, HasDerivAt W ((g'' t + ξ ^ 2 * g t) * Real.sin (ξ * t)) t := fun t ↦ by
    have hlin : HasDerivAt (fun u ↦ ξ * u) ξ t := by simpa using (hasDerivAt_id t).const_mul ξ
    refine (((hd2 t).mul hlin.sin).sub (((hd1 t).const_mul ξ).mul hlin.cos)).congr_deriv ?_
    ring
  have hW_cont : Continuous W := continuous_iff_continuousAt.2 fun t ↦ (hW_deriv t).continuousAt
  have hW_mono : StrictMonoOn W (Set.Icc 0 b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 b) hW_cont.continuousOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hW_deriv t).deriv]
    exact mul_pos (hpos t ht) (Real.sin_pos_of_pos_of_lt_pi (mul_pos hξ ht.1)
      ((mul_lt_mul_of_pos_left ht.2 hξ).trans hξb))
  have hW0 : W 0 = 0 := by simp [W, hg0]
  let q : ℝ → ℝ := fun t ↦ g t / Real.sin (ξ * t)
  have hq_cont : ContinuousOn q (Set.Ioc 0 b) := by
    refine (Continuous.continuousOn ?_).div (Continuous.continuousOn (by fun_prop)) fun t ht ↦ ?_
    · exact continuous_iff_continuousAt.2 fun t ↦ (hd1 t).continuousAt
    · exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos hξ ht.1)
        ((mul_le_mul_of_nonneg_left ht.2 hξ.le).trans_lt hξb)).ne'
  have hq_mono : StrictMonoOn q (Set.Ioc 0 b) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 b) hq_cont fun t ht ↦ ?_
    rw [interior_Ioc] at ht
    have hsin_pos : 0 < Real.sin (ξ * t) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hξ ht.1)
      ((mul_lt_mul_of_pos_left ht.2 hξ).trans hξb)
    have hlin : HasDerivAt (fun u ↦ ξ * u) ξ t := by simpa using (hasDerivAt_id t).const_mul ξ
    have hqd : HasDerivAt q (W t / Real.sin (ξ * t) ^ 2) t := by
      refine ((hd1 t).div hlin.sin hsin_pos.ne').congr_deriv ?_
      dsimp only [W]; ring
    rw [hqd.deriv]
    have hWt : 0 < W t := hW0 ▸ hW_mono ⟨le_rfl, hb.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
    exact div_pos hWt (sq_pos_of_pos hsin_pos)
  intro t ht
  have hqt : q t < q b := hq_mono ⟨ht.1, ht.2.le⟩ ⟨hb, le_rfl⟩ ht.2
  have hqb : q b = 0 := by simp [q, hgb]
  have hsin_pos : 0 < Real.sin (ξ * t) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hξ ht.1)
    ((mul_lt_mul_of_pos_left ht.2 hξ).trans hξb)
  rw [hqb] at hqt
  by_contra! h
  linarith [div_nonneg h hsin_pos.le]

private theorem sturm_neg_on_first_half_of_neg_at_zero {g g' g'' : ℝ → ℝ} {ξ t₁ : ℝ}
    (hξ : 0 < ξ) (ht₁ : 0 < t₁) (hξt₁ : ξ * t₁ = Real.pi)
    (hg0 : g 0 = 0) (hg'0 : g' 0 < 0)
    (hd1 : ∀ t, HasDerivAt g (g' t) t) (hd2 : ∀ t, HasDerivAt g' (g'' t) t)
    (hneg : ∀ t ∈ Set.Ioo 0 t₁, g'' t + ξ ^ 2 * g t < 0) :
    ∀ t ∈ Set.Ioc 0 t₁, g t < 0 := by
  let W : ℝ → ℝ := fun t ↦ g' t * Real.sin (ξ * t) - ξ * g t * Real.cos (ξ * t)
  have hW_deriv : ∀ t, HasDerivAt W ((g'' t + ξ ^ 2 * g t) * Real.sin (ξ * t)) t := fun t ↦ by
    have hlin : HasDerivAt (fun u ↦ ξ * u) ξ t := by simpa using (hasDerivAt_id t).const_mul ξ
    refine (((hd2 t).mul hlin.sin).sub (((hd1 t).const_mul ξ).mul hlin.cos)).congr_deriv ?_
    ring
  have hW_cont : Continuous W := continuous_iff_continuousAt.2 fun t ↦ (hW_deriv t).continuousAt
  have hW_anti : StrictAntiOn W (Set.Icc 0 t₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 t₁) hW_cont.continuousOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hW_deriv t).deriv]
    exact mul_neg_of_neg_of_pos (hneg t ht) (Real.sin_pos_of_pos_of_lt_pi (mul_pos hξ ht.1)
      (hξt₁ ▸ mul_lt_mul_of_pos_left ht.2 hξ))
  have hW0 : W 0 = 0 := by simp [W, hg0]
  have hgt₁ : g t₁ < 0 := by
    have hWt₁ : W t₁ < 0 := hW0 ▸ hW_anti ⟨le_rfl, ht₁.le⟩ ⟨ht₁.le, le_rfl⟩ ht₁
    have hval : W t₁ = ξ * g t₁ := by simp [W, hξt₁, Real.sin_pi, Real.cos_pi]
    by_contra! h
    nlinarith
  let q : ℝ → ℝ := fun t ↦ g t / Real.sin (ξ * t)
  have hq_cont : ContinuousOn q (Set.Ioo 0 t₁) := by
    refine (Continuous.continuousOn ?_).div (Continuous.continuousOn (by fun_prop)) fun t ht ↦ ?_
    · exact continuous_iff_continuousAt.2 fun t ↦ (hd1 t).continuousAt
    · exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos hξ ht.1)
        (hξt₁ ▸ mul_lt_mul_of_pos_left ht.2 hξ)).ne'
  have hq_anti : StrictAntiOn q (Set.Ioo 0 t₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 t₁) hq_cont fun t ht ↦ ?_
    rw [interior_Ioo] at ht
    have hsin_pos : 0 < Real.sin (ξ * t) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hξ ht.1)
      (hξt₁ ▸ mul_lt_mul_of_pos_left ht.2 hξ)
    have hlin : HasDerivAt (fun u ↦ ξ * u) ξ t := by simpa using (hasDerivAt_id t).const_mul ξ
    have hqd : HasDerivAt q (W t / Real.sin (ξ * t) ^ 2) t := by
      refine ((hd1 t).div hlin.sin hsin_pos.ne').congr_deriv ?_
      dsimp only [W]; ring
    rw [hqd.deriv]
    have hWt : W t < 0 := hW0 ▸ hW_anti ⟨le_rfl, ht₁.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
    exact div_neg_of_neg_of_pos hWt (sq_pos_of_pos hsin_pos)
  have hq_lim : Tendsto q (𝓝[>] 0) (𝓝 (g' 0 / ξ)) := by
    have hsin_d : HasDerivAt (fun u ↦ Real.sin (ξ * u)) ξ 0 := by
      have hlin : HasDerivAt (fun u ↦ ξ * u) ξ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul ξ
      simpa using hlin.sin
    exact (tendsto_div_nhdsWithin_ne_of_hasDerivAt hg0 (by simp) (hd1 0) hsin_d hξ.ne').mono_left
      (nhdsWithin_mono _ fun _ h ↦ ne_of_gt h)
  intro t ht
  rcases ht.2.eq_or_lt with rfl | hlt
  · exact hgt₁
  · have hlim_neg : g' 0 / ξ < 0 := div_neg_of_neg_of_pos hg'0 hξ
    have hev : ∀ᶠ u in 𝓝[>] 0, q t < q u := by
      filter_upwards [Ioo_mem_nhdsGT ht.1] with u hu
      exact hq_anti ⟨hu.1, hu.2.trans hlt⟩ ⟨ht.1, hlt⟩ hu.2
    have hqt_le : q t ≤ g' 0 / ξ := ge_of_tendsto hq_lim (hev.mono fun _ h ↦ h.le)
    have hqt_neg : q t < 0 := hqt_le.trans_lt hlim_neg
    have hsin_pos : 0 < Real.sin (ξ * t) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hξ ht.1)
      (hξt₁ ▸ mul_lt_mul_of_pos_left hlt hξ)
    by_contra! h
    linarith [div_nonneg h hsin_pos.le]

private theorem sturm_neg_on_second_half_of_pos_at_end {g g' g'' : ℝ → ℝ} {ξ t₁ τ : ℝ}
    (hξ : 0 < ξ) (ht₁τ : t₁ < τ) (hξ_span : ξ * (τ - t₁) < Real.pi)
    (hgτ : g τ = 0) (hg'τ : 0 < g' τ)
    (hd1 : ∀ t, HasDerivAt g (g' t) t) (hd2 : ∀ t, HasDerivAt g' (g'' t) t)
    (hneg : ∀ t ∈ Set.Ioo t₁ τ, g'' t + ξ ^ 2 * g t < 0) :
    ∀ t ∈ Set.Ico t₁ τ, g t < 0 := by
  let V : ℝ → ℝ := fun t ↦ g' t * Real.sin (ξ * (τ - t)) + ξ * g t * Real.cos (ξ * (τ - t))
  have hV_deriv : ∀ t, HasDerivAt V ((g'' t + ξ ^ 2 * g t) * Real.sin (ξ * (τ - t))) t := fun t ↦ by
    have hlin : HasDerivAt (fun u ↦ ξ * (τ - u)) (-ξ) t := hasDerivAt_mul_const_sub
    refine (((hd2 t).mul hlin.sin).add (((hd1 t).const_mul ξ).mul hlin.cos)).congr_deriv ?_
    ring
  have hV_cont : Continuous V := continuous_iff_continuousAt.2 fun t ↦ (hV_deriv t).continuousAt
  have hV_anti : StrictAntiOn V (Set.Icc t₁ τ) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc t₁ τ) hV_cont.continuousOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hV_deriv t).deriv]
    exact mul_neg_of_neg_of_pos (hneg t ht) (Real.sin_pos_of_pos_of_lt_pi
      (mul_pos hξ (sub_pos.2 ht.2)) ((mul_lt_mul_of_pos_left (sub_lt_sub_left ht.1 τ) hξ).trans
        hξ_span))
  have hVτ : V τ = 0 := by simp [V, hgτ]
  let q : ℝ → ℝ := fun t ↦ g t / Real.sin (ξ * (τ - t))
  have hq_cont : ContinuousOn q (Set.Ico t₁ τ) := by
    refine (Continuous.continuousOn ?_).div (Continuous.continuousOn (by fun_prop)) fun t ht ↦ ?_
    · exact continuous_iff_continuousAt.2 fun t ↦ (hd1 t).continuousAt
    · exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos hξ (sub_pos.2 ht.2))
        ((mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1 τ) hξ.le).trans_lt hξ_span)).ne'
  have hq_mono : StrictMonoOn q (Set.Ico t₁ τ) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico t₁ τ) hq_cont fun t ht ↦ ?_
    rw [interior_Ico] at ht
    have hsin_pos : 0 < Real.sin (ξ * (τ - t)) := Real.sin_pos_of_pos_of_lt_pi
      (mul_pos hξ (sub_pos.2 ht.2))
      ((mul_lt_mul_of_pos_left (sub_lt_sub_left ht.1 τ) hξ).trans hξ_span)
    have hlin : HasDerivAt (fun u ↦ ξ * (τ - u)) (-ξ) t := hasDerivAt_mul_const_sub
    have hqd : HasDerivAt q (V t / Real.sin (ξ * (τ - t)) ^ 2) t := by
      refine ((hd1 t).div hlin.sin hsin_pos.ne').congr_deriv ?_
      dsimp only [V]; ring
    rw [hqd.deriv]
    have hVt : 0 < V t := hVτ ▸ hV_anti ⟨ht.1.le, ht.2.le⟩ ⟨ht₁τ.le, le_rfl⟩ ht.2
    exact div_pos hVt (sq_pos_of_pos hsin_pos)
  have hq_lim : Tendsto q (𝓝[<] τ) (𝓝 (g' τ / (-ξ))) := by
    have hsin_d : HasDerivAt (fun u ↦ Real.sin (ξ * (τ - u))) (-ξ) τ := by
      have hlin : HasDerivAt (fun u ↦ ξ * (τ - u)) (-ξ) τ := hasDerivAt_mul_const_sub
      simpa using hlin.sin
    exact (tendsto_div_nhdsWithin_ne_of_hasDerivAt hgτ (by simp) (hd1 τ) hsin_d
      (neg_ne_zero.2 hξ.ne')).mono_left (nhdsWithin_mono _ fun _ h ↦ ne_of_lt h)
  intro t ht
  have hlim_neg : g' τ / (-ξ) < 0 := div_neg_of_pos_of_neg hg'τ (neg_lt_zero.2 hξ)
  have hev : ∀ᶠ u in 𝓝[<] τ, q t < q u := by
    filter_upwards [Ioo_mem_nhdsLT ht.2] with u hu
    exact hq_mono ht ⟨ht.1.trans hu.1.le, hu.2⟩ hu.1
  have hqt_le : q t ≤ g' τ / (-ξ) := ge_of_tendsto hq_lim (hev.mono fun _ h ↦ h.le)
  have hqt_neg : q t < 0 := hqt_le.trans_lt hlim_neg
  have hsin_pos : 0 < Real.sin (ξ * (τ - t)) := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos hξ (sub_pos.2 ht.2))
    ((mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1 τ) hξ.le).trans_lt hξ_span)
  by_contra! h
  linarith [div_nonneg h hsin_pos.le]

/-! ### 1. Parametric half-return curves at `z₀ = 1` -/

/-- Left-zone entry height `y₀(s)` at `z₀ = 1` for a half-return excursion of transit time `s` in
`{x ≤ 0}`: `(0, y₀(s))` enters `{x < 0}` at `t = 0` and returns to `{x = 0}` at `t = s`. -/
noncomputable def hopfLikeLeftEntry (tL s : ℝ) : ℝ :=
  tL / 2 + focusFreq tL * (Real.exp (-tL * s / 2) - Real.cos (focusFreq tL * s)) /
    Real.sin (focusFreq tL * s)

/-- Definitional expansion of `Dynamics.hopfLikeLeftEntry`. -/
theorem hopfLikeLeftEntry_def (tL s : ℝ) :
    hopfLikeLeftEntry tL s =
      tL / 2 + focusFreq tL * (Real.exp (-tL * s / 2) - Real.cos (focusFreq tL * s)) /
        Real.sin (focusFreq tL * s) := by rfl

/-- Left-zone exit depth `y₁(s)` at `z₀ = 1` for a half-return excursion of transit time `s` in
`{x ≤ 0}`, so `(0, hopfLikeLeftEntry tL s)` exits at `(0, -hopfLikeLeftExit tL s)`. -/
noncomputable def hopfLikeLeftExit (tL s : ℝ) : ℝ :=
  -tL / 2 + focusFreq tL * (Real.exp (tL * s / 2) - Real.cos (focusFreq tL * s)) /
    Real.sin (focusFreq tL * s)

/-- Definitional expansion of `Dynamics.hopfLikeLeftExit`. -/
theorem hopfLikeLeftExit_def (tL s : ℝ) :
    hopfLikeLeftExit tL s =
      -tL / 2 + focusFreq tL * (Real.exp (tL * s / 2) - Real.cos (focusFreq tL * s)) /
        Real.sin (focusFreq tL * s) := by rfl

/-- Right-zone entry depth `y₁(τ)` at `z₀ = 1` for an excursion of transit time `τ` in `{x ≥ 0}`:
`(0, -y₁(τ))` enters `{x > 0}` at `t = 0` and returns to `{x = 0}` at `t = τ`. -/
noncomputable def hopfLikeRightEntry (tR τ : ℝ) : ℝ :=
  -tR / 2 + focusFreq tR * (Real.cos (focusFreq tR * τ) - Real.exp (-tR * τ / 2)) /
    Real.sin (focusFreq tR * τ)

/-- Definitional expansion of `Dynamics.hopfLikeRightEntry`. -/
theorem hopfLikeRightEntry_def (tR τ : ℝ) :
    hopfLikeRightEntry tR τ =
      -tR / 2 + focusFreq tR * (Real.cos (focusFreq tR * τ) - Real.exp (-tR * τ / 2)) /
        Real.sin (focusFreq tR * τ) := by rfl

/-- Right-zone exit height `y₊(τ)` at `z₀ = 1` for an excursion of transit time `τ` in `{x ≥ 0}`,
so `(0, -hopfLikeRightEntry tR τ)` exits at `(0, hopfLikeRightExit tR τ)`. -/
noncomputable def hopfLikeRightExit (tR τ : ℝ) : ℝ :=
  tR / 2 + focusFreq tR * (Real.cos (focusFreq tR * τ) - Real.exp (tR * τ / 2)) /
    Real.sin (focusFreq tR * τ)

/-- Definitional expansion of `Dynamics.hopfLikeRightExit`. -/
theorem hopfLikeRightExit_def (tR τ : ℝ) :
    hopfLikeRightExit tR τ =
      tR / 2 + focusFreq tR * (Real.cos (focusFreq tR * τ) - Real.exp (tR * τ / 2)) /
        Real.sin (focusFreq tR * τ) := by rfl

/-- Reflection relation `hopfLikeRightEntry s t = -hopfLikeLeftEntry s t`. -/
@[grind =] theorem hopfLikeRightEntry_eq_neg_hopfLikeLeftEntry (s t : ℝ) :
    hopfLikeRightEntry s t = -hopfLikeLeftEntry s t := by
  rw [hopfLikeRightEntry_def, hopfLikeLeftEntry_def]; ring

/-- Reflection relation `hopfLikeRightExit s t = -hopfLikeLeftExit s t`. -/
@[grind =] theorem hopfLikeRightExit_eq_neg_hopfLikeLeftExit (s t : ℝ) :
    hopfLikeRightExit s t = -hopfLikeLeftExit s t := by
  rw [hopfLikeRightExit_def, hopfLikeLeftExit_def]; ring

private theorem planarFocusSol_one_hopfLikeLeftEntry_ofLp_zero_eq {s τ : ℝ} (hs : |s| < 2)
    (hsin : Real.sin (focusFreq s * τ) ≠ 0) (t : ℝ) :
    Real.exp (-s * t / 2) * Real.sin (focusFreq s * τ) *
        (planarFocusSol s 1 t (WithLp.toLp 2 ![0, hopfLikeLeftEntry s τ])).ofLp 0 =
      Real.exp (-s * t / 2) * Real.sin (focusFreq s * τ) -
        Real.exp (-s * τ / 2) * Real.sin (focusFreq s * t) -
        Real.sin (focusFreq s * (τ - t)) := by
  have hD_ne : √(4 - s ^ 2) ≠ 0 := (Real.sqrt_pos.2 (four_sub_sq_pos hs)).ne'
  have hsin' : Real.sin (√(4 - s ^ 2) / 2 * τ) ≠ 0 := by rwa [focusFreq_def] at hsin
  have hexp : Real.exp (-s * t / 2) * Real.exp (s * t / 2) = 1 := by
    rw [← Real.exp_add, show -s * t / 2 + s * t / 2 = 0 by ring, Real.exp_zero]
  rw [planarFocusSol_ofLp_zero, hopfLikeLeftEntry_def, focusFreq_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsin_sub :
      Real.sin (√(4 - s ^ 2) / 2 * (τ - t)) =
        Real.sin (√(4 - s ^ 2) / 2 * τ) * Real.cos (√(4 - s ^ 2) / 2 * t) -
          Real.cos (√(4 - s ^ 2) / 2 * τ) * Real.sin (√(4 - s ^ 2) / 2 * t) := by
    rw [mul_sub, Real.sin_sub]
  rw [hsin_sub]
  set D := √(4 - s ^ 2)
  set snτ := Real.sin (D / 2 * τ)
  set csτ := Real.cos (D / 2 * τ)
  set snt := Real.sin (D / 2 * t)
  set cst := Real.cos (D / 2 * t)
  set emτ := Real.exp (-s * τ / 2)
  set emt := Real.exp (-s * t / 2)
  set ept := Real.exp (s * t / 2)
  have hnum : s * (0 - 1) - 2 * (s / 2 + D / 2 * (emτ - csτ) / snτ - s * 1) =
      -D * (emτ - csτ) / snτ := by ring
  rw [hnum]
  apply mul_left_cancel₀ hD_ne
  calc D * (emt * snτ * (1 + ept * ((0 - 1) * cst + -D * (emτ - csτ) / snτ / D * snt)))
      = emt * snτ * D + (emt * ept) * (-(D * snτ * cst) +
          (snτ * (-D * (emτ - csτ) / snτ) / D * D) * snt) := by ring
    _ = emt * snτ * D + 1 * (-(D * snτ * cst) + (-D * (emτ - csτ)) * snt) := by
          rw [hexp, mul_div_cancel₀ _ hsin', div_mul_cancel₀ _ hD_ne]
    _ = D * (emt * snτ - emτ * snt - (snτ * cst - csτ * snt)) := by ring

private theorem planarFocusSol_one_hopfLikeLeftEntry_apply_self {s τ : ℝ} (hs : |s| < 2)
    (hsin : Real.sin (focusFreq s * τ) ≠ 0) :
    planarFocusSol s 1 τ (WithLp.toLp 2 ![0, hopfLikeLeftEntry s τ]) =
      WithLp.toLp 2 ![0, -hopfLikeLeftExit s τ] := by
  have h4 := four_sub_sq_pos hs
  have hD_ne : √(4 - s ^ 2) ≠ 0 := (Real.sqrt_pos.2 h4).ne'
  have hsin' : Real.sin (√(4 - s ^ 2) / 2 * τ) ≠ 0 := by rwa [focusFreq_def] at hsin
  have hD_sq : √(4 - s ^ 2) ^ 2 = 4 - s ^ 2 := Real.sq_sqrt h4.le
  have hexp : Real.exp (s * τ / 2) * Real.exp (-s * τ / 2) = 1 := by
    rw [← Real.exp_add, show s * τ / 2 + -s * τ / 2 = 0 by ring, Real.exp_zero]
  have htrig : Real.cos (√(4 - s ^ 2) / 2 * τ) ^ 2 +
      Real.sin (√(4 - s ^ 2) / 2 * τ) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  apply euclideanTwo_ext
  · have hx := planarFocusSol_one_hopfLikeLeftEntry_ofLp_zero_eq hs hsin τ
    simp only [sub_self, mul_zero, Real.sin_zero] at hx
    have hne : Real.exp (-s * τ / 2) * Real.sin (focusFreq s * τ) ≠ 0 :=
      mul_ne_zero (Real.exp_ne_zero _) hsin
    simpa using (mul_eq_zero.1 hx).resolve_left hne
  · simp only [planarFocusSol_ofLp_one, hopfLikeLeftEntry_def, hopfLikeLeftExit_def,
      focusFreq_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    set D := √(4 - s ^ 2)
    set sn := Real.sin (D / 2 * τ)
    set cs := Real.cos (D / 2 * τ)
    set ep := Real.exp (s * τ / 2)
    set em := Real.exp (-s * τ / 2)
    apply mul_left_cancel₀ (mul_ne_zero hD_ne hsin')
    have hy₀ : sn * (s / 2 + D / 2 * (em - cs) / sn - s * 1) =
        -(s / 2) * sn + (D / 2) * (em - cs) := by
      calc sn * (s / 2 + D / 2 * (em - cs) / sn - s * 1)
          = -(s / 2) * sn + sn * (D / 2 * (em - cs) / sn) := by ring
        _ = -(s / 2) * sn + (D / 2) * (em - cs) := by rw [mul_div_cancel₀ _ hsin']
    calc D * sn * (s * 1 + ep * ((s / 2 + D / 2 * (em - cs) / sn - s * 1) * cs +
            (2 * (0 - 1) - s * (s / 2 + D / 2 * (em - cs) / sn - s * 1)) / D * sn))
        = D * s * sn + ep * (D * cs * (sn * (s / 2 + D / 2 * (em - cs) / sn - s * 1)) +
            sn * (-2 * sn - s * (sn * (s / 2 + D / 2 * (em - cs) / sn - s * 1))) / D * D) := by
          ring
      _ = D * s * sn + ep * (D * cs * (-(s / 2) * sn + (D / 2) * (em - cs)) +
            sn * (-2 * sn - s * (-(s / 2) * sn + (D / 2) * (em - cs)))) := by
          rw [hy₀, div_mul_cancel₀ _ hD_ne]
      _ = D * s * sn + ep * (((D ^ 2 + s ^ 2 - 4) / 2) * sn ^ 2 +
            (D ^ 2 / 2) * (em * cs - (cs ^ 2 + sn ^ 2)) - (D * s / 2) * sn * em) := by
          ring
      _ = D * s * sn + ep * ((D ^ 2 / 2) * (em * cs - 1) - (D * s / 2) * sn * em) := by
          rw [hD_sq, htrig]; ring
      _ = D * s * sn + (D ^ 2 / 2) * (ep * em * cs - ep) - (D * s / 2) * sn * (ep * em) := by
          ring
      _ = (D * s / 2) * sn - (D ^ 2 / 2) * (ep - cs) := by
          rw [hexp]; ring
      _ = D * sn * -(-s / 2 + D / 2 * (ep - cs) / sn) := by
          calc (D * s / 2) * sn - (D ^ 2 / 2) * (ep - cs)
              = (D * s / 2) * sn - D * (sn * (D / 2 * (ep - cs) / sn)) := by
                rw [mul_div_cancel₀ _ hsin']; ring
            _ = D * sn * -(-s / 2 + D / 2 * (ep - cs) / sn) := by ring

/-- Positivity of `Dynamics.hopfLikeLeftEntry tL s` for `-2 < tL < 0` and
`s ∈ Ioo 0 (π / focusFreq tL)`. -/
theorem hopfLikeLeftEntry_pos {tL s : ℝ} (htL₁ : -2 < tL) (htL₂ : tL < 0)
    (hs : s ∈ Set.Ioo 0 (Real.pi / focusFreq tL)) :
    0 < hopfLikeLeftEntry tL s := by
  have htL_abs : |tL| < 2 := abs_lt.2 ⟨htL₁, htL₂.trans (by norm_num)⟩
  have hξ := focusFreq_pos htL_abs
  obtain ⟨hθ_pos, hθ_pi⟩ := mul_focusFreq_pos_lt_pi htL_abs hs
  have hsin_pos : 0 < Real.sin (focusFreq tL * s) := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_pi
  have hsin_le : Real.sin (focusFreq tL * s) ≤ focusFreq tL * s := Real.sin_le hθ_pos.le
  have hu_pos : 0 < -tL * s / 2 := by nlinarith [hs.1]
  have hexp_gt : 1 + (-tL * s / 2) < Real.exp (-tL * s / 2) := by
    linarith [Real.add_one_lt_exp hu_pos.ne']
  have hcos_le : Real.cos (focusFreq tL * s) ≤ 1 := Real.cos_le_one _
  have hnum_gt : -tL * s / 2 < Real.exp (-tL * s / 2) - Real.cos (focusFreq tL * s) := by linarith
  have hdiv : (-tL * s / 2) / (focusFreq tL * s) <
      (Real.exp (-tL * s / 2) - Real.cos (focusFreq tL * s)) / Real.sin (focusFreq tL * s) := by
    calc (-tL * s / 2) / (focusFreq tL * s)
        ≤ (-tL * s / 2) / Real.sin (focusFreq tL * s) :=
          div_le_div_of_nonneg_left hu_pos.le hsin_pos hsin_le
      _ < (Real.exp (-tL * s / 2) - Real.cos (focusFreq tL * s)) / Real.sin (focusFreq tL * s) :=
          div_lt_div_of_pos_right hnum_gt hsin_pos
  have hmul := mul_lt_mul_of_pos_left hdiv hξ
  have hsimp : focusFreq tL * ((-tL * s / 2) / (focusFreq tL * s)) = -tL / 2 := by
    field_simp [hξ.ne', hs.1.ne']
  rw [hopfLikeLeftEntry_def, mul_div_assoc]
  linarith

/-- Positivity of `Dynamics.hopfLikeLeftExit tL s` for `-2 < tL < 0` and
`s ∈ Ioo 0 (π / focusFreq tL)`. -/
theorem hopfLikeLeftExit_pos {tL s : ℝ} (htL₁ : -2 < tL) (htL₂ : tL < 0)
    (hs : s ∈ Set.Ioo 0 (Real.pi / focusFreq tL)) :
    0 < hopfLikeLeftExit tL s := by
  have htL_abs : |tL| < 2 := abs_lt.2 ⟨htL₁, htL₂.trans (by norm_num)⟩
  have hξ := focusFreq_pos htL_abs
  obtain ⟨hθ_pos, hθ_pi⟩ := mul_focusFreq_pos_lt_pi htL_abs hs
  have hsin_pos : 0 < Real.sin (focusFreq tL * s) := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_pi
  have hfreq_id : (tL / 2) ^ 2 + focusFreq tL ^ 2 = 1 := by
    rw [focusFreq_def]
    have hsq : Real.sqrt (4 - tL ^ 2) ^ 2 = 4 - tL ^ 2 := Real.sq_sqrt (four_sub_sq_pos htL_abs).le
    calc (tL / 2) ^ 2 + (Real.sqrt (4 - tL ^ 2) / 2) ^ 2
        = (tL ^ 2 + Real.sqrt (4 - tL ^ 2) ^ 2) / 4 := by ring
      _ = 1 := by linarith
  let k : ℝ → ℝ := fun u ↦
    Real.exp (-tL * u / 2) *
      (focusFreq tL * Real.cos (focusFreq tL * u) + (tL / 2) * Real.sin (focusFreq tL * u))
  have hk_deriv : ∀ u, HasDerivAt k (-Real.exp (-tL * u / 2) * Real.sin (focusFreq tL * u)) u :=
    fun u ↦ by
      have he : HasDerivAt (fun r ↦ Real.exp (-tL * r / 2))
          (Real.exp (-tL * u / 2) * (-tL / 2)) u := by
        have hl : HasDerivAt (fun r ↦ -tL * r / 2) (-tL / 2) u := by
          simpa [one_mul] using ((hasDerivAt_id u).const_mul (-tL)).div_const 2
        exact hl.exp
      have hlin : HasDerivAt (fun r ↦ focusFreq tL * r) (focusFreq tL) u := by
        simpa using (hasDerivAt_id u).const_mul (focusFreq tL)
      have htrig := (hlin.cos.const_mul (focusFreq tL)).add (hlin.sin.const_mul (tL / 2))
      refine (he.mul htrig).congr_deriv ?_
      calc Real.exp (-tL * u / 2) * (-tL / 2) *
              (focusFreq tL * Real.cos (focusFreq tL * u) + tL / 2 * Real.sin (focusFreq tL * u)) +
            Real.exp (-tL * u / 2) *
              (focusFreq tL * (-Real.sin (focusFreq tL * u) * focusFreq tL) +
                tL / 2 * (Real.cos (focusFreq tL * u) * focusFreq tL))
          = -Real.exp (-tL * u / 2) * ((tL / 2) ^ 2 + focusFreq tL ^ 2) *
              Real.sin (focusFreq tL * u) := by ring
        _ = -Real.exp (-tL * u / 2) * Real.sin (focusFreq tL * u) := by rw [hfreq_id, mul_one]
  have hk_cont : Continuous k := continuous_iff_continuousAt.2 fun u ↦ (hk_deriv u).continuousAt
  have hk_anti : StrictAntiOn k (Set.Icc 0 s) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 s) hk_cont.continuousOn fun u hu ↦ ?_
    rw [interior_Icc] at hu
    rw [(hk_deriv u).deriv]
    have hθ_u := mul_focusFreq_pos_lt_pi htL_abs ⟨hu.1, hu.2.trans hs.2⟩
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos _))
      (Real.sin_pos_of_pos_of_lt_pi hθ_u.1 hθ_u.2)
  have hks_lt : k s < k 0 := hk_anti ⟨le_rfl, hs.1.le⟩ ⟨hs.1.le, le_rfl⟩ hs.1
  have hk0 : k 0 = focusFreq tL := by simp [k]
  have hmul_pos : 0 < Real.exp (tL * s / 2) * (focusFreq tL - k s) :=
    mul_pos (Real.exp_pos _) (sub_pos.2 (hk0 ▸ hks_lt))
  have hexp_id : Real.exp (tL * s / 2) * Real.exp (-tL * s / 2) = 1 := by
    rw [← Real.exp_add, show tL * s / 2 + -tL * s / 2 = 0 by ring, Real.exp_zero]
  have hid : Real.sin (focusFreq tL * s) * hopfLikeLeftExit tL s =
      Real.exp (tL * s / 2) * (focusFreq tL - k s) := by
    calc Real.sin (focusFreq tL * s) * hopfLikeLeftExit tL s
        = -(tL / 2) * Real.sin (focusFreq tL * s) +
            focusFreq tL * (Real.exp (tL * s / 2) - Real.cos (focusFreq tL * s)) := by
          rw [hopfLikeLeftExit_def]
          field_simp [hsin_pos.ne']
      _ = Real.exp (tL * s / 2) * focusFreq tL -
            (Real.exp (tL * s / 2) * Real.exp (-tL * s / 2)) *
              (focusFreq tL * Real.cos (focusFreq tL * s) +
                (tL / 2) * Real.sin (focusFreq tL * s)) := by
          rw [hexp_id]; ring
      _ = Real.exp (tL * s / 2) * (focusFreq tL - k s) := by
          dsimp only [k]; ring
  nlinarith

/-- Starting at `(0, hopfLikeLeftEntry tL s)` at `z₀ = 1` (`-2 < tL < 0`,
`s ∈ Ioo 0 (π / focusFreq tL)`), the focus spiral stays strictly in `{x < 0}` on `(0, s)`. -/
theorem planarFocusSol_one_hopfLikeLeftEntry_ofLp_zero_neg {tL s t : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0)
    (hs : s ∈ Set.Ioo 0 (Real.pi / focusFreq tL)) (ht : t ∈ Set.Ioo 0 s) :
    (planarFocusSol tL 1 t (WithLp.toLp 2 ![0, hopfLikeLeftEntry tL s])).ofLp 0 < 0 := by
  have htL_abs : |tL| < 2 := abs_lt.2 ⟨htL₁, htL₂.trans (by norm_num)⟩
  have hξ := focusFreq_pos htL_abs
  obtain ⟨hθ_pos, hθ_pi⟩ := mul_focusFreq_pos_lt_pi htL_abs hs
  have hsin_s : 0 < Real.sin (focusFreq tL * s) := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_pi
  let g : ℝ → ℝ := fun u ↦
    Real.exp (-tL * u / 2) * Real.sin (focusFreq tL * s) -
      Real.exp (-tL * s / 2) * Real.sin (focusFreq tL * u) -
      Real.sin (focusFreq tL * (s - u))
  let g' : ℝ → ℝ := fun u ↦
    (-tL / 2) * Real.exp (-tL * u / 2) * Real.sin (focusFreq tL * s) -
      focusFreq tL * Real.exp (-tL * s / 2) * Real.cos (focusFreq tL * u) +
      focusFreq tL * Real.cos (focusFreq tL * (s - u))
  let g'' : ℝ → ℝ := fun u ↦
    (-tL / 2) ^ 2 * Real.exp (-tL * u / 2) * Real.sin (focusFreq tL * s) +
      focusFreq tL ^ 2 * Real.exp (-tL * s / 2) * Real.sin (focusFreq tL * u) +
      focusFreq tL ^ 2 * Real.sin (focusFreq tL * (s - u))
  have hd1 : ∀ u, HasDerivAt g (g' u) u := fun u ↦ by
    have he : HasDerivAt (fun r ↦ Real.exp (-tL * r / 2))
        (Real.exp (-tL * u / 2) * (-tL / 2)) u := by
      have hl : HasDerivAt (fun r ↦ -tL * r / 2) (-tL / 2) u := by
        simpa [one_mul] using ((hasDerivAt_id u).const_mul (-tL)).div_const 2
      exact hl.exp
    have hl1 : HasDerivAt (fun r ↦ focusFreq tL * r) (focusFreq tL) u := by
      simpa using (hasDerivAt_id u).const_mul (focusFreq tL)
    have hl2 : HasDerivAt (fun r ↦ focusFreq tL * (s - r)) (-focusFreq tL) u :=
      hasDerivAt_mul_const_sub
    refine (((he.mul_const (Real.sin (focusFreq tL * s))).sub
      (hl1.sin.const_mul (Real.exp (-tL * s / 2)))).sub hl2.sin).congr_deriv ?_
    dsimp only [g']; ring
  have hd2 : ∀ u, HasDerivAt g' (g'' u) u := fun u ↦ by
    have he : HasDerivAt (fun r ↦ Real.exp (-tL * r / 2))
        (Real.exp (-tL * u / 2) * (-tL / 2)) u := by
      have hl : HasDerivAt (fun r ↦ -tL * r / 2) (-tL / 2) u := by
        simpa [one_mul] using ((hasDerivAt_id u).const_mul (-tL)).div_const 2
      exact hl.exp
    have hl1 : HasDerivAt (fun r ↦ focusFreq tL * r) (focusFreq tL) u := by
      simpa using (hasDerivAt_id u).const_mul (focusFreq tL)
    have hl2 : HasDerivAt (fun r ↦ focusFreq tL * (s - r)) (-focusFreq tL) u :=
      hasDerivAt_mul_const_sub
    refine ((((he.const_mul (-tL / 2)).mul_const (Real.sin (focusFreq tL * s))).sub
      (hl1.cos.const_mul (focusFreq tL * Real.exp (-tL * s / 2)))).add
      (hl2.cos.const_mul (focusFreq tL))).congr_deriv ?_
    dsimp only [g'']; ring
  have hfreq_id : (-tL / 2) ^ 2 + focusFreq tL ^ 2 = 1 := by
    rw [focusFreq_def]
    have hsq : Real.sqrt (4 - tL ^ 2) ^ 2 = 4 - tL ^ 2 := Real.sq_sqrt (four_sub_sq_pos htL_abs).le
    calc (-tL / 2) ^ 2 + (Real.sqrt (4 - tL ^ 2) / 2) ^ 2
        = (tL ^ 2 + Real.sqrt (4 - tL ^ 2) ^ 2) / 4 := by ring
      _ = 1 := by linarith
  have hsturm : ∀ u ∈ Set.Ioo 0 s, 0 < g'' u + focusFreq tL ^ 2 * g u := fun u _ ↦ by
    have heq : g'' u + focusFreq tL ^ 2 * g u =
        ((-tL / 2) ^ 2 + focusFreq tL ^ 2) *
          Real.exp (-tL * u / 2) * Real.sin (focusFreq tL * s) := by
      simp only [g'', g]; ring
    rw [heq, hfreq_id, one_mul]
    exact mul_pos (Real.exp_pos _) hsin_s
  have hgt : g t < 0 := sturm_neg_of_lower_zero hξ hs.1 hθ_pi
    (by simp [g]) (by simp [g]) hd1 hd2 hsturm t ht
  have hx := planarFocusSol_one_hopfLikeLeftEntry_ofLp_zero_eq htL_abs hsin_s.ne' t
  have hgt_lhs : Real.exp (-tL * t / 2) * Real.sin (focusFreq tL * s) *
      (planarFocusSol tL 1 t (WithLp.toLp 2 ![0, hopfLikeLeftEntry tL s])).ofLp 0 < 0 := by
    rw [hx]; exact hgt
  have hfac : 0 < Real.exp (-tL * t / 2) * Real.sin (focusFreq tL * s) :=
    mul_pos (Real.exp_pos _) hsin_s
  nlinarith

/-- Left half-return map at `z₀ = 1` (`-2 < tL < 0 < tR < 2`, `s ∈ Ioo 0 (π / focusFreq tL)`):
`planarTwoZoneFlow tL tR 1` carries `(0, hopfLikeLeftEntry tL s)` to
`(0, -hopfLikeLeftExit tL s)` at time `s`. -/
theorem planarTwoZoneFlow_one_half_return_left {tL tR s : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (hs : s ∈ Set.Ioo 0 (Real.pi / focusFreq tL)) :
    planarTwoZoneFlow tL tR 1 s (WithLp.toLp 2 ![0, hopfLikeLeftEntry tL s]) =
      WithLp.toLp 2 ![0, -hopfLikeLeftExit tL s] := by
  have htL_abs : |tL| < 2 := abs_lt.2 ⟨htL₁, htL₂.trans (by norm_num)⟩
  obtain ⟨hθ_pos, hθ_pi⟩ := mul_focusFreq_pos_lt_pi htL_abs hs
  have hsin_s : Real.sin (focusFreq tL * s) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_pi).ne'
  have hmem : ∀ t ∈ Set.uIcc 0 s,
      (planarFocusSol tL 1 t (WithLp.toLp 2 ![0, hopfLikeLeftEntry tL s])).ofLp 0 ≤ 0 := by
    rw [uIcc_of_le hs.1.le]
    intro t ht
    rcases ht.1.eq_or_lt with rfl | hgt0
    · simp
    · rcases ht.2.eq_or_lt with rfl | hlts
      · rw [planarFocusSol_one_hopfLikeLeftEntry_apply_self htL_abs hsin_s]; simp
      · exact (planarFocusSol_one_hopfLikeLeftEntry_ofLp_zero_neg htL₁ htL₂ hs ⟨hgt0, hlts⟩).le
  rw [planarTwoZoneFlow_eq_planarFocusSol_left_of_sol_mem htL_abs hmem,
    planarFocusSol_one_hopfLikeLeftEntry_apply_self htL_abs hsin_s]

/-- Positivity of `Dynamics.hopfLikeRightExit tR τ` for `0 < tR < 2` and
`τ ∈ Ioo (π / focusFreq tR) (2 * π / focusFreq tR)`. -/
theorem hopfLikeRightExit_pos {tR τ : ℝ} (htR₁ : 0 < tR) (htR₂ : tR < 2)
    (hτ : τ ∈ Set.Ioo (Real.pi / focusFreq tR) (2 * Real.pi / focusFreq tR)) :
    0 < hopfLikeRightExit tR τ := by
  have htR_abs : |tR| < 2 := abs_lt.2 ⟨(by norm_num : (-2 : ℝ) < 0).trans htR₁, htR₂⟩
  have hξ := focusFreq_pos htR_abs
  obtain ⟨hθ_gt, hθ_lt⟩ := mul_focusFreq_pi_lt_two_pi htR_abs hτ
  have hsin_neg : Real.sin (focusFreq tR * τ) < 0 :=
    sin_neg_of_pi_lt_of_lt_two_pi hθ_gt hθ_lt
  have hτ_pos : 0 < τ := (div_pos Real.pi_pos hξ).trans hτ.1
  have hexp_gt : 1 < Real.exp (tR * τ / 2) := Real.one_lt_exp_iff.2 (by positivity)
  have hnum_neg : Real.cos (focusFreq tR * τ) - Real.exp (tR * τ / 2) < 0 := by
    linarith [Real.cos_le_one (focusFreq tR * τ)]
  have hdiv_pos : 0 <
      (Real.cos (focusFreq tR * τ) - Real.exp (tR * τ / 2)) / Real.sin (focusFreq tR * τ) :=
    div_pos_of_neg_of_neg hnum_neg hsin_neg
  rw [hopfLikeRightExit_def, mul_div_assoc]
  have hmul_pos : 0 < focusFreq tR *
      ((Real.cos (focusFreq tR * τ) - Real.exp (tR * τ / 2)) / Real.sin (focusFreq tR * τ)) :=
    mul_pos hξ hdiv_pos
  linarith

/-- Starting at `(0, -hopfLikeRightEntry tR τ)` at `z₀ = 1` (`0 < tR < 2`,
`τ ∈ Ioo (π / focusFreq tR) (2 * π / focusFreq tR)` with `0 < hopfLikeRightEntry tR τ`),
the right focus spiral stays strictly in `{x > 0}` on `(0, τ)`. -/
theorem planarFocusSol_one_hopfLikeRightEntry_ofLp_zero_pos {tR τ t : ℝ}
    (htR₁ : 0 < tR) (htR₂ : tR < 2)
    (hτ : τ ∈ Set.Ioo (Real.pi / focusFreq tR) (2 * Real.pi / focusFreq tR))
    (hentry : 0 < hopfLikeRightEntry tR τ) (ht : t ∈ Set.Ioo 0 τ) :
    0 < (planarFocusSol tR 1 t (WithLp.toLp 2 ![0, -hopfLikeRightEntry tR τ])).ofLp 0 := by
  have htR_abs : |tR| < 2 := abs_lt.2 ⟨(by norm_num : (-2 : ℝ) < 0).trans htR₁, htR₂⟩
  have hξ := focusFreq_pos htR_abs
  obtain ⟨hθ_gt, hθ_lt⟩ := mul_focusFreq_pi_lt_two_pi htR_abs hτ
  have hsin_τ : Real.sin (focusFreq tR * τ) < 0 :=
    sin_neg_of_pi_lt_of_lt_two_pi hθ_gt hθ_lt
  have hexit : 0 < hopfLikeRightExit tR τ := hopfLikeRightExit_pos htR₁ htR₂ hτ
  let g : ℝ → ℝ := fun u ↦
    Real.exp (-tR * u / 2) * Real.sin (focusFreq tR * τ) -
      Real.exp (-tR * τ / 2) * Real.sin (focusFreq tR * u) -
      Real.sin (focusFreq tR * (τ - u))
  let g' : ℝ → ℝ := fun u ↦
    (-tR / 2) * Real.exp (-tR * u / 2) * Real.sin (focusFreq tR * τ) -
      focusFreq tR * Real.exp (-tR * τ / 2) * Real.cos (focusFreq tR * u) +
      focusFreq tR * Real.cos (focusFreq tR * (τ - u))
  let g'' : ℝ → ℝ := fun u ↦
    (-tR / 2) ^ 2 * Real.exp (-tR * u / 2) * Real.sin (focusFreq tR * τ) +
      focusFreq tR ^ 2 * Real.exp (-tR * τ / 2) * Real.sin (focusFreq tR * u) +
      focusFreq tR ^ 2 * Real.sin (focusFreq tR * (τ - u))
  have hd1 : ∀ u, HasDerivAt g (g' u) u := fun u ↦ by
    have he : HasDerivAt (fun r ↦ Real.exp (-tR * r / 2))
        (Real.exp (-tR * u / 2) * (-tR / 2)) u := by
      have hl : HasDerivAt (fun r ↦ -tR * r / 2) (-tR / 2) u := by
        simpa [one_mul] using ((hasDerivAt_id u).const_mul (-tR)).div_const 2
      exact hl.exp
    have hl1 : HasDerivAt (fun r ↦ focusFreq tR * r) (focusFreq tR) u := by
      simpa using (hasDerivAt_id u).const_mul (focusFreq tR)
    have hl2 : HasDerivAt (fun r ↦ focusFreq tR * (τ - r)) (-focusFreq tR) u :=
      hasDerivAt_mul_const_sub
    refine (((he.mul_const (Real.sin (focusFreq tR * τ))).sub
      (hl1.sin.const_mul (Real.exp (-tR * τ / 2)))).sub hl2.sin).congr_deriv ?_
    dsimp only [g']; ring
  have hd2 : ∀ u, HasDerivAt g' (g'' u) u := fun u ↦ by
    have he : HasDerivAt (fun r ↦ Real.exp (-tR * r / 2))
        (Real.exp (-tR * u / 2) * (-tR / 2)) u := by
      have hl : HasDerivAt (fun r ↦ -tR * r / 2) (-tR / 2) u := by
        simpa [one_mul] using ((hasDerivAt_id u).const_mul (-tR)).div_const 2
      exact hl.exp
    have hl1 : HasDerivAt (fun r ↦ focusFreq tR * r) (focusFreq tR) u := by
      simpa using (hasDerivAt_id u).const_mul (focusFreq tR)
    have hl2 : HasDerivAt (fun r ↦ focusFreq tR * (τ - r)) (-focusFreq tR) u :=
      hasDerivAt_mul_const_sub
    refine ((((he.const_mul (-tR / 2)).mul_const (Real.sin (focusFreq tR * τ))).sub
      (hl1.cos.const_mul (focusFreq tR * Real.exp (-tR * τ / 2)))).add
      (hl2.cos.const_mul (focusFreq tR))).congr_deriv ?_
    dsimp only [g'']; ring
  have hfreq_id : (-tR / 2) ^ 2 + focusFreq tR ^ 2 = 1 := by
    rw [focusFreq_def]
    have hsq : Real.sqrt (4 - tR ^ 2) ^ 2 = 4 - tR ^ 2 := Real.sq_sqrt (four_sub_sq_pos htR_abs).le
    calc (-tR / 2) ^ 2 + (Real.sqrt (4 - tR ^ 2) / 2) ^ 2
        = (tR ^ 2 + Real.sqrt (4 - tR ^ 2) ^ 2) / 4 := by ring
      _ = 1 := by linarith
  have hsturm : ∀ u, g'' u + focusFreq tR ^ 2 * g u < 0 := fun u ↦ by
    have heq : g'' u + focusFreq tR ^ 2 * g u =
        ((-tR / 2) ^ 2 + focusFreq tR ^ 2) *
          Real.exp (-tR * u / 2) * Real.sin (focusFreq tR * τ) := by
      simp only [g'', g]; ring
    rw [heq, hfreq_id, one_mul]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) hsin_τ
  have hg'0 : g' 0 < 0 := by
    have heq : g' 0 = Real.sin (focusFreq tR * τ) * hopfLikeRightEntry tR τ := by
      dsimp only [g']
      rw [hopfLikeRightEntry_def]
      have hz0 : -tR * (0 : ℝ) / 2 = 0 := by ring
      have hz1 : focusFreq tR * (0 : ℝ) = 0 := by ring
      have hz2 : focusFreq tR * (τ - 0) = focusFreq tR * τ := by ring
      rw [hz0, Real.exp_zero, hz1, Real.cos_zero, hz2]
      field_simp [hsin_τ.ne]
      ring
    rw [heq]
    exact mul_neg_of_neg_of_pos hsin_τ hentry
  have hg'τ : 0 < g' τ := by
    have hexp_id : Real.exp (-tR * τ / 2) * Real.exp (tR * τ / 2) = 1 := by
      rw [← Real.exp_add, show -tR * τ / 2 + tR * τ / 2 = 0 by ring, Real.exp_zero]
    have heq : g' τ = -Real.sin (focusFreq tR * τ) * Real.exp (-tR * τ / 2) *
        hopfLikeRightExit tR τ := by
      have harg2 : focusFreq tR * (τ - τ) = 0 := by ring
      calc g' τ
          = (-tR / 2) * Real.exp (-tR * τ / 2) * Real.sin (focusFreq tR * τ) -
              focusFreq tR * Real.exp (-tR * τ / 2) * Real.cos (focusFreq tR * τ) +
              focusFreq tR := by
            dsimp only [g']; rw [harg2, Real.cos_zero]; ring
        _ = (-tR / 2) * Real.exp (-tR * τ / 2) * Real.sin (focusFreq tR * τ) -
              focusFreq tR * Real.exp (-tR * τ / 2) * Real.cos (focusFreq tR * τ) +
              focusFreq tR * (Real.exp (-tR * τ / 2) * Real.exp (tR * τ / 2)) := by
            rw [hexp_id, mul_one]
        _ = -Real.sin (focusFreq tR * τ) * Real.exp (-tR * τ / 2) * hopfLikeRightExit tR τ := by
            have hdiv : Real.sin (focusFreq tR * τ) *
                (Real.cos (focusFreq tR * τ) - Real.exp (tR * τ / 2)) /
                  Real.sin (focusFreq tR * τ) =
                Real.cos (focusFreq tR * τ) - Real.exp (tR * τ / 2) :=
              mul_div_cancel_left₀ _ hsin_τ.ne
            rw [hopfLikeRightExit_def]
            calc -tR / 2 * Real.exp (-tR * τ / 2) * Real.sin (focusFreq tR * τ) -
                    focusFreq tR * Real.exp (-tR * τ / 2) * Real.cos (focusFreq tR * τ) +
                  focusFreq tR * (Real.exp (-tR * τ / 2) * Real.exp (tR * τ / 2))
                = -Real.sin (focusFreq tR * τ) * Real.exp (-tR * τ / 2) * (tR / 2) -
                    focusFreq tR * Real.exp (-tR * τ / 2) *
                      (Real.sin (focusFreq tR * τ) *
                        (Real.cos (focusFreq tR * τ) - Real.exp (tR * τ / 2)) /
                          Real.sin (focusFreq tR * τ)) := by rw [hdiv]; ring
              _ = -Real.sin (focusFreq tR * τ) * Real.exp (-tR * τ / 2) *
                    (tR / 2 + focusFreq tR *
                      (Real.cos (focusFreq tR * τ) - Real.exp (tR * τ / 2)) /
                        Real.sin (focusFreq tR * τ)) := by ring
    rw [heq]
    exact mul_pos (mul_pos (neg_pos.2 hsin_τ) (Real.exp_pos _)) hexit
  set t₁ := Real.pi / focusFreq tR
  have ht₁_pos : 0 < t₁ := div_pos Real.pi_pos hξ
  have hξt₁ : focusFreq tR * t₁ = Real.pi := mul_div_cancel₀ Real.pi hξ.ne'
  have hξ_span : focusFreq tR * (τ - t₁) < Real.pi := by rw [mul_sub, hξt₁]; linarith
  have hgt : g t < 0 := by
    rcases le_or_gt t t₁ with hle | hgt_t₁
    · exact sturm_neg_on_first_half_of_neg_at_zero hξ ht₁_pos hξt₁
        (by simp [g]) hg'0 hd1 hd2 (fun u _ ↦ hsturm u) t ⟨ht.1, hle⟩
    · exact sturm_neg_on_second_half_of_pos_at_end hξ hτ.1 hξ_span
        (by simp [g]) hg'τ hd1 hd2 (fun u _ ↦ hsturm u) t ⟨hgt_t₁.le, ht.2⟩
  have hneg_eq : WithLp.toLp 2 ![0, -hopfLikeRightEntry tR τ] =
      WithLp.toLp 2 ![0, hopfLikeLeftEntry tR τ] :=
    euclideanTwo_ext rfl (by simp [hopfLikeRightEntry_eq_neg_hopfLikeLeftEntry])
  rw [hneg_eq]
  have hx := planarFocusSol_one_hopfLikeLeftEntry_ofLp_zero_eq htR_abs hsin_τ.ne t
  have hgt_lhs : Real.exp (-tR * t / 2) * Real.sin (focusFreq tR * τ) *
      (planarFocusSol tR 1 t (WithLp.toLp 2 ![0, hopfLikeLeftEntry tR τ])).ofLp 0 < 0 := by
    rw [hx]; exact hgt
  have hfac : Real.exp (-tR * t / 2) * Real.sin (focusFreq tR * τ) < 0 :=
    mul_neg_of_pos_of_neg (Real.exp_pos _) hsin_τ
  nlinarith

/-- Right half-return map at `z₀ = 1` (`0 < tR < 2`,
`τ ∈ Ioo (π / focusFreq tR) (2 * π / focusFreq tR)` with `0 < hopfLikeRightEntry tR τ`):
`planarTwoZoneFlow tL tR 1` carries `(0, -hopfLikeRightEntry tR τ)` to
`(0, hopfLikeRightExit tR τ)` at time `τ`. -/
theorem planarTwoZoneFlow_one_half_return_right {tL tR τ : ℝ}
    (htR₁ : 0 < tR) (htR₂ : tR < 2)
    (hτ : τ ∈ Set.Ioo (Real.pi / focusFreq tR) (2 * Real.pi / focusFreq tR))
    (hentry : 0 < hopfLikeRightEntry tR τ) :
    planarTwoZoneFlow tL tR 1 τ (WithLp.toLp 2 ![0, -hopfLikeRightEntry tR τ]) =
      WithLp.toLp 2 ![0, hopfLikeRightExit tR τ] := by
  have htR_abs : |tR| < 2 := abs_lt.2 ⟨(by norm_num : (-2 : ℝ) < 0).trans htR₁, htR₂⟩
  obtain ⟨hθ_gt, hθ_lt⟩ := mul_focusFreq_pi_lt_two_pi htR_abs hτ
  have hsin_τ : Real.sin (focusFreq tR * τ) ≠ 0 :=
    (sin_neg_of_pi_lt_of_lt_two_pi hθ_gt hθ_lt).ne
  have hneg_eq : WithLp.toLp 2 ![0, -hopfLikeRightEntry tR τ] =
      WithLp.toLp 2 ![0, hopfLikeLeftEntry tR τ] :=
    euclideanTwo_ext rfl (by simp [hopfLikeRightEntry_eq_neg_hopfLikeLeftEntry])
  have hself : planarFocusSol tR 1 τ (WithLp.toLp 2 ![0, -hopfLikeRightEntry tR τ]) =
      WithLp.toLp 2 ![0, hopfLikeRightExit tR τ] := by
    rw [hneg_eq, planarFocusSol_one_hopfLikeLeftEntry_apply_self htR_abs hsin_τ]
    exact euclideanTwo_ext rfl (by simp [hopfLikeRightExit_eq_neg_hopfLikeLeftExit])
  have hmem : ∀ t ∈ Set.uIcc 0 τ,
      0 ≤ (planarFocusSol tR 1 t (WithLp.toLp 2 ![0, -hopfLikeRightEntry tR τ])).ofLp 0 := by
    have hτ_pos : 0 < τ := (div_pos Real.pi_pos (focusFreq_pos htR_abs)).trans hτ.1
    rw [uIcc_of_le hτ_pos.le]
    intro t ht
    rcases ht.1.eq_or_lt with rfl | hgt0
    · simp
    · rcases ht.2.eq_or_lt with rfl | hltτ
      · rw [hself]; simp
      · exact (planarFocusSol_one_hopfLikeRightEntry_ofLp_zero_pos htR₁ htR₂ hτ hentry
          ⟨hgt0, hltτ⟩).le
  rw [planarTwoZoneFlow_eq_planarFocusSol_right_of_sol_mem htR_abs hmem, hself]

/-! ### 2. Continuity, boundary limits, monotonicity, and surjectivity -/

/-- Continuity of `Dynamics.hopfLikeLeftEntry tL` on `(0, π / focusFreq tL)` for `|tL| < 2`. -/
theorem continuousOn_hopfLikeLeftEntry {tL : ℝ} (htL : |tL| < 2) :
    ContinuousOn (hopfLikeLeftEntry tL) (Set.Ioo 0 (Real.pi / focusFreq tL)) := by
  refine continuousOn_const.add
    (((continuousOn_const.mul ((Real.continuous_exp.comp (by fun_prop)).sub
      (Real.continuous_cos.comp (by fun_prop))).continuousOn)).div
      (Real.continuous_sin.comp (by fun_prop)).continuousOn fun s hs ↦ ?_)
  obtain ⟨h0, hpi⟩ := mul_focusFreq_pos_lt_pi htL hs
  exact (Real.sin_pos_of_pos_of_lt_pi h0 hpi).ne'

/-- Continuity of `Dynamics.hopfLikeLeftExit tL` on `(0, π / focusFreq tL)` for `|tL| < 2`. -/
theorem continuousOn_hopfLikeLeftExit {tL : ℝ} (htL : |tL| < 2) :
    ContinuousOn (hopfLikeLeftExit tL) (Set.Ioo 0 (Real.pi / focusFreq tL)) := by
  refine continuousOn_const.add
    (((continuousOn_const.mul ((Real.continuous_exp.comp (by fun_prop)).sub
      (Real.continuous_cos.comp (by fun_prop))).continuousOn)).div
      (Real.continuous_sin.comp (by fun_prop)).continuousOn fun s hs ↦ ?_)
  obtain ⟨h0, hpi⟩ := mul_focusFreq_pos_lt_pi htL hs
  exact (Real.sin_pos_of_pos_of_lt_pi h0 hpi).ne'

/-- Continuity of `Dynamics.hopfLikeRightEntry tR` on `(π / focusFreq tR, 2π / focusFreq tR)`
for `|tR| < 2`. -/
theorem continuousOn_hopfLikeRightEntry {tR : ℝ} (htR : |tR| < 2) :
    ContinuousOn (hopfLikeRightEntry tR)
      (Set.Ioo (Real.pi / focusFreq tR) (2 * Real.pi / focusFreq tR)) := by
  refine continuousOn_const.add
    (((continuousOn_const.mul ((Real.continuous_cos.comp (by fun_prop)).sub
      (Real.continuous_exp.comp (by fun_prop))).continuousOn)).div
      (Real.continuous_sin.comp (by fun_prop)).continuousOn fun τ hτ ↦ ?_)
  obtain ⟨hpi, h2pi⟩ := mul_focusFreq_pi_lt_two_pi htR hτ
  exact (sin_neg_of_pi_lt_of_lt_two_pi hpi h2pi).ne

/-- Continuity of `Dynamics.hopfLikeRightExit tR` on `(π / focusFreq tR, 2π / focusFreq tR)`
for `|tR| < 2`. -/
theorem continuousOn_hopfLikeRightExit {tR : ℝ} (htR : |tR| < 2) :
    ContinuousOn (hopfLikeRightExit tR)
      (Set.Ioo (Real.pi / focusFreq tR) (2 * Real.pi / focusFreq tR)) := by
  refine continuousOn_const.add
    (((continuousOn_const.mul ((Real.continuous_cos.comp (by fun_prop)).sub
      (Real.continuous_exp.comp (by fun_prop))).continuousOn)).div
      (Real.continuous_sin.comp (by fun_prop)).continuousOn fun τ hτ ↦ ?_)
  obtain ⟨hpi, h2pi⟩ := mul_focusFreq_pi_lt_two_pi htR hτ
  exact (sin_neg_of_pi_lt_of_lt_two_pi hpi h2pi).ne

/-- Boundary limit `hopfLikeLeftEntry tL s → 0` as `s → 0⁺` for `-2 < tL < 0`. -/
theorem tendsto_hopfLikeLeftEntry_nhdsGT_zero {tL : ℝ} (htL₁ : -2 < tL) (htL₂ : tL < 0) :
    Tendsto (hopfLikeLeftEntry tL) (𝓝[>] 0) (𝓝 0) := by
  have htL_abs : |tL| < 2 := abs_lt.2 ⟨htL₁, htL₂.trans (by norm_num)⟩
  have hξ := focusFreq_pos htL_abs
  let U : ℝ → ℝ := fun s ↦
    tL / 2 + ((-tL / 2) / (1 - (-tL * s / 2)) + focusFreq tL * (focusFreq tL * s) / 2) /
      (1 - focusFreq tL * s / 2)
  have hU_cont : ContinuousAt U 0 := by
    unfold U
    refine continuousAt_const.add (ContinuousAt.div ?_ ?_ (by norm_num))
    · refine (ContinuousAt.div continuousAt_const (by fun_prop) (by norm_num)).add (by fun_prop)
    · fun_prop
  have hU0 : U 0 = 0 := by dsimp [U]; ring
  have hU_lim : Tendsto U (𝓝[>] 0) (𝓝 0) := (hU0 ▸ hU_cont.tendsto).mono_left nhdsWithin_le_nhds
  have hs_small : ∃ δ > 0, ∀ s ∈ Set.Ioo 0 δ,
      s < Real.pi / focusFreq tL ∧ -tL * s / 2 ≤ 1 / 2 ∧ focusFreq tL * s ≤ 1 := by
    refine ⟨min (Real.pi / focusFreq tL) (min (1 / (-tL)) (1 / focusFreq tL)),
      lt_min (div_pos Real.pi_pos hξ) (lt_min (div_pos one_pos (neg_pos.2 htL₂))
        (div_pos one_pos hξ)), fun s hs ↦ ?_⟩
    have h1 := lt_of_lt_of_le hs.2 (min_le_left _ _)
    have h2 := lt_of_lt_of_le hs.2 ((min_le_right _ _).trans (min_le_left _ _))
    have h3 := lt_of_lt_of_le hs.2 ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨h1, ?_, ?_⟩
    · rw [lt_div_iff₀ (neg_pos.2 htL₂)] at h2; linarith
    · rw [lt_div_iff₀ hξ] at h3; linarith
  obtain ⟨δ, hδ, hbounds⟩ := hs_small
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU_lim ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
    exact (hopfLikeLeftEntry_pos htL₁ htL₂ ⟨hs.1, (hbounds s hs).1⟩).le
  · filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
    obtain ⟨hpi_s, hu_half, hθ_one⟩ := hbounds s hs
    set u := -tL * s / 2
    set θ := focusFreq tL * s
    have hu_nn : 0 ≤ u := by dsimp [u]; nlinarith [hs.1]
    have hθ_pos : 0 < θ := mul_pos hξ hs.1
    have h1u : 0 < 1 - u := by linarith
    have hexp : Real.exp u ≤ 1 + u / (1 - u) := by
      have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
      have h2 : Real.exp u ≤ (1 - u)⁻¹ := by
        rw [show Real.exp u = (Real.exp (-u))⁻¹ by rw [Real.exp_neg, inv_inv]]
        exact inv_anti₀ h1u h1
      have h3 : (1 - u)⁻¹ = 1 + u / (1 - u) := by field_simp [h1u.ne']; ring
      linarith
    have hcos : 1 - θ ^ 2 / 2 ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
    have hsin : θ * (1 - θ / 2) ≤ Real.sin θ := mul_one_sub_half_le_sin hθ_pos.le
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos
      ((mul_lt_mul_of_pos_left hpi_s hξ).trans_eq (mul_div_cancel₀ Real.pi hξ.ne'))
    have hden_pos : 0 < θ * (1 - θ / 2) := mul_pos hθ_pos (by linarith)
    have hnum_le : Real.exp u - Real.cos θ ≤ u / (1 - u) + θ ^ 2 / 2 := by linarith
    have hdiv_le : (Real.exp u - Real.cos θ) / Real.sin θ ≤
        (u / (1 - u) + θ ^ 2 / 2) / (θ * (1 - θ / 2)) :=
      div_le_div₀ (by positivity) hnum_le hden_pos hsin
    have hfrac : focusFreq tL * ((u / (1 - u) + θ ^ 2 / 2) / (θ * (1 - θ / 2))) =
        ((-tL / 2) / (1 - u) + focusFreq tL * θ / 2) / (1 - θ / 2) := by
      dsimp [u, θ]
      have h1θ : 0 < 1 - focusFreq tL * s / 2 := by linarith [show θ = focusFreq tL * s from rfl]
      field_simp [hξ.ne', hs.1.ne', h1u.ne', h1θ.ne']
    rw [hopfLikeLeftEntry_def, mul_div_assoc]
    dsimp [U]
    have hmul := mul_le_mul_of_nonneg_left hdiv_le hξ.le
    rw [hfrac] at hmul
    linarith

/-- Boundary blow-up `hopfLikeLeftEntry tL s → +∞` as `s → (π / focusFreq tL)⁻`
for `-2 < tL < 0`. -/
theorem tendsto_hopfLikeLeftEntry_nhdsLT_pi {tL : ℝ} (htL₁ : -2 < tL) (htL₂ : tL < 0) :
    Tendsto (hopfLikeLeftEntry tL) (𝓝[<] (Real.pi / focusFreq tL)) atTop := by
  have htL_abs : |tL| < 2 := abs_lt.2 ⟨htL₁, htL₂.trans (by norm_num)⟩
  have hξ := focusFreq_pos htL_abs
  set TL := Real.pi / focusFreq tL
  let L : ℝ → ℝ := fun s ↦ tL / 2 + focusFreq tL / (Real.pi - focusFreq tL * s)
  have hL_lim : Tendsto L (𝓝[<] TL) atTop := by
    have hsub : Tendsto (fun s ↦ Real.pi - focusFreq tL * s) (𝓝[<] TL) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h0 : Real.pi - focusFreq tL * TL = 0 := by simp [TL, mul_div_cancel₀ Real.pi hξ.ne']
        rw [← h0]; exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt
          |>.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        have hlt := mul_lt_mul_of_pos_left hs hξ
        rw [mul_div_cancel₀ Real.pi hξ.ne'] at hlt
        exact sub_pos.2 hlt
    exact ((tendsto_const_nhds (x := tL / 2)).add_atTop
      ((tendsto_inv_nhdsGT_zero.const_mul_atTop hξ).comp hsub)).congr
      fun s ↦ by dsimp [L]; ring
  refine tendsto_atTop_mono' _ ?_ hL_lim
  filter_upwards [Ioo_mem_nhdsLT (half_lt_self (div_pos Real.pi_pos hξ))] with s hs
  have hpi_s : focusFreq tL * s < Real.pi :=
    (mul_lt_mul_of_pos_left hs.2 hξ).trans_eq (mul_div_cancel₀ Real.pi hξ.ne')
  have hpi2_s : Real.pi / 2 < focusFreq tL * s := by
    have h1 := mul_lt_mul_of_pos_left hs.1 hξ
    have heq : focusFreq tL * (TL / 2) = Real.pi / 2 := by dsimp [TL]; field_simp [hξ.ne']
    linarith
  have hsin_pos : 0 < Real.sin (focusFreq tL * s) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hpi_s
  have hsin_le : Real.sin (focusFreq tL * s) ≤ Real.pi - focusFreq tL * s := by
    rw [← Real.sin_pi_sub]; exact Real.sin_le (by linarith)
  have hcos_neg : Real.cos (focusFreq tL * s) < 0 :=
    cos_neg_of_pi_div_two_lt_of_lt_pi hpi2_s hpi_s
  have hexp_gt : 1 < Real.exp (-tL * s / 2) := by
    refine Real.one_lt_exp_iff.2 ?_
    have hs_pos : 0 < s := (half_pos (div_pos Real.pi_pos hξ)).trans hs.1
    nlinarith
  rw [hopfLikeLeftEntry_def, mul_div_assoc]
  dsimp [L]
  have hdiv : 1 / (Real.pi - focusFreq tL * s) ≤
      (Real.exp (-tL * s / 2) - Real.cos (focusFreq tL * s)) / Real.sin (focusFreq tL * s) := by
    calc 1 / (Real.pi - focusFreq tL * s)
        ≤ 1 / Real.sin (focusFreq tL * s) :=
          div_le_div_of_nonneg_left zero_le_one hsin_pos hsin_le
      _ ≤ (Real.exp (-tL * s / 2) - Real.cos (focusFreq tL * s)) / Real.sin (focusFreq tL * s) :=
          div_le_div_of_nonneg_right (by linarith) hsin_pos.le
  have hmul := mul_le_mul_of_nonneg_left hdiv hξ.le
  rw [mul_one_div] at hmul
  linarith

/-- Boundary blow-up `hopfLikeLeftExit tL s → +∞` as `s → (π / focusFreq tL)⁻`
for `-2 < tL < 0`. -/
theorem tendsto_hopfLikeLeftExit_nhdsLT_pi {tL : ℝ} (htL₁ : -2 < tL) (htL₂ : tL < 0) :
    Tendsto (hopfLikeLeftExit tL) (𝓝[<] (Real.pi / focusFreq tL)) atTop := by
  have htL_abs : |tL| < 2 := abs_lt.2 ⟨htL₁, htL₂.trans (by norm_num)⟩
  have hξ := focusFreq_pos htL_abs
  set TL := Real.pi / focusFreq tL
  let L : ℝ → ℝ := fun s ↦ -tL / 2 + (focusFreq tL / 2) / (Real.pi - focusFreq tL * s)
  have hL_lim : Tendsto L (𝓝[<] TL) atTop := by
    have hsub : Tendsto (fun s ↦ Real.pi - focusFreq tL * s) (𝓝[<] TL) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h0 : Real.pi - focusFreq tL * TL = 0 := by simp [TL, mul_div_cancel₀ Real.pi hξ.ne']
        rw [← h0]; exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt
          |>.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        have hlt := mul_lt_mul_of_pos_left hs hξ
        rw [mul_div_cancel₀ Real.pi hξ.ne'] at hlt
        exact sub_pos.2 hlt
    exact ((tendsto_const_nhds (x := -tL / 2)).add_atTop
      ((tendsto_inv_nhdsGT_zero.const_mul_atTop (half_pos hξ)).comp hsub)).congr
      fun s ↦ by dsimp [L]; ring
  refine tendsto_atTop_mono' _ ?_ hL_lim
  filter_upwards [Ioo_mem_nhdsLT (show 3 * TL / 4 < TL by linarith [div_pos Real.pi_pos hξ])]
    with s hs
  have hpi_s : focusFreq tL * s < Real.pi :=
    (mul_lt_mul_of_pos_left hs.2 hξ).trans_eq (mul_div_cancel₀ Real.pi hξ.ne')
  have h3pi4_s : 3 * Real.pi / 4 < focusFreq tL * s := by
    have h1 := mul_lt_mul_of_pos_left hs.1 hξ
    have heq : focusFreq tL * (3 * TL / 4) = 3 * Real.pi / 4 := by dsimp [TL]; field_simp [hξ.ne']
    linarith
  have hsin_pos : 0 < Real.sin (focusFreq tL * s) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hpi_s
  have hsin_le : Real.sin (focusFreq tL * s) ≤ Real.pi - focusFreq tL * s := by
    rw [← Real.sin_pi_sub]; exact Real.sin_le (by linarith)
  have hcos_le : Real.cos (focusFreq tL * s) ≤ -1 / 2 := by
    have hδ : Real.pi - focusFreq tL * s ≤ Real.pi / 4 := by linarith
    have hcos_δ : 1 - (Real.pi / 4) ^ 2 / 2 ≤ Real.cos (Real.pi - focusFreq tL * s) :=
      (Real.one_sub_sq_div_two_le_cos).trans' (by nlinarith [Real.pi_pos])
    rw [Real.cos_pi_sub] at hcos_δ
    have hpi_ub : Real.pi ≤ 4 := Real.pi_le_four
    nlinarith
  rw [hopfLikeLeftExit_def]
  dsimp [L]
  have hdiv : (1 / 2) / (Real.pi - focusFreq tL * s) ≤
      (Real.exp (tL * s / 2) - Real.cos (focusFreq tL * s)) / Real.sin (focusFreq tL * s) := by
    calc (1 / 2) / (Real.pi - focusFreq tL * s)
        ≤ (1 / 2) / Real.sin (focusFreq tL * s) :=
          div_le_div_of_nonneg_left (by norm_num) hsin_pos hsin_le
      _ ≤ (Real.exp (tL * s / 2) - Real.cos (focusFreq tL * s)) / Real.sin (focusFreq tL * s) :=
          div_le_div_of_nonneg_right (by linarith [Real.exp_pos (tL * s / 2)]) hsin_pos.le
  have hmul := mul_le_mul_of_nonneg_left hdiv hξ.le
  have hmul' : (focusFreq tL / 2) / (Real.pi - focusFreq tL * s) ≤
      focusFreq tL * (Real.exp (tL * s / 2) - Real.cos (focusFreq tL * s)) /
        Real.sin (focusFreq tL * s) := by
    convert hmul using 1 <;> ring
  linarith

/-- Boundary blow-up `hopfLikeRightEntry tR τ → +∞` as `τ → (π / focusFreq tR)⁺`
for `0 < tR < 2`. -/
theorem tendsto_hopfLikeRightEntry_nhdsGT_pi {tR : ℝ} (htR₁ : 0 < tR) (htR₂ : tR < 2) :
    Tendsto (hopfLikeRightEntry tR) (𝓝[>] (Real.pi / focusFreq tR)) atTop := by
  have htR_abs : |tR| < 2 := abs_lt.2 ⟨(by norm_num : (-2 : ℝ) < 0).trans htR₁, htR₂⟩
  have hξ := focusFreq_pos htR_abs
  set TR := Real.pi / focusFreq tR
  set c₀ := Real.exp (-tR * (3 * TR / 2) / 2)
  let L : ℝ → ℝ := fun τ ↦ -tR / 2 + (focusFreq tR * c₀) / (focusFreq tR * τ - Real.pi)
  have hL_lim : Tendsto L (𝓝[>] TR) atTop := by
    have hsub : Tendsto (fun τ ↦ focusFreq tR * τ - Real.pi) (𝓝[>] TR) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h0 : focusFreq tR * TR - Real.pi = 0 := by simp [TR, mul_div_cancel₀ Real.pi hξ.ne']
        rw [← h0]; exact ((continuous_const.mul continuous_id).sub continuous_const).continuousAt
          |>.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with τ hτ
        have hgt := mul_lt_mul_of_pos_left hτ hξ
        rw [mul_div_cancel₀ Real.pi hξ.ne'] at hgt
        exact sub_pos.2 hgt
    exact ((tendsto_const_nhds (x := -tR / 2)).add_atTop
      ((tendsto_inv_nhdsGT_zero.const_mul_atTop (mul_pos hξ (Real.exp_pos _))).comp hsub)).congr
      fun τ ↦ by dsimp [L, c₀]; ring
  refine tendsto_atTop_mono' _ ?_ hL_lim
  filter_upwards [Ioo_mem_nhdsGT (show TR < 3 * TR / 2 by linarith [div_pos Real.pi_pos hξ])]
    with τ hτ
  have hpi_τ : Real.pi < focusFreq tR * τ :=
    (mul_div_cancel₀ Real.pi hξ.ne').symm.trans_lt (mul_lt_mul_of_pos_left hτ.1 hξ)
  have h3pi2_τ : focusFreq tR * τ < 3 * Real.pi / 2 := by
    have h1 := mul_lt_mul_of_pos_left hτ.2 hξ
    have heq : focusFreq tR * (3 * TR / 2) = 3 * Real.pi / 2 := by dsimp [TR]; field_simp [hξ.ne']
    linarith
  have hsin_neg : Real.sin (focusFreq tR * τ) < 0 :=
    sin_neg_of_pi_lt_of_lt_two_pi hpi_τ (by linarith [Real.pi_pos])
  have hsin_ge : -(focusFreq tR * τ - Real.pi) ≤ Real.sin (focusFreq tR * τ) := by
    have hle := Real.sin_le (show 0 ≤ focusFreq tR * τ - Real.pi by linarith)
    rw [Real.sin_sub_pi] at hle
    linarith
  have hcos_neg : Real.cos (focusFreq tR * τ) < 0 :=
    cos_neg_of_pi_lt_of_lt_three_pi_div_two hpi_τ h3pi2_τ
  have hexp_ge : c₀ ≤ Real.exp (-tR * τ / 2) := Real.exp_le_exp.2 (by nlinarith [hτ.2])
  rw [hopfLikeRightEntry_def]
  dsimp [L]
  have hdiv : c₀ / (focusFreq tR * τ - Real.pi) ≤
      (Real.cos (focusFreq tR * τ) - Real.exp (-tR * τ / 2)) / Real.sin (focusFreq tR * τ) := by
    calc c₀ / (focusFreq tR * τ - Real.pi)
        ≤ c₀ / (-Real.sin (focusFreq tR * τ)) := by
          rw [div_le_div_iff₀ (sub_pos.2 hpi_τ) (neg_pos.2 hsin_neg)]
          nlinarith [Real.exp_pos (-tR * (3 * TR / 2) / 2)]
      _ ≤ (Real.exp (-tR * τ / 2) - Real.cos (focusFreq tR * τ)) /
            (-Real.sin (focusFreq tR * τ)) := by
          rw [div_le_div_iff₀ (neg_pos.2 hsin_neg) (neg_pos.2 hsin_neg)]
          nlinarith
      _ = (Real.cos (focusFreq tR * τ) - Real.exp (-tR * τ / 2)) / Real.sin (focusFreq tR * τ) := by
          ring
  have hmul := mul_le_mul_of_nonneg_left hdiv hξ.le
  have hmul' : focusFreq tR * c₀ / (focusFreq tR * τ - Real.pi) ≤
      focusFreq tR * (Real.cos (focusFreq tR * τ) - Real.exp (-tR * τ / 2)) /
        Real.sin (focusFreq tR * τ) := by
    convert hmul using 1 <;> ring
  linarith

/-- Boundary limit `hopfLikeRightEntry tR τ → -∞` as `τ → (2π / focusFreq tR)⁻`
for `0 < tR < 2`. -/
theorem tendsto_hopfLikeRightEntry_nhdsLT_two_pi {tR : ℝ} (htR₁ : 0 < tR) (htR₂ : tR < 2) :
    Tendsto (hopfLikeRightEntry tR) (𝓝[<] (2 * Real.pi / focusFreq tR)) atBot := by
  have htR_abs : |tR| < 2 := abs_lt.2 ⟨(by norm_num : (-2 : ℝ) < 0).trans htR₁, htR₂⟩
  have hξ := focusFreq_pos htR_abs
  set T2 := 2 * Real.pi / focusFreq tR
  have hT2_pos : 0 < T2 := div_pos (by positivity) hξ
  set e₀ := Real.exp (-tR * (7 * T2 / 8) / 2)
  have he₀_lt : e₀ < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  set c₁ := (1 - e₀) / 2
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; linarith
  let U : ℝ → ℝ := fun τ ↦ -tR / 2 - (focusFreq tR * c₁) / (2 * Real.pi - focusFreq tR * τ)
  have hU_lim : Tendsto U (𝓝[<] T2) atBot := by
    have hsub : Tendsto (fun τ ↦ 2 * Real.pi - focusFreq tR * τ) (𝓝[<] T2) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h0 : 2 * Real.pi - focusFreq tR * T2 = 0 := by
          simp [T2, mul_div_cancel₀ (2 * Real.pi) hξ.ne']
        rw [← h0]; exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt
          |>.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with τ hτ
        have hlt := mul_lt_mul_of_pos_left hτ hξ
        rw [mul_div_cancel₀ (2 * Real.pi) hξ.ne'] at hlt
        exact sub_pos.2 hlt
    have hneg_lim : Tendsto (fun τ ↦ -(focusFreq tR * c₁) * (2 * Real.pi - focusFreq tR * τ)⁻¹)
        (𝓝[<] T2) atBot :=
      (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (by nlinarith)).comp hsub
    exact ((tendsto_const_nhds (x := -tR / 2)).add_atBot hneg_lim).congr
      fun τ ↦ by dsimp [U]; ring
  refine tendsto_atBot_mono' _ ?_ hU_lim
  set δ₀ := min (Real.pi / 4) c₁
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) hc₁_pos
  have hlo_lt : max (7 * T2 / 8) (T2 - δ₀ / focusFreq tR) < T2 :=
    max_lt (by linarith) (sub_lt_self T2 (div_pos hδ₀_pos hξ))
  filter_upwards [Ioo_mem_nhdsLT hlo_lt] with τ hτ
  have h7T2 : 7 * T2 / 8 < τ := (le_max_left _ _).trans_lt hτ.1
  have hδ_T2 : T2 - δ₀ / focusFreq tR < τ := (le_max_right _ _).trans_lt hτ.1
  have h2pi_τ : focusFreq tR * τ < 2 * Real.pi :=
    (mul_lt_mul_of_pos_left hτ.2 hξ).trans_eq (mul_div_cancel₀ (2 * Real.pi) hξ.ne')
  have hδ_le_δ₀ : 2 * Real.pi - focusFreq tR * τ ≤ δ₀ := by
    have hmul_lt := mul_lt_mul_of_pos_left hδ_T2 hξ
    have heq : focusFreq tR * (T2 - δ₀ / focusFreq tR) = 2 * Real.pi - δ₀ := by
      dsimp [T2]; field_simp [hξ.ne']
    linarith
  have hsin_neg : Real.sin (focusFreq tR * τ) < 0 :=
    sin_neg_of_pi_lt_of_lt_two_pi (by linarith [min_le_left (Real.pi / 4) c₁, Real.pi_pos]) h2pi_τ
  have hsin_ge : -(2 * Real.pi - focusFreq tR * τ) ≤ Real.sin (focusFreq tR * τ) := by
    have hle := Real.sin_le (show 0 ≤ 2 * Real.pi - focusFreq tR * τ by linarith)
    rw [Real.sin_two_pi_sub] at hle
    linarith
  have hcos_ge : 1 - c₁ ≤ Real.cos (focusFreq tR * τ) := by
    have hδ_le_c₁ : 2 * Real.pi - focusFreq tR * τ ≤ c₁ :=
      hδ_le_δ₀.trans (min_le_right _ _)
    have hcos_δ : 1 - c₁ ^ 2 / 2 ≤ Real.cos (2 * Real.pi - focusFreq tR * τ) :=
      (Real.one_sub_sq_div_two_le_cos).trans' (by nlinarith)
    rw [Real.cos_two_pi_sub] at hcos_δ
    have hc₁_lt : c₁ < 1 := by
      have : 0 < e₀ := Real.exp_pos _
      dsimp [c₁]; linarith
    nlinarith
  have hexp_le : Real.exp (-tR * τ / 2) ≤ e₀ := Real.exp_le_exp.2 (by nlinarith)
  rw [hopfLikeRightEntry_def]
  dsimp [U]
  have hdiv : (Real.cos (focusFreq tR * τ) - Real.exp (-tR * τ / 2)) / Real.sin (focusFreq tR * τ) ≤
      -c₁ / (2 * Real.pi - focusFreq tR * τ) := by
    calc (Real.cos (focusFreq tR * τ) - Real.exp (-tR * τ / 2)) / Real.sin (focusFreq tR * τ)
        = (Real.exp (-tR * τ / 2) - Real.cos (focusFreq tR * τ)) /
            (-Real.sin (focusFreq tR * τ)) := by ring
      _ ≤ (-c₁) / (-Real.sin (focusFreq tR * τ)) := by
          rw [div_le_div_iff₀ (neg_pos.2 hsin_neg) (neg_pos.2 hsin_neg)]
          dsimp [c₁] at hcos_ge ⊢
          nlinarith
      _ ≤ (-c₁) / (2 * Real.pi - focusFreq tR * τ) := by
          rw [div_le_div_iff₀ (neg_pos.2 hsin_neg) (sub_pos.2 h2pi_τ)]
          nlinarith
      _ = -c₁ / (2 * Real.pi - focusFreq tR * τ) := by ring
  have hmul := mul_le_mul_of_nonneg_left hdiv hξ.le
  have hmul' : focusFreq tR * (Real.cos (focusFreq tR * τ) - Real.exp (-tR * τ / 2)) /
      Real.sin (focusFreq tR * τ) ≤ -(focusFreq tR * c₁ / (2 * Real.pi - focusFreq tR * τ)) := by
    convert hmul using 1 <;> ring
  linarith

/-- Derivative of `Dynamics.hopfLikeRightEntry tR` at any `τ` where
`sin (focusFreq tR * τ) ≠ 0`. -/
theorem hasDerivAt_hopfLikeRightEntry {tR τ : ℝ}
    (hsin : Real.sin (focusFreq tR * τ) ≠ 0) :
    HasDerivAt (hopfLikeRightEntry tR)
      (-focusFreq tR * (focusFreq tR - Real.exp (-tR * τ / 2) *
        (tR / 2 * Real.sin (focusFreq tR * τ) + focusFreq tR * Real.cos (focusFreq tR * τ))) /
        Real.sin (focusFreq tR * τ) ^ 2) τ := by
  have he : HasDerivAt (fun r ↦ Real.exp (-tR * r / 2)) (Real.exp (-tR * τ / 2) * (-tR / 2)) τ := by
    have hl : HasDerivAt (fun r ↦ -tR * r / 2) (-tR / 2) τ := by
      simpa [one_mul] using ((hasDerivAt_id τ).const_mul (-tR)).div_const 2
    exact hl.exp
  have hl : HasDerivAt (fun r ↦ focusFreq tR * r) (focusFreq tR) τ := by
    simpa using (hasDerivAt_id τ).const_mul (focusFreq tR)
  have hnum : HasDerivAt (fun r ↦ Real.cos (focusFreq tR * r) - Real.exp (-tR * r / 2))
      (-Real.sin (focusFreq tR * τ) * focusFreq tR - Real.exp (-tR * τ / 2) * (-tR / 2)) τ :=
    hl.cos.sub he
  have hden : HasDerivAt (fun r ↦ Real.sin (focusFreq tR * r))
      (Real.cos (focusFreq tR * τ) * focusFreq tR) τ :=
    hl.sin
  have htrig : Real.sin (focusFreq tR * τ) ^ 2 + Real.cos (focusFreq tR * τ) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  have heq_fn : hopfLikeRightEntry tR = fun r ↦
      -tR / 2 + focusFreq tR * ((Real.cos (focusFreq tR * r) - Real.exp (-tR * r / 2)) /
        Real.sin (focusFreq tR * r)) :=
    funext fun r ↦ by rw [hopfLikeRightEntry_def, mul_div_assoc]
  rw [heq_fn]
  refine ((hasDerivAt_const τ (-tR / 2)).add
    ((hnum.div hden hsin).const_mul (focusFreq tR))).congr_deriv ?_
  calc 0 + focusFreq tR *
          (((-Real.sin (focusFreq tR * τ) * focusFreq tR - Real.exp (-tR * τ / 2) * (-tR / 2)) *
              Real.sin (focusFreq tR * τ) -
            (Real.cos (focusFreq tR * τ) - Real.exp (-tR * τ / 2)) *
              (Real.cos (focusFreq tR * τ) * focusFreq tR)) /
          Real.sin (focusFreq tR * τ) ^ 2)
      = (-focusFreq tR ^ 2 *
            (Real.sin (focusFreq tR * τ) ^ 2 + Real.cos (focusFreq tR * τ) ^ 2) +
          focusFreq tR * Real.exp (-tR * τ / 2) *
            (tR / 2 * Real.sin (focusFreq tR * τ) +
              focusFreq tR * Real.cos (focusFreq tR * τ))) /
          Real.sin (focusFreq tR * τ) ^ 2 := by ring
    _ = -focusFreq tR * (focusFreq tR - Real.exp (-tR * τ / 2) *
          (tR / 2 * Real.sin (focusFreq tR * τ) + focusFreq tR * Real.cos (focusFreq tR * τ))) /
          Real.sin (focusFreq tR * τ) ^ 2 := by rw [htrig, mul_one]; ring

/-- Positivity and strict anti-monotonicity of `Dynamics.hopfLikeRightEntry tR` on `[τa, τb]`
inside `(π / focusFreq tR, 2π / focusFreq tR)` whenever `0 < hopfLikeRightEntry tR τb`. -/
theorem strictAntiOn_hopfLikeRightEntry_Icc {tR τa τb : ℝ}
    (htR₁ : 0 < tR) (htR₂ : tR < 2)
    (hτa : τa ∈ Set.Ioo (Real.pi / focusFreq tR) (2 * Real.pi / focusFreq tR))
    (hτb : τb ∈ Set.Ioo (Real.pi / focusFreq tR) (2 * Real.pi / focusFreq tR))
    (hb_pos : 0 < hopfLikeRightEntry tR τb) :
    (∀ τ ∈ Set.Icc τa τb, 0 < hopfLikeRightEntry tR τ) ∧
      StrictAntiOn (hopfLikeRightEntry tR) (Set.Icc τa τb) := by
  have htR_abs : |tR| < 2 := abs_lt.2 ⟨(by norm_num : (-2 : ℝ) < 0).trans htR₁, htR₂⟩
  have hξ := focusFreq_pos htR_abs
  have hsub_Ioo : Set.Icc τa τb ⊆
      Set.Ioo (Real.pi / focusFreq tR) (2 * Real.pi / focusFreq tR) :=
    fun τ hτ ↦ ⟨hτa.1.trans_le hτ.1, hτ.2.trans_lt hτb.2⟩
  have hcont : ContinuousOn (hopfLikeRightEntry tR) (Set.Icc τa τb) :=
    (continuousOn_hopfLikeRightEntry htR_abs).mono hsub_Ioo
  have hderiv_neg : ∀ τ ∈ Set.Ioo (Real.pi / focusFreq tR) (2 * Real.pi / focusFreq tR),
      0 ≤ hopfLikeRightEntry tR τ → deriv (hopfLikeRightEntry tR) τ < 0 := by
    intro τ hτ hnonneg
    obtain ⟨hpi, h2pi⟩ := mul_focusFreq_pi_lt_two_pi htR_abs hτ
    have hsin_neg : Real.sin (focusFreq tR * τ) < 0 := sin_neg_of_pi_lt_of_lt_two_pi hpi h2pi
    have hτ_pos : 0 < τ := (div_pos Real.pi_pos hξ).trans hτ.1
    have hexp_lt : Real.exp (-tR * τ / 2) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    have hbound :
        focusFreq tR * Real.cos (focusFreq tR * τ) - (tR / 2) * Real.sin (focusFreq tR * τ) ≤
          focusFreq tR * Real.exp (-tR * τ / 2) := by
      rw [hopfLikeRightEntry_def] at hnonneg
      have hmul := mul_nonpos_of_nonneg_of_nonpos hnonneg hsin_neg.le
      rw [add_mul, div_mul_cancel₀ _ hsin_neg.ne] at hmul
      linarith
    have hlin_lt :
        tR / 2 * Real.sin (focusFreq tR * τ) + focusFreq tR * Real.cos (focusFreq tR * τ) <
          focusFreq tR * Real.exp (-tR * τ / 2) := by
      have : (tR / 2) * Real.sin (focusFreq tR * τ) < 0 :=
        mul_neg_of_pos_of_neg (half_pos htR₁) hsin_neg
      linarith
    have hnum_pos : 0 < focusFreq tR - Real.exp (-tR * τ / 2) *
        (tR / 2 * Real.sin (focusFreq tR * τ) + focusFreq tR * Real.cos (focusFreq tR * τ)) := by
      have hexp_pos : 0 < Real.exp (-tR * τ / 2) := Real.exp_pos _
      have hprod : Real.exp (-tR * τ / 2) *
          (tR / 2 * Real.sin (focusFreq tR * τ) + focusFreq tR * Real.cos (focusFreq tR * τ)) <
          focusFreq tR * Real.exp (-tR * τ / 2) ^ 2 := by
        calc Real.exp (-tR * τ / 2) *
              (tR / 2 * Real.sin (focusFreq tR * τ) + focusFreq tR * Real.cos (focusFreq tR * τ))
            < Real.exp (-tR * τ / 2) * (focusFreq tR * Real.exp (-tR * τ / 2)) :=
              mul_lt_mul_of_pos_left hlin_lt hexp_pos
          _ = focusFreq tR * Real.exp (-tR * τ / 2) ^ 2 := by ring
      have hexp_sq : Real.exp (-tR * τ / 2) ^ 2 < 1 := by nlinarith
      have hsq_lt : focusFreq tR * Real.exp (-tR * τ / 2) ^ 2 < focusFreq tR := by nlinarith
      linarith
    rw [(hasDerivAt_hopfLikeRightEntry hsin_neg.ne).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.2 hξ) hnum_pos)
      (sq_pos_of_neg hsin_neg)
  have hall_pos : ∀ τ ∈ Set.Icc τa τb, 0 < hopfLikeRightEntry tR τ := by
    by_contra! hbad
    obtain ⟨τ₁, hτ₁, hle₁⟩ := hbad
    let S : Set ℝ := {τ ∈ Set.Icc τ₁ τb | hopfLikeRightEntry tR τ ≤ 0}
    have hsub_cc : Set.Icc τ₁ τb ⊆ Set.Icc τa τb := Icc_subset_Icc hτ₁.1 le_rfl
    have hS_closed : IsClosed S := by
      have heq : S = Set.Icc τ₁ τb ∩ (hopfLikeRightEntry tR ⁻¹' Set.Iic 0) := by
        ext τ; simp [S]
      rw [heq]
      exact (hcont.mono hsub_cc).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_ne : S.Nonempty := ⟨τ₁, ⟨le_rfl, hτ₁.2⟩, hle₁⟩
    have hS_bdd : BddAbove S := ⟨τb, fun _ h ↦ h.1.2⟩
    set τ₀ := sSup S
    have hτ₀_mem : τ₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have hτ₀_lt : τ₀ < τb := hτ₀_mem.1.2.lt_of_ne fun heq ↦ by linarith [heq ▸ hτ₀_mem.2]
    have hright_pos : ∀ u ∈ Set.Ioc τ₀ τb, 0 < hopfLikeRightEntry tR u := fun u hu ↦ by
      by_contra! hle_u
      exact notMem_of_csSup_lt hu.1 hS_bdd ⟨⟨hτ₀_mem.1.1.trans hu.1.le, hu.2⟩, hle_u⟩
    have hτ₀_nonneg : 0 ≤ hopfLikeRightEntry tR τ₀ := by
      have hlim : Tendsto (hopfLikeRightEntry tR) (𝓝[>] τ₀) (𝓝 (hopfLikeRightEntry tR τ₀)) :=
        (hcont.continuousWithinAt (hsub_cc hτ₀_mem.1)).mono_left
          (nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem ⟨hτ₁.1.trans hτ₀_mem.1.1, hτ₀_lt⟩))
      have hev : ∀ᶠ u in 𝓝[>] τ₀, 0 ≤ hopfLikeRightEntry tR u := by
        filter_upwards [Ioo_mem_nhdsGT hτ₀_lt] with u hu
        exact (hright_pos u ⟨hu.1, hu.2.le⟩).le
      exact ge_of_tendsto hlim hev
    have hd_neg : deriv (hopfLikeRightEntry tR) τ₀ < 0 :=
      hderiv_neg τ₀ (hsub_Ioo (hsub_cc hτ₀_mem.1)) hτ₀_nonneg
    have hsin₀ : Real.sin (focusFreq tR * τ₀) ≠ 0 := by
      obtain ⟨hpi, h2pi⟩ := mul_focusFreq_pi_lt_two_pi htR_abs (hsub_Ioo (hsub_cc hτ₀_mem.1))
      exact (sin_neg_of_pi_lt_of_lt_two_pi hpi h2pi).ne
    have hslope := (hasDerivAt_hopfLikeRightEntry hsin₀).tendsto_slope_zero
    rw [← (hasDerivAt_hopfLikeRightEntry hsin₀).deriv] at hslope
    have hslope_gt : Tendsto (fun t ↦ t⁻¹ • (hopfLikeRightEntry tR (τ₀ + t) -
        hopfLikeRightEntry tR τ₀)) (𝓝[>] 0) (𝓝 (deriv (hopfLikeRightEntry tR) τ₀)) :=
      hslope.mono_left (nhdsWithin_mono _ fun _ h ↦ ne_of_gt h)
    have hev_neg : ∀ᶠ t in 𝓝[>] 0,
        t⁻¹ • (hopfLikeRightEntry tR (τ₀ + t) - hopfLikeRightEntry tR τ₀) < 0 :=
      (tendsto_order.1 hslope_gt).2 0 hd_neg
    obtain ⟨t, ht_neg, ht_mem⟩ :=
      (hev_neg.and (Ioo_mem_nhdsGT (sub_pos.2 hτ₀_lt))).exists
    have hu_mem : τ₀ + t ∈ Set.Ioc τ₀ τb := ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
    have hu_pos := hright_pos (τ₀ + t) hu_mem
    simp only [smul_eq_mul] at ht_neg
    have hdiff_neg : hopfLikeRightEntry tR (τ₀ + t) - hopfLikeRightEntry tR τ₀ < 0 := by
      nlinarith [inv_pos.2 ht_mem.1]
    linarith [hτ₀_mem.2]
  refine ⟨hall_pos, strictAntiOn_of_deriv_neg (convex_Icc τa τb) hcont fun τ ht ↦ ?_⟩
  rw [interior_Icc] at ht
  exact hderiv_neg τ (hsub_Ioo ⟨ht.1.le, ht.2.le⟩) (hall_pos τ ⟨ht.1.le, ht.2.le⟩).le

/-- Surjectivity of `Dynamics.hopfLikeRightEntry tR` onto `ℝ` (`0 < tR < 2`), in particular onto
`(0, ∞)`: for every `y₁ : ℝ`, there exists `τ ∈ Ioo (π / focusFreq tR) (2 * π / focusFreq tR)` with
`hopfLikeRightEntry tR τ = y₁`. -/
theorem exists_hopfLikeRightEntry_eq {tR y₁ : ℝ} (htR₁ : 0 < tR) (htR₂ : tR < 2) :
    ∃ τ ∈ Set.Ioo (Real.pi / focusFreq tR) (2 * Real.pi / focusFreq tR),
      hopfLikeRightEntry tR τ = y₁ := by
  have htR_abs : |tR| < 2 := abs_lt.2 ⟨(by norm_num : (-2 : ℝ) < 0).trans htR₁, htR₂⟩
  have hξ := focusFreq_pos htR_abs
  set TR := Real.pi / focusFreq tR
  set T2 := 2 * Real.pi / focusFreq tR
  have hTR_lt : TR < T2 := by
    dsimp [TR, T2]
    exact div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hξ
  have hev_top : ∀ᶠ τ in 𝓝[>] TR, y₁ < hopfLikeRightEntry tR τ :=
    (tendsto_atTop.1 (tendsto_hopfLikeRightEntry_nhdsGT_pi htR₁ htR₂)) (y₁ + 1) |>.mono
      fun _ h ↦ by linarith
  obtain ⟨τa, hτa_gt, hτa_mem⟩ := (hev_top.and (Ioo_mem_nhdsGT hTR_lt)).exists
  have hev_bot : ∀ᶠ τ in 𝓝[<] T2, hopfLikeRightEntry tR τ < y₁ :=
    (tendsto_atBot.1 (tendsto_hopfLikeRightEntry_nhdsLT_two_pi htR₁ htR₂)) (y₁ - 1) |>.mono
      fun _ h ↦ by linarith
  obtain ⟨τb, hτb_lt, hτb_mem⟩ := (hev_bot.and (Ioo_mem_nhdsLT hτa_mem.2)).exists
  have hcont : ContinuousOn (hopfLikeRightEntry tR) (Set.Icc τa τb) :=
    (continuousOn_hopfLikeRightEntry htR_abs).mono
      fun τ hτ ↦ ⟨hτa_mem.1.trans_le hτ.1, hτ.2.trans_lt hτb_mem.2⟩
  obtain ⟨τ, hτ_cc, hτ_eq⟩ :=
    intermediate_value_Icc' hτb_mem.1.le hcont ⟨hτb_lt.le, hτa_gt.le⟩
  exact ⟨τ, ⟨hτa_mem.1.trans_le hτ_cc.1, hτ_cc.2.trans_lt hτb_mem.2⟩, hτ_eq⟩

end Dynamics
