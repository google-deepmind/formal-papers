module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import TauCeti.Analysis.Calculus.Gradient

import PaperLib.Analysis.NonlinearParabolicRegularity.QuasilinearBarrier
import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicHarnack
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Interior Gradient Hölder Estimate for Quasilinear Parabolic Equations

This module proves the quantitative interior parabolic Hölder estimate (`C^{0,γ}` for `∇_x u`)
for smooth solutions of uniformly parabolic quasilinear equations
`∂_t u - ∑ i j, a_{ij}(x, u, ∇u) D²_{ij} u = b(x, u, ∇u) + F(x, t)` on the unit cylinder
`ball 0 1 ×ˢ Icc (-1) 0`.

The proof avoids any small-oscillation assumption or finite ε-net by combining
`quasilinear_exp_supersolution` with the Krylov–Safonov parabolic weak Harnack inequality
(`parabolic_weak_harnack_unit`).

## Main declarations

* `TauCeti.PDE.quasilinear_interior_grad_holder`: uniform parabolic Hölder bound for `∇_x u`
  on `closedBall 0 (1 / 2) ×ˢ Icc (-1 / 4) 0`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Matrix RealInnerProductSpace

variable {n : ℕ}

/-! ### Directional weak Harnack decay and zero-smallness ball contraction -/

section BallContraction

/-- Parabolic rescaling of a supersolution `L_a v ≥ -f₀` from `ball x₀ r ×ˢ Ioo (t₀ - r²) t₀`
to `ball 0 1 ×ˢ Ioo (-1) 0`. -/
private lemma rescale_supersolution_neg_unit {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ r f₀ : ℝ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hr : 0 < r)
    (hv_cd : ContDiffOn ℝ 2 (uncurry v) (ball x₀ r ×ˢ Ioo (t₀ - r ^ 2) t₀))
    (hv_super : ∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (t₀ - r ^ 2) t₀,
      -f₀ ≤ deriv (v x) t - ∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ v y t) x i j)
    {X : EuclideanSpace ℝ (Fin n)} (hX : X ∈ ball 0 1) {S : ℝ} (hS : S ∈ Ioo (-1 : ℝ) 0) :
    -(r ^ 2 * f₀) ≤
      deriv (fun τ ↦ v (x₀ + r • X) (t₀ + r ^ 2 * τ)) S -
        ∑ i, ∑ j, a (x₀ + r • X) (t₀ + r ^ 2 * S) i j *
          hessianMatrix (fun Y ↦ v (x₀ + r • Y) (t₀ + r ^ 2 * S)) X i j := by
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hx_mem : x₀ + r • X ∈ ball x₀ r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    have hX' : ‖X‖ < 1 := by simpa [mem_ball_zero_iff] using hX
    nlinarith
  have ht_mem : t₀ + r ^ 2 * S ∈ Ioo (t₀ - r ^ 2) t₀ :=
    ⟨by nlinarith [hS.1, hr2], by nlinarith [hS.2, hr2]⟩
  have hv_at : ContDiffAt ℝ 2 (uncurry v) (x₀ + r • X, t₀ + r ^ 2 * S) :=
    hv_cd.contDiffAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds (x := (_, _)) ⟨hx_mem, ht_mem⟩)
  have hdt : deriv (fun τ ↦ v (x₀ + r • X) (t₀ + r ^ 2 * τ)) S =
      r ^ 2 * deriv (v (x₀ + r • X)) (t₀ + r ^ 2 * S) := by
    have hv_t : DifferentiableAt ℝ (v (x₀ + r • X)) (t₀ + r ^ 2 * S) :=
      (contDiffAt_time_of_uncurry hv_at).differentiableAt (by decide)
    have hlin : HasDerivAt (fun τ : ℝ ↦ t₀ + r ^ 2 * τ) (r ^ 2) S := by
      simpa using ((hasDerivAt_id S).const_mul (r ^ 2)).const_add t₀
    have hd := (hv_t.hasDerivAt.comp S hlin).deriv
    change deriv (fun τ ↦ v (x₀ + r • X) (t₀ + r ^ 2 * τ)) S = _ at hd
    rw [hd]; ring
  have hhess : ∀ i j, hessianMatrix (fun Y ↦ v (x₀ + r • Y) (t₀ + r ^ 2 * S)) X i j =
      r ^ 2 * hessianMatrix (fun y ↦ v y (t₀ + r ^ 2 * S)) (x₀ + r • X) i j := fun i j ↦ by
    have hv_x : ContDiffAt ℝ 2 (fun y ↦ v y (t₀ + r ^ 2 * S)) (x₀ + r • X) :=
      contDiffAt_space_of_uncurry hv_at
    have haff : ∀ Y, HasFDerivAt (fun Z : EuclideanSpace ℝ (Fin n) ↦ x₀ + r • Z)
        (r • ContinuousLinearMap.id ℝ _) Y := fun Y ↦ by
      simpa using ((hasFDerivAt_id Y).const_smul r).const_add x₀
    have hfd1 : fderiv ℝ (fun Y ↦ v (x₀ + r • Y) (t₀ + r ^ 2 * S)) =ᶠ[𝓝 X]
        fun Y ↦ r • fderiv ℝ (fun y ↦ v y (t₀ + r ^ 2 * S)) (x₀ + r • Y) := by
      have hcont : Continuous (fun Y : EuclideanSpace ℝ (Fin n) ↦ x₀ + r • Y) := by fun_prop
      filter_upwards [hcont.continuousAt.eventually (hv_x.eventually (by decide))] with Y hY
      have hd1 := ((hY.differentiableAt (by decide)).hasFDerivAt.comp Y (haff Y)).fderiv
      change fderiv ℝ (fun Z ↦ v (x₀ + r • Z) (t₀ + r ^ 2 * S)) Y = _ at hd1
      rw [hd1]; ext w; simp [smul_eq_mul]
    rw [hessianMatrix_apply, hfd1.fderiv_eq]
    have hfd2_at : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ v y (t₀ + r ^ 2 * S))) (x₀ + r • X) :=
      (hv_x.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    have hd2 := ((hfd2_at.hasFDerivAt.comp X (haff X)).const_smul r).fderiv
    change fderiv ℝ (fun Y ↦ r • fderiv ℝ (fun y ↦ v y (t₀ + r ^ 2 * S)) (x₀ + r • Y)) X = _ at hd2
    rw [hd2]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, hessianMatrix_apply, smul_eq_mul]
    ring
  rw [hdt]
  simp_rw [hhess]
  have hsum : ∑ i, ∑ j, a (x₀ + r • X) (t₀ + r ^ 2 * S) i j *
        (r ^ 2 * hessianMatrix (fun y ↦ v y (t₀ + r ^ 2 * S)) (x₀ + r • X) i j) =
      r ^ 2 * ∑ i, ∑ j, a (x₀ + r • X) (t₀ + r ^ 2 * S) i j *
        hessianMatrix (fun y ↦ v y (t₀ + r ^ 2 * S)) (x₀ + r • X) i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, ← mul_sub]
  have hsup := hv_super (x₀ + r • X) hx_mem (t₀ + r ^ 2 * S) ht_mem
  have hmul := mul_le_mul_of_nonneg_left hsup hr2.le
  linarith

/-- Directional weak Harnack decay for `∇u`: if `∇u(Q_r) ⊆ closedBall q R` (`0 < R ≤ 2 M₁`)
and `⟨∇u - q, e⟩ ≤ a_thr * R` holds on at least half of `Q_bot` (`a_thr ∈ [0, 9/10]`), then on
all of `Q_{r/2}` we have `2 K₀ L (⟨∇u - q, e⟩ - R) + K₀ (‖∇u - q‖² - R²) ≤ -η₀`. -/
private theorem directional_exp_decay (hn : 0 < n) {lam Lam M₁ L_a L_b L_F c_wh ε_wh : ℝ}
    (hlam : 0 < lam) (hM₁ : 0 ≤ M₁) (hLa : 0 ≤ L_a) (hLb : 0 ≤ L_b) (hLF : 0 ≤ L_F)
    (hwh : ∀ {f₀ : ℝ}
      {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
      {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
      0 ≤ f₀ → f₀ ≤ ε_wh →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t ∈ Ioo (-1 : ℝ) 0,
        IsUniformlyParabolicMatrix lam Lam (a x t)) →
      ContinuousOn (uncurry u) (ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc (-1 : ℝ) 0) →
      ContDiffOn ℝ 2 (uncurry u) (ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Ioo (-1 : ℝ) 0) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t ∈ Icc (-1 : ℝ) 0, 0 ≤ u x t) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t ∈ Ioo (-1 : ℝ) 0,
        -f₀ ≤ deriv (u x) t - ∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ u y t) x i j) →
      ENNReal.ofReal (1 / 2 : ℝ) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ
          Ioo (-1 : ℝ) (-1 / 2)) ≤
        volume ({z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Ioo (-1 : ℝ) (-1 / 2) |
          1 ≤ u z.1 z.2}) →
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), ∀ t ∈ Icc (-1 / 4 : ℝ) 0,
        c_wh ≤ u x t)
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {F u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x₀ q e : EuclideanSpace ℝ (Fin n)} {t₀ r R a_thr : ℝ}
    (hr : 0 < r) (hR_pos : 0 < R) (hR_le : R ≤ 2 * M₁)
    (ha_thr_le : a_thr ≤ 9 / 10) (he : ‖e‖ = 1)
    (hu_cd_Icc : ∀ z ∈ ball x₀ r ×ˢ Icc (t₀ - r ^ 2) t₀, ContDiffAt ℝ 3 (uncurry u) z)
    (ha_parab : ∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (t₀ - r ^ 2) t₀,
      IsUniformlyParabolicMatrix lam Lam (a x (u x t) (gradient (fun y ↦ u y t) x)))
    (ha_diff : ∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (t₀ - r ^ 2) t₀, ∀ i j, DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j)
      (x, u x t, gradient (fun y ↦ u y t) x))
    (ha_bd : ∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (t₀ - r ^ 2) t₀, ∀ i j, ‖fderiv ℝ
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j)
      (x, u x t, gradient (fun y ↦ u y t) x)‖ ≤ L_a)
    (hb_diff : ∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (t₀ - r ^ 2) t₀, DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦ b q.1 q.2.1 q.2.2)
      (x, u x t, gradient (fun y ↦ u y t) x))
    (hb_bd : ∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (t₀ - r ^ 2) t₀, ‖fderiv ℝ
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦ b q.1 q.2.1 q.2.2)
      (x, u x t, gradient (fun y ↦ u y t) x)‖ ≤ L_b)
    (hF_diff : ∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (t₀ - r ^ 2) t₀, DifferentiableAt ℝ (fun y ↦ F y t) x)
    (hF_bd : ∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (t₀ - r ^ 2) t₀, ‖fderiv ℝ (fun y ↦ F y t) x‖ ≤ L_F)
    (hpde : ∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (t₀ - r ^ 2) t₀, deriv (u x) t =
      (∑ i, ∑ j, a x (u x t) (gradient (fun z ↦ u z t) x) i j *
        hessianMatrix (fun z ↦ u z t) x i j) +
      b x (u x t) (gradient (fun z ↦ u z t) x) + F x t)
    (hgrad_bd : ∀ x ∈ ball x₀ r, ∀ t ∈ Icc (t₀ - r ^ 2) t₀,
      ‖gradient (fun y ↦ u y t) x‖ ≤ M₁)
    (hball : ∀ x ∈ ball x₀ r, ∀ t ∈ Icc (t₀ - r ^ 2) t₀,
      ‖gradient (fun y ↦ u y t) x - q‖ ≤ R)
    (hmeas : ENNReal.ofReal (1 / 2 : ℝ) *
        volume (ball x₀ (r / 2) ×ˢ Ioo (t₀ - r ^ 2) (t₀ - r ^ 2 / 2)) ≤
      volume ({z ∈ ball x₀ (r / 2) ×ˢ Ioo (t₀ - r ^ 2) (t₀ - r ^ 2 / 2) |
        inner ℝ (gradient (fun y ↦ u y z.2) z.1 - q) e ≤ a_thr * R}))
    (hR_ge :
      let K₀ : ℝ := (n : ℝ) ^ 3 * L_a ^ 2 / (4 * lam ^ 2) + 1
      let A_rhs : ℝ :=
        2 * (n : ℝ) ^ 4 * (L_a * (1 + M₁)) ^ 2 / lam +
        2 * (n : ℝ) ^ 2 * L_b ^ 2 / lam +
        (n : ℝ) * (L_b * (1 + M₁) + L_F)
      let C_D : ℝ := (1 + 2 * M₁) * (2 * M₁) + 20 / K₀
      2 * K₀ * A_rhs * C_D ^ 2 * r ^ 2 ≤ ε_wh * R ^ 2) :
    let K₀ : ℝ := (n : ℝ) ^ 3 * L_a ^ 2 / (4 * lam ^ 2) + 1
    let L : ℝ := 2 / ((1 - a_thr) * K₀ * R)
    let η₀ : ℝ := -Real.log (1 - min c_wh 1 / 2)
    ∀ x ∈ closedBall x₀ (r / 2), ∀ t ∈ Icc (t₀ - r ^ 2 / 4) t₀,
      2 * K₀ * L * (inner ℝ (gradient (fun y ↦ u y t) x - q) e - R) +
        K₀ * (‖gradient (fun y ↦ u y t) x - q‖ ^ 2 - R ^ 2) ≤ -η₀ := by
  intro K₀ L η₀ x_pt hx_pt t_pt ht_pt
  have hK₀_pos : 0 < K₀ := by positivity
  have h1ma_pos : 1 / 10 ≤ 1 - a_thr := by linarith
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  let A_rhs : ℝ :=
    2 * (n : ℝ) ^ 4 * (L_a * (1 + M₁)) ^ 2 / lam +
    2 * (n : ℝ) ^ 2 * L_b ^ 2 / lam +
    (n : ℝ) * (L_b * (1 + M₁) + L_F)
  have hArhs_nn : 0 ≤ A_rhs := by positivity
  let c : EuclideanSpace ℝ (Fin n) := q - L • e
  let D : ℝ := R + L
  let M_c : ℝ := D ^ 2
  have hD_pos : 0 < D := by positivity
  have hL_le : L ≤ 20 / (K₀ * R) := by
    dsimp only [L]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hKR : 0 < K₀ * R := mul_pos hK₀_pos hR_pos
    nlinarith only [h1ma_pos, hKR]
  let C_D : ℝ := (1 + 2 * M₁) * (2 * M₁) + 20 / K₀
  have h1D2 : 1 + D ^ 2 ≤ C_D ^ 2 / R ^ 2 := by
    have hDR : D * R ≤ 2 * M₁ * (2 * M₁) + 20 / K₀ := by
      have h1 : R * R ≤ (2 * M₁) * (2 * M₁) := mul_le_mul hR_le hR_le hR_pos.le (by positivity)
      have h2 : L * R ≤ 20 / K₀ := by
        calc L * R ≤ (20 / (K₀ * R)) * R := mul_le_mul_of_nonneg_right hL_le hR_pos.le
          _ = 20 / K₀ := by field_simp [hK₀_pos.ne', hR_pos.ne']
      dsimp only [D]; linarith only [h1, h2]
    have hR1 : R + D * R ≤ C_D := by dsimp only [C_D]; linarith only [hR_le, hDR]
    have hsq : R ^ 2 + (D * R) ^ 2 ≤ (R + D * R) ^ 2 := by
      nlinarith only [mul_nonneg hR_pos.le (mul_nonneg hD_pos.le hR_pos.le)]
    rw [le_div_iff₀ (pow_pos hR_pos 2)]
    calc (1 + D ^ 2) * R ^ 2 = R ^ 2 + (D * R) ^ 2 := by ring
      _ ≤ (R + D * R) ^ 2 := hsq
      _ ≤ C_D ^ 2 := pow_le_pow_left₀ (by positivity) hR1 2
  -- Define `v` and its unit-scale rescaling `ũ = 2 * ṽ`:
  let v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun y s ↦ 1 - Real.exp (K₀ * (‖gradient (fun z ↦ u z s) y - c‖ ^ 2 - M_c))
  let T : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ :=
    fun z ↦ (x₀ + r • z.1, t₀ + r ^ 2 * z.2)
  let ũ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun X S ↦ 2 * v (x₀ + r • X) (t₀ + r ^ 2 * S)
  let ã : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun X S ↦ a (x₀ + r • X) (u (x₀ + r • X) (t₀ + r ^ 2 * S))
      (gradient (fun y ↦ u y (t₀ + r ^ 2 * S)) (x₀ + r • X))
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hT_Icc : MapsTo T (ball 0 1 ×ˢ Icc (-1 : ℝ) 0) (ball x₀ r ×ˢ Icc (t₀ - r ^ 2) t₀) := by
    rintro ⟨X, S⟩ ⟨hX, hS1, hS2⟩
    have hX' : ‖X‖ < 1 := by simpa [mem_ball_zero_iff] using hX
    refine ⟨?_, by change t₀ - r ^ 2 ≤ t₀ + r ^ 2 * S; nlinarith only [hr2, hS1],
      by change t₀ + r ^ 2 * S ≤ t₀; nlinarith only [hr2, hS2]⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith only [hr, hX']
  have hT_Ioo : MapsTo T (ball 0 1 ×ˢ Ioo (-1 : ℝ) 0) (ball x₀ r ×ˢ Ioo (t₀ - r ^ 2) t₀) := by
    rintro ⟨X, S⟩ ⟨hX, hS1, hS2⟩
    have hX' : ‖X‖ < 1 := by simpa [mem_ball_zero_iff] using hX
    refine ⟨?_, by change t₀ - r ^ 2 < t₀ + r ^ 2 * S; nlinarith only [hr2, hS1],
      by change t₀ + r ^ 2 * S < t₀; nlinarith only [hr2, hS2]⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith only [hr, hX']
  -- Smoothness of `v` on `ball x₀ r ×ˢ Icc (t₀ - r²) t₀`:
  have hv_cd_at : ∀ z ∈ ball x₀ r ×ˢ Icc (t₀ - r ^ 2) t₀, ContDiffAt ℝ 2 (uncurry v) z := by
    rintro ⟨x, t⟩ hz
    have hu3 := hu_cd_Icc (x, t) hz
    have hW_cd : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
        ∑ m : Fin n, (gradient (fun y ↦ u y w.2) w.1 m - c m) ^ 2) (x, t) :=
      ContDiffAt.sum fun m _ ↦
        ((contDiffAt_gradient_apply_uncurry hu3 m).sub contDiffAt_const).pow 2
    have heq : uncurry v = fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
        1 - Real.exp
          (K₀ * ((∑ m : Fin n, (gradient (fun y ↦ u y w.2) w.1 m - c m) ^ 2) - M_c)) := by
      ext ⟨y, s⟩
      have hsq : ‖gradient (fun z ↦ u z s) y - c‖ ^ 2 =
          ∑ m : Fin n, (gradient (fun z ↦ u z s) y m - c m) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun m _ ↦ by simp
      simp [v, hsq]
    rw [heq]
    exact contDiffAt_const.sub ((contDiffAt_const.mul (hW_cd.sub contDiffAt_const)).exp)
  have hT_cd : ContDiff ℝ 2 T :=
    (contDiff_const.add (contDiff_fst.const_smul r)).prodMk
      (contDiff_const.add (contDiff_snd.const_smul (r ^ 2)))
  have hv_cont : ContinuousOn (uncurry v) (ball x₀ r ×ˢ Icc (t₀ - r ^ 2) t₀) :=
    fun z hz ↦ (hv_cd_at z hz).continuousAt.continuousWithinAt
  have hv_cd_on : ContDiffOn ℝ 2 (uncurry v) (ball x₀ r ×ˢ Ioo (t₀ - r ^ 2) t₀) :=
    fun z hz ↦ (hv_cd_at z ⟨hz.1, hz.2.1.le, hz.2.2.le⟩).contDiffWithinAt
  have hũ_cont : ContinuousOn (uncurry ũ) (ball 0 1 ×ˢ Icc (-1 : ℝ) 0) := by
    have heq : uncurry ũ = fun z ↦ 2 * uncurry v (T z) := rfl
    rw [heq]
    exact continuousOn_const.mul (hv_cont.comp hT_cd.continuous.continuousOn hT_Icc)
  have hũ_cd : ContDiffOn ℝ 2 (uncurry ũ) (ball 0 1 ×ˢ Ioo (-1 : ℝ) 0) := by
    have heq : uncurry ũ = fun z ↦ 2 * uncurry v (T z) := rfl
    rw [heq]
    exact contDiffOn_const.mul (hv_cd_on.comp hT_cd.contDiffOn hT_Ioo)
  -- Nonnegativity `0 ≤ ũ`:
  have hdist_c : ∀ x ∈ ball x₀ r, ∀ t ∈ Icc (t₀ - r ^ 2) t₀,
      ‖gradient (fun y ↦ u y t) x - c‖ ≤ D := fun x hx t ht ↦ by
    have htri := norm_add_le (gradient (fun y ↦ u y t) x - q) (L • e)
    have heq : (gradient (fun y ↦ u y t) x - q) + L • e = gradient (fun y ↦ u y t) x - c := by
      dsimp only [c]; abel
    rw [heq, norm_smul, Real.norm_of_nonneg hL_pos.le, he, mul_one] at htri
    exact htri.trans (add_le_add (hball x hx t ht) le_rfl)
  have hũ_nn : ∀ X ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ S ∈ Icc (-1 : ℝ) 0,
      0 ≤ ũ X S := fun X hX S hS ↦ by
    have hmem := hT_Icc (x := (X, S)) ⟨hX, hS⟩
    have hd := hdist_c _ hmem.1 _ hmem.2
    have hsq : ‖gradient (fun y ↦ u y (t₀ + r ^ 2 * S)) (x₀ + r • X) - c‖ ^ 2 ≤ M_c :=
      pow_le_pow_left₀ (norm_nonneg _) hd 2
    have hexp : Real.exp (K₀ * (‖gradient (fun y ↦ u y (t₀ + r ^ 2 * S)) (x₀ + r • X) - c‖ ^ 2 -
        M_c)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hK₀_pos.le (by linarith only [hsq]))
    dsimp only [ũ, v]; linarith only [hexp]
  -- Supersolution inequality for `ũ` with forcing `f₀ = 2 * r² * K₀ * A_rhs * (1 + D²) ≤ ε_wh`:
  let f₀ : ℝ := 2 * r ^ 2 * (K₀ * A_rhs * (1 + D ^ 2))
  have hf₀_nn : 0 ≤ f₀ := by positivity
  have hf₀_le : f₀ ≤ ε_wh := by
    calc f₀ = 2 * K₀ * A_rhs * (1 + D ^ 2) * r ^ 2 := by dsimp only [f₀]; ring
      _ ≤ 2 * K₀ * A_rhs * (C_D ^ 2 / R ^ 2) * r ^ 2 := by gcongr
      _ = (2 * K₀ * A_rhs * C_D ^ 2 * r ^ 2) / R ^ 2 := by ring
      _ ≤ ε_wh := (div_le_iff₀ (pow_pos hR_pos 2)).mpr hR_ge
  have hv_super : ∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (t₀ - r ^ 2) t₀,
      -(K₀ * A_rhs * (1 + D ^ 2)) ≤
        deriv (v x) t - ∑ i, ∑ j, a x (u x t) (gradient (fun y ↦ u y t) x) i j *
          hessianMatrix (fun y ↦ v y t) x i j := fun x hx t ht ↦ by
    have hIcc : t ∈ Icc (t₀ - r ^ 2) t₀ := ⟨ht.1.le, ht.2.le⟩
    have hd := hdist_c x hx t hIcc
    exact quasilinear_exp_supersolution hn hlam hM₁ hLa hLb hLF
      (hu_cd_Icc (x, t) ⟨hx, hIcc⟩) (ha_parab x hx t ht)
      (ha_diff x hx t ht) (ha_bd x hx t ht) (hb_diff x hx t ht) (hb_bd x hx t ht)
      (hF_diff x hx t ht) (hF_bd x hx t ht)
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦ hpde y hy t ht)
      (hgrad_bd x hx t hIcc) hD_pos.le hd (pow_le_pow_left₀ (norm_nonneg _) hd 2)
  have hũ_super : ∀ X ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ S ∈ Ioo (-1 : ℝ) 0,
      -f₀ ≤ deriv (ũ X) S - ∑ i, ∑ j, ã X S i j * hessianMatrix (fun Y ↦ ũ Y S) X i j := by
    intro X hX S hS
    have hres := rescale_supersolution_neg_unit
      (a := fun y s ↦ a y (u y s) (gradient (fun z ↦ u z s) y)) hr hv_cd_on hv_super hX hS
    have hdt2 : deriv (ũ X) S = 2 * deriv (fun τ ↦ v (x₀ + r • X) (t₀ + r ^ 2 * τ)) S := by
      change deriv (fun τ ↦ 2 * v (x₀ + r • X) (t₀ + r ^ 2 * τ)) S = _
      have hvT : ContDiffAt ℝ 2 (uncurry fun Y τ ↦ v (x₀ + r • Y) (t₀ + r ^ 2 * τ)) (X, S) :=
        (hv_cd_at _ (hT_Icc (x := (X, S)) ⟨hX, hS.1.le, hS.2.le⟩)).comp (X, S) hT_cd.contDiffAt
      exact deriv_const_mul 2 ((contDiffAt_time_of_uncurry hvT).differentiableAt (by decide))
    have hhess2 : ∀ i j, hessianMatrix (fun Y ↦ ũ Y S) X i j =
        2 * hessianMatrix (fun Y ↦ v (x₀ + r • Y) (t₀ + r ^ 2 * S)) X i j := fun i j ↦ by
      have hsm : (fun Y ↦ ũ Y S) = (2 : ℝ) • fun Y ↦ v (x₀ + r • Y) (t₀ + r ^ 2 * S) := by
        ext Y; simp [ũ]
      rw [hsm, hessianMatrix_smul]; rfl
    rw [hdt2]
    simp_rw [hhess2]
    have hsum2 : ∑ i, ∑ j, ã X S i j *
          (2 * hessianMatrix (fun Y ↦ v (x₀ + r • Y) (t₀ + r ^ 2 * S)) X i j) =
        2 * ∑ i, ∑ j, ã X S i j *
          hessianMatrix (fun Y ↦ v (x₀ + r • Y) (t₀ + r ^ 2 * S)) X i j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum2, ← mul_sub]
    dsimp only [f₀, ã] at hres ⊢
    linarith only [hres]
  -- Measure condition on `ball 0 (1/2) ×ˢ Ioo (-1) (-1/2)`:
  have hT_Qbot : T '' (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Ioo (-1 : ℝ) (-1 / 2)) =
      ball x₀ (r / 2) ×ˢ Ioo (t₀ - r ^ 2) (t₀ - r ^ 2 / 2) := by
    ext ⟨x, t⟩
    simp only [mem_image, mem_prod, mem_ball, mem_Ioo, dist_eq_norm, sub_zero]
    constructor
    · rintro ⟨⟨X, S⟩, ⟨hX, hS1, hS2⟩, hEq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      refine ⟨?_, by nlinarith only [hr2, hS1], by nlinarith only [hr2, hS2]⟩
      simp only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
      nlinarith only [hr, hX]
    · rintro ⟨hx, ht1, ht2⟩
      refine ⟨(r⁻¹ • (x - x₀), (t - t₀) / r ^ 2), ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_lt_iff₀ hr]
        linarith only [hx]
      · rw [lt_div_iff₀ hr2]; linarith only [ht1]
      · rw [div_lt_iff₀ hr2]; linarith only [ht2]
      · refine Prod.ext ?_ ?_
        · simp [T, smul_smul, mul_inv_cancel₀ hr.ne']
        · simp [T, mul_div_cancel₀ _ hr2.ne']
  have hmeas_unit : ENNReal.ofReal (1 / 2 : ℝ) *
      volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Ioo (-1 : ℝ) (-1 / 2)) ≤
      volume ({z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Ioo (-1 : ℝ) (-1 / 2) |
        1 ≤ ũ z.1 z.2}) := by
    let E_u : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
      {z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Ioo (-1 : ℝ) (-1 / 2) | 1 ≤ ũ z.1 z.2}
    have hE_sub : {z ∈ ball x₀ (r / 2) ×ˢ Ioo (t₀ - r ^ 2) (t₀ - r ^ 2 / 2) |
        inner ℝ (gradient (fun y ↦ u y z.2) z.1 - q) e ≤ a_thr * R} ⊆ T '' E_u := by
      rintro z ⟨hzQ, hzin⟩
      rw [← hT_Qbot] at hzQ
      obtain ⟨w, hwQ, rfl⟩ := hzQ
      refine ⟨w, ⟨hwQ, ?_⟩, rfl⟩
      have hw1 : T w ∈ ball x₀ r ×ˢ Icc (t₀ - r ^ 2) t₀ := by
        have hwQ' : w ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc (-1 : ℝ) 0 :=
          ⟨ball_subset_ball (by norm_num) hwQ.1, hwQ.2.1.le, by linarith only [hwQ.2.2]⟩
        exact hT_Icc hwQ'
      have hnb : ‖gradient (fun y ↦ u y (T w).2) (T w).1 - q‖ ≤ R := hball _ hw1.1 _ hw1.2
      have hexp_arg : ‖gradient (fun y ↦ u y (T w).2) (T w).1 - c‖ ^ 2 - M_c ≤
          -2 * L * (1 - a_thr) * R := by
        have hrew : gradient (fun y ↦ u y (T w).2) (T w).1 - c =
            (gradient (fun y ↦ u y (T w).2) (T w).1 - q) + L • e := by dsimp only [c]; abel
        rw [hrew, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hL_pos.le, he, mul_one,
          inner_smul_right]
        have hsq : ‖gradient (fun y ↦ u y (T w).2) (T w).1 - q‖ ^ 2 ≤ R ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnb 2
        dsimp only [M_c, D]
        nlinarith only [hsq, hzin, hL_pos]
      have hK_arg : K₀ * (‖gradient (fun y ↦ u y (T w).2) (T w).1 - c‖ ^ 2 - M_c) ≤ -4 := by
        have h1 := mul_le_mul_of_nonneg_left hexp_arg hK₀_pos.le
        have h2 : K₀ * (-2 * L * (1 - a_thr) * R) = -4 := by
          dsimp only [L]
          have hne1 : (1 - a_thr) ≠ 0 := by linarith only [h1ma_pos]
          field_simp [hne1, hK₀_pos.ne', hR_pos.ne']; ring
        linarith only [h1, h2]
      have hexp_le : Real.exp (K₀ * (‖gradient (fun y ↦ u y (T w).2) (T w).1 - c‖ ^ 2 - M_c)) ≤
          1 / 2 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        have h4e : (2 : ℝ) ≤ Real.exp 4 := by
          have hpow : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2e 4
          rw [← Real.exp_natCast_mul] at hpow; norm_num at hpow; linarith only [hpow]
        have he4 : Real.exp (-4 : ℝ) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_eq_one_div]
          exact one_div_le_one_div_of_le two_pos h4e
        exact (Real.exp_le_exp.mpr hK_arg).trans he4
      dsimp only [ũ, v]; change 1 ≤ 2 * (1 - Real.exp _); linarith only [hexp_le]
    have hvol_le : ENNReal.ofReal (r ^ (n + 2)) * (ENNReal.ofReal (1 / 2 : ℝ) *
        volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Ioo (-1 : ℝ) (-1 / 2))) ≤
        ENNReal.ofReal (r ^ (n + 2)) * volume E_u := by
      have h1 := hmeas.trans (measure_mono hE_sub)
      rw [← hT_Qbot, volume_image_parabolicScale hr, volume_image_parabolicScale hr] at h1
      rw [← mul_assoc, mul_comm (ENNReal.ofReal (r ^ (n + 2))), mul_assoc]
      exact h1
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (pow_pos hr (n + 2))).ne'
      ENNReal.ofReal_ne_top).mp hvol_le
  -- Apply `parabolic_weak_harnack_unit` at `X = r⁻¹ • (x_pt - x₀)`, `S = (t_pt - t₀) / r²`:
  have hwh_res := hwh hf₀_nn hf₀_le
    (fun X hX S hS ↦ ha_parab _ (hT_Ioo (x := (X, S)) ⟨hX, hS⟩).1 _
      (hT_Ioo (x := (X, S)) ⟨hX, hS⟩).2)
    hũ_cont hũ_cd hũ_nn hũ_super hmeas_unit
  let X_pt : EuclideanSpace ℝ (Fin n) := r⁻¹ • (x_pt - x₀)
  let S_pt : ℝ := (t_pt - t₀) / r ^ 2
  have hX_pt : X_pt ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      inv_mul_le_iff₀ hr]
    have h := mem_closedBall.mp hx_pt; rw [dist_eq_norm] at h; linarith only [h]
  have hS_pt : S_pt ∈ Icc (-1 / 4 : ℝ) 0 :=
    ⟨(le_div_iff₀ hr2).mpr (by linarith only [ht_pt.1]),
      div_nonpos_of_nonpos_of_nonneg (by linarith only [ht_pt.2]) hr2.le⟩
  have hpt := hwh_res X_pt hX_pt S_pt hS_pt
  have hTX : x₀ + r • X_pt = x_pt := by
    dsimp only [X_pt]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have hTS : t₀ + r ^ 2 * S_pt = t_pt := by
    dsimp only [S_pt]; rw [mul_div_cancel₀ _ hr2.ne', add_sub_cancel]
  dsimp only [ũ, v] at hpt
  rw [hTX, hTS] at hpt
  have hδ_le : min c_wh 1 / 2 ≤ c_wh / 2 := div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le
  have hexp_pt : Real.exp (K₀ * (‖gradient (fun y ↦ u y t_pt) x_pt - c‖ ^ 2 - M_c)) ≤
      1 - min c_wh 1 / 2 := by linarith only [hpt, hδ_le]
  have hlog : K₀ * (‖gradient (fun y ↦ u y t_pt) x_pt - c‖ ^ 2 - M_c) ≤
      Real.log (1 - min c_wh 1 / 2) := by
    rw [← Real.log_exp (K₀ * (‖gradient (fun y ↦ u y t_pt) x_pt - c‖ ^ 2 - M_c))]
    exact Real.log_le_log (Real.exp_pos _) hexp_pt
  have hrew : gradient (fun y ↦ u y t_pt) x_pt - c =
      (gradient (fun y ↦ u y t_pt) x_pt - q) + L • e := by dsimp only [c]; abel
  rw [hrew, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hL_pos.le, he, mul_one,
    inner_smul_right] at hlog
  dsimp only [M_c, D, η₀] at hlog ⊢
  linarith only [hlog]

/-- One-step ball contraction for `∇u` without any smallness assumption or finite net:
if `∇u(Q_r) ⊆ closedBall q R` with `C_7 * r ≤ R ≤ 2 * M₁`, then there exists `q_new`
such that `∇u(Q_{r/2}) ⊆ closedBall q_new ((1 - θ) * R)`. -/
private theorem ball_contraction_step (hn : 0 < n) {lam Lam M₁ L_a L_b L_F c_wh ε_wh : ℝ}
    (hlam : 0 < lam) (hM₁ : 0 < M₁) (hLa : 0 ≤ L_a) (hLb : 0 ≤ L_b) (hLF : 0 ≤ L_F)
    (hc_wh : 0 < c_wh) (hε_wh : 0 < ε_wh)
    (hwh : ∀ {f₀ : ℝ}
      {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
      {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
      0 ≤ f₀ → f₀ ≤ ε_wh →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t ∈ Ioo (-1 : ℝ) 0,
        IsUniformlyParabolicMatrix lam Lam (a x t)) →
      ContinuousOn (uncurry u) (ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc (-1 : ℝ) 0) →
      ContDiffOn ℝ 2 (uncurry u) (ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Ioo (-1 : ℝ) 0) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t ∈ Icc (-1 : ℝ) 0, 0 ≤ u x t) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t ∈ Ioo (-1 : ℝ) 0,
        -f₀ ≤ deriv (u x) t - ∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ u y t) x i j) →
      ENNReal.ofReal (1 / 2 : ℝ) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ
          Ioo (-1 : ℝ) (-1 / 2)) ≤
        volume ({z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Ioo (-1 : ℝ) (-1 / 2) |
          1 ≤ u z.1 z.2}) →
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), ∀ t ∈ Icc (-1 / 4 : ℝ) 0,
        c_wh ≤ u x t) :
    ∃ θ C_7 : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ 0 < C_7 ∧
      ∀ {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
        {F u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
        {x₀ q : EuclideanSpace ℝ (Fin n)} {t₀ r R : ℝ},
        0 < r → C_7 * r ≤ R → R ≤ 2 * M₁ →
        (∀ z ∈ ball x₀ r ×ˢ Icc (t₀ - r ^ 2) t₀, ContDiffAt ℝ 3 (uncurry u) z) →
        (∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (t₀ - r ^ 2) t₀,
          IsUniformlyParabolicMatrix lam Lam (a x (u x t) (gradient (fun y ↦ u y t) x))) →
        (∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (t₀ - r ^ 2) t₀, ∀ i j, DifferentiableAt ℝ
          (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
            a q.1 q.2.1 q.2.2 i j) (x, u x t, gradient (fun y ↦ u y t) x)) →
        (∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (t₀ - r ^ 2) t₀, ∀ i j, ‖fderiv ℝ
          (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
            a q.1 q.2.1 q.2.2 i j) (x, u x t, gradient (fun y ↦ u y t) x)‖ ≤ L_a) →
        (∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (t₀ - r ^ 2) t₀, DifferentiableAt ℝ
          (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
            b q.1 q.2.1 q.2.2) (x, u x t, gradient (fun y ↦ u y t) x)) →
        (∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (t₀ - r ^ 2) t₀, ‖fderiv ℝ
          (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
            b q.1 q.2.1 q.2.2) (x, u x t, gradient (fun y ↦ u y t) x)‖ ≤ L_b) →
        (∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (t₀ - r ^ 2) t₀, DifferentiableAt ℝ (fun y ↦ F y t) x) →
        (∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (t₀ - r ^ 2) t₀, ‖fderiv ℝ (fun y ↦ F y t) x‖ ≤ L_F) →
        (∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (t₀ - r ^ 2) t₀, deriv (u x) t =
          (∑ i, ∑ j, a x (u x t) (gradient (fun z ↦ u z t) x) i j *
            hessianMatrix (fun z ↦ u z t) x i j) +
          b x (u x t) (gradient (fun z ↦ u z t) x) + F x t) →
        (∀ x ∈ ball x₀ r, ∀ t ∈ Icc (t₀ - r ^ 2) t₀, ‖gradient (fun y ↦ u y t) x‖ ≤ M₁) →
        (∀ x ∈ ball x₀ r, ∀ t ∈ Icc (t₀ - r ^ 2) t₀, ‖gradient (fun y ↦ u y t) x - q‖ ≤ R) →
        ∃ q_new : EuclideanSpace ℝ (Fin n),
          ∀ x ∈ closedBall x₀ (r / 2), ∀ t ∈ Icc (t₀ - r ^ 2 / 4) t₀,
            ‖gradient (fun y ↦ u y t) x - q_new‖ ≤ (1 - θ) * R := by
  let K₀ : ℝ := (n : ℝ) ^ 3 * L_a ^ 2 / (4 * lam ^ 2) + 1
  have hK₀_pos : 0 < K₀ := by positivity
  let A_rhs : ℝ :=
    2 * (n : ℝ) ^ 4 * (L_a * (1 + M₁)) ^ 2 / lam +
    2 * (n : ℝ) ^ 2 * L_b ^ 2 / lam +
    (n : ℝ) * (L_b * (1 + M₁) + L_F)
  have hArhs_nn : 0 ≤ A_rhs := by positivity
  let C_D : ℝ := (1 + 2 * M₁) * (2 * M₁) + 20 / K₀
  let C_7 : ℝ := Real.sqrt (2 * K₀ * A_rhs * C_D ^ 2 / ε_wh) + 1
  have hC_7_pos : 0 < C_7 := by positivity
  let δ_wh : ℝ := min c_wh 1 / 2
  have hδ_pos : 0 < δ_wh := by dsimp only [δ_wh]; positivity
  have hδ_le_half : δ_wh ≤ 1 / 2 := by
    have : min c_wh 1 ≤ 1 := min_le_right _ _; dsimp only [δ_wh]; linarith
  let η₀ : ℝ := -Real.log (1 - δ_wh)
  have hη₀_pos : 0 < η₀ := by
    dsimp only [η₀]
    linarith [Real.log_neg (by linarith : 0 < 1 - δ_wh) (by linarith : 1 - δ_wh < 1)]
  let θ₀ : ℝ := min (1 / 2) (η₀ / (8 + 2 * K₀ * (2 * M₁) ^ 2))
  let θ₂ : ℝ := min (1 / 2) ((η₀ / 2) / (40 + 2 * K₀ * (2 * M₁) ^ 2))
  let t_sh : ℝ := min (η₀ / 160) (θ₂ / 2)
  have hθ₀_pos : 0 < θ₀ := lt_min (by norm_num) (by positivity)
  have hθ₂_pos : 0 < θ₂ := lt_min (by norm_num) (by positivity)
  have ht_sh_pos : 0 < t_sh := lt_min (by positivity) (by positivity)
  let θ : ℝ := min θ₀ (min (t_sh ^ 2 / 2) (θ₂ / 2))
  have hθ_pos : 0 < θ := lt_min hθ₀_pos (lt_min (by positivity) (by positivity))
  have hθ_le : θ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨θ, C_7, hθ_pos, hθ_le, hC_7_pos, ?_⟩
  intro a b F u x₀ q t₀ r R hr hR_C7 hR_le hu_cd ha_parab ha_diff ha_bd hb_diff hb_bd
    hF_diff hF_bd hpde hgrad_bd hball
  have hR_pos : 0 < R := lt_of_lt_of_le (mul_pos hC_7_pos hr) hR_C7
  have hR_ge : 2 * K₀ * A_rhs * C_D ^ 2 * r ^ 2 ≤ ε_wh * R ^ 2 := by
    have hsq_C7 : 2 * K₀ * A_rhs * C_D ^ 2 / ε_wh ≤ C_7 ^ 2 := by
      have h1 : Real.sqrt (2 * K₀ * A_rhs * C_D ^ 2 / ε_wh) ≤ C_7 := by dsimp only [C_7]; linarith
      calc 2 * K₀ * A_rhs * C_D ^ 2 / ε_wh
          = (Real.sqrt (2 * K₀ * A_rhs * C_D ^ 2 / ε_wh)) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
        _ ≤ C_7 ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    have hmul : (2 * K₀ * A_rhs * C_D ^ 2 / ε_wh) * r ^ 2 ≤ R ^ 2 := by
      calc (2 * K₀ * A_rhs * C_D ^ 2 / ε_wh) * r ^ 2
          ≤ C_7 ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_right hsq_C7 (sq_nonneg r)
        _ = (C_7 * r) ^ 2 := by ring
        _ ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) hR_C7 2
    rw [div_mul_eq_mul_div] at hmul
    have h2 := (div_le_iff₀ hε_wh).mp hmul
    linarith only [h2]
  let Q_bot : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    ball x₀ (r / 2) ×ˢ Ioo (t₀ - r ^ 2) (t₀ - r ^ 2 / 2)
  have hQbot_fin : volume Q_bot ≠ ⊤ := by
    dsimp only [Q_bot]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_ne_top measure_ball_lt_top.ne ENNReal.ofReal_ne_top
  -- Case split on whether every unit direction has `≥ 1/2` density in `{⟨∇u - q, e⟩ ≤ R / 2}`.
  by_cases hCaseA : ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 →
      ENNReal.ofReal (1 / 2 : ℝ) * volume Q_bot ≤
        volume ({z ∈ Q_bot | inner ℝ (gradient (fun y ↦ u y z.2) z.1 - q) e ≤ (1 / 2) * R})
  · -- Case A: keep center `q_new = q`, contract every point pointwise!
    refine ⟨q, fun x hx t ht ↦ ?_⟩
    set v_pt : EuclideanSpace ℝ (Fin n) := gradient (fun y ↦ u y t) x - q
    by_cases hv0 : v_pt = 0
    · rw [hv0, norm_zero]; exact mul_nonneg (by linarith only [hθ_le]) hR_pos.le
    · have hnv_pos : 0 < ‖v_pt‖ := norm_pos_iff.mpr hv0
      let e : EuclideanSpace ℝ (Fin n) := ‖v_pt‖⁻¹ • v_pt
      have he : ‖e‖ = 1 := by
        dsimp only [e]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv_pos.le),
          inv_mul_cancel₀ hnv_pos.ne']
      have hdec := directional_exp_decay hn hlam hM₁.le hLa hLb hLF hwh
        hr hR_pos hR_le (by norm_num : (1 / 2 : ℝ) ≤ 9 / 10) he
        hu_cd ha_parab ha_diff ha_bd hb_diff hb_bd hF_diff hF_bd hpde hgrad_bd hball
        (hCaseA e he) hR_ge x hx t ht
      have hin : inner ℝ v_pt e = ‖v_pt‖ := by
        dsimp only [e]; rw [inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hnv_pos.ne']
      have hKL : 2 * K₀ * (2 / ((1 - (1 / 2 : ℝ)) * K₀ * R)) = 8 / R := by
        rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]
        field_simp [hK₀_pos.ne', hR_pos.ne']; ring
      have hnorm_le : ‖v_pt‖ ≤ R :=
        hball x (closedBall_subset_ball (by linarith only [hr]) hx) t
          ⟨by linarith only [ht.1, sq_nonneg r], ht.2⟩
      set ρ : ℝ := ‖v_pt‖ / R
      have hρ_le1 : ρ ≤ 1 := (div_le_one hR_pos).mpr hnorm_le
      have hineq : 8 * (ρ - 1) + K₀ * R ^ 2 * (ρ ^ 2 - 1) ≤ -η₀ := by
        have h1 : 8 / R * (‖v_pt‖ - R) = 8 * (ρ - 1) := by
          dsimp only [ρ]; field_simp [hR_pos.ne']
        have h2 : K₀ * (‖v_pt‖ ^ 2 - R ^ 2) = K₀ * R ^ 2 * (ρ ^ 2 - 1) := by
          dsimp only [ρ]; field_simp [hR_pos.ne']
        change 2 * K₀ * (2 / ((1 - (1 / 2 : ℝ)) * K₀ * R)) * (inner ℝ v_pt e - R) +
          K₀ * (‖v_pt‖ ^ 2 - R ^ 2) ≤ -η₀ at hdec
        rw [hin, hKL, h1, h2] at hdec; exact hdec
      have hsq_ge : 2 * (ρ - 1) ≤ ρ ^ 2 - 1 := by nlinarith only [sq_nonneg (ρ - 1)]
      have hKR2_le : K₀ * R ^ 2 ≤ K₀ * (2 * M₁) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR_pos.le hR_le 2) hK₀_pos.le
      have hlin : (8 + 2 * K₀ * (2 * M₁) ^ 2) * (ρ - 1) ≤ -η₀ := by
        have h1 : K₀ * R ^ 2 * (2 * (ρ - 1)) ≤ K₀ * R ^ 2 * (ρ ^ 2 - 1) :=
          mul_le_mul_of_nonneg_left hsq_ge (by positivity)
        have h2 : 2 * K₀ * (2 * M₁) ^ 2 * (ρ - 1) ≤ 2 * K₀ * R ^ 2 * (ρ - 1) :=
          mul_le_mul_of_nonpos_right (by linarith only [hKR2_le]) (by linarith only [hρ_le1])
        linarith only [hineq, h1, h2]
      have h1mρ : θ₀ ≤ 1 - ρ := by
        have hdenom_pos : 0 < 8 + 2 * K₀ * (2 * M₁) ^ 2 := by positivity
        have hdiv : η₀ / (8 + 2 * K₀ * (2 * M₁) ^ 2) ≤ 1 - ρ :=
          (div_le_iff₀ hdenom_pos).mpr (by linarith only [hlin])
        exact (min_le_right _ _).trans hdiv
      have hθ_le_θ₀ : θ ≤ θ₀ := min_le_left _ _
      have hρ_bd : ρ ≤ 1 - θ := by linarith only [h1mρ, hθ_le_θ₀]
      exact (div_le_iff₀ hR_pos).mp hρ_bd
  · -- Case B: some `e₀` has `> 1/2` density in `{⟨∇u - q, e₀⟩ > R / 2}`; shift `q` along `e₀`!
    have hex : ∃ e₀ : EuclideanSpace ℝ (Fin n), ‖e₀‖ = 1 ∧
        volume ({z ∈ Q_bot | inner ℝ (gradient (fun y ↦ u y z.2) z.1 - q) e₀ ≤ (1 / 2) * R}) <
          ENNReal.ofReal (1 / 2 : ℝ) * volume Q_bot := by
      by_contra hall
      exact hCaseA fun e he ↦ not_lt.mp fun hlt ↦ hall ⟨e, he, hlt⟩
    obtain ⟨e₀, he₀, hlt_e₀⟩ := hex
    -- Complement `E₀ = {z ∈ Q_bot | (1 / 2) * R < ⟨∇u - q, e₀⟩}` has density `≥ 1/2`:
    let E₀ : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
      {z ∈ Q_bot | (1 / 2) * R < inner ℝ (gradient (fun y ↦ u y z.2) z.1 - q) e₀}
    have hE₀_meas : ENNReal.ofReal (1 / 2 : ℝ) * volume Q_bot ≤ volume E₀ := by
      let E₀c : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
        {z ∈ Q_bot | inner ℝ (gradient (fun y ↦ u y z.2) z.1 - q) e₀ ≤ (1 / 2) * R}
      have hunion : Q_bot ⊆ E₀c ∪ E₀ := fun z hz ↦ by
        rcases le_or_gt (inner ℝ (gradient (fun y ↦ u y z.2) z.1 - q) e₀) ((1 / 2) * R) with
          h | h
        · exact Or.inl ⟨hz, h⟩
        · exact Or.inr ⟨hz, h⟩
      have hle : volume Q_bot ≤ volume E₀c + volume E₀ :=
        (measure_mono hunion).trans (measure_union_le E₀c E₀)
      have hsplit : volume Q_bot =
          ENNReal.ofReal (1 / 2 : ℝ) * volume Q_bot +
            ENNReal.ofReal (1 / 2 : ℝ) * volume Q_bot := by
        rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      rw [hsplit] at hle
      by_contra hnot
      have hlt2 := lt_of_not_ge hnot
      have hsum_lt : volume E₀c + volume E₀ <
          ENNReal.ofReal (1 / 2 : ℝ) * volume Q_bot + ENNReal.ofReal (1 / 2 : ℝ) * volume Q_bot :=
        ENNReal.add_lt_add hlt_e₀ hlt2
      exact not_lt.mpr hle hsum_lt
    -- For every unit vector `e` with `⟨e, e₀⟩ ≤ 0`, `E₀ ⊆ {⟨∇u - q, e⟩ ≤ (9/10) * R}`:
    have hperp_meas : ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 → inner ℝ e e₀ ≤ 0 →
        ENNReal.ofReal (1 / 2 : ℝ) * volume Q_bot ≤
          volume ({z ∈ Q_bot | inner ℝ (gradient (fun y ↦ u y z.2) z.1 - q) e ≤ (9 / 10) * R}) := by
      intro e he hdot
      refine hE₀_meas.trans (measure_mono ?_)
      rintro z ⟨hzQ, hgt⟩
      refine ⟨hzQ, ?_⟩
      have hzr : z ∈ ball x₀ r ×ˢ Icc (t₀ - r ^ 2) t₀ :=
        ⟨ball_subset_ball (by linarith only [hr]) hzQ.1, hzQ.2.1.le,
          by linarith only [hzQ.2.2, pow_pos hr 2]⟩
      obtain ⟨ξ, hξ_def⟩ : ∃ ξ : EuclideanSpace ℝ (Fin n),
          ξ = R⁻¹ • (gradient (fun y ↦ u y z.2) z.1 - q) := ⟨_, rfl⟩
      have hξ_le1 : ‖ξ‖ ≤ 1 := by
        rw [hξ_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le),
          inv_mul_le_iff₀ hR_pos, mul_one]
        exact hball _ hzr.1 _ hzr.2
      have hξ_e₀ : 1 / 2 < inner ℝ ξ e₀ := by
        rw [hξ_def, inner_smul_left, RCLike.conj_to_real, inv_mul_eq_div,
          lt_div_iff₀ hR_pos]; linarith only [hgt]
      set α : ℝ := inner ℝ ξ e₀
      let ξ' : EuclideanSpace ℝ (Fin n) := ξ - α • e₀
      have hξ'_orth : inner ℝ ξ' e₀ = 0 := by
        dsimp only [ξ', α]; rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq, he₀]; ring
      have hpyth : ‖ξ‖ ^ 2 = α ^ 2 + ‖ξ'‖ ^ 2 := by
        have hdecomp : ξ = α • e₀ + ξ' := by dsimp only [ξ']; abel
        conv_lhs => rw [hdecomp]
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, he₀, mul_one, sq_abs,
          inner_smul_left, RCLike.conj_to_real, real_inner_comm, hξ'_orth]
        ring
      have hξ'_le : ‖ξ'‖ ≤ 9 / 10 := by
        have h1 : ‖ξ'‖ ^ 2 ≤ 3 / 4 := by
          have hξsq : ‖ξ‖ ^ 2 ≤ 1 := by nlinarith only [hξ_le1, norm_nonneg ξ]
          nlinarith only [hpyth, hξsq, hξ_e₀]
        nlinarith only [h1, norm_nonneg ξ']
      have hin_le : inner ℝ ξ e ≤ 9 / 10 := by
        have hdecomp : ξ = α • e₀ + ξ' := by dsimp only [ξ']; abel
        rw [hdecomp, inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_comm e e₀]
        have h1 : α * inner ℝ e e₀ ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith only [hξ_e₀]) hdot
        have h2 : inner ℝ ξ' e ≤ ‖ξ'‖ * ‖e‖ := real_inner_le_norm ξ' e
        rw [he, mul_one] at h2; linarith only [h1, h2, hξ'_le]
      rw [hξ_def, inner_smul_left, RCLike.conj_to_real, inv_mul_le_iff₀ hR_pos] at hin_le
      linarith only [hin_le]
    -- Shift center to `q_new := q + (t_sh * R) • e₀`:
    refine ⟨q + (t_sh * R) • e₀, fun x hx t ht ↦ ?_⟩
    set v_pt : EuclideanSpace ℝ (Fin n) := gradient (fun y ↦ u y t) x - q
    obtain ⟨ξ, hξ_def⟩ : ∃ ξ : EuclideanSpace ℝ (Fin n), ξ = R⁻¹ • v_pt := ⟨_, rfl⟩
    have hnorm_v : ‖v_pt‖ ≤ R :=
      hball x (closedBall_subset_ball (by linarith only [hr]) hx) t
        ⟨by linarith only [ht.1, sq_nonneg r], ht.2⟩
    have hξ_le1 : ‖ξ‖ ≤ 1 := by
      rw [hξ_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le),
        inv_mul_le_iff₀ hR_pos, mul_one]; exact hnorm_v
    have hrew_new : gradient (fun y ↦ u y t) x - (q + (t_sh * R) • e₀) =
        R • (ξ - t_sh • e₀) := by
      rw [hξ_def]; dsimp only [v_pt]
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul, smul_smul, mul_comm R t_sh]
      abel
    rw [hrew_new, norm_smul, Real.norm_of_nonneg hR_pos.le, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hR_pos.le
    by_cases hhi : t_sh ≤ inner ℝ ξ e₀
    · -- Subcase B1: `⟨ξ, e₀⟩ ≥ t_sh` ⇒ `‖ξ - t_sh • e₀‖ ≤ 1 - t_sh² / 2`.
      have hsq : ‖ξ - t_sh • e₀‖ ^ 2 ≤ (1 - t_sh ^ 2 / 2) ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht_sh_pos.le, he₀, mul_one,
          inner_smul_right]
        have hξsq : ‖ξ‖ ^ 2 ≤ 1 := by nlinarith only [hξ_le1, norm_nonneg ξ]
        have hmul_hi := mul_le_mul_of_nonneg_left hhi ht_sh_pos.le
        nlinarith only [hξsq, sq_nonneg (t_sh ^ 2 / 2), hmul_hi]
      have ht_le1 : t_sh ^ 2 / 2 ≤ 1 := by
        have ht_le_half : t_sh ≤ 1 / 4 := by
          have h1 : t_sh ≤ θ₂ / 2 := min_le_right _ _
          have h2 : θ₂ ≤ 1 / 2 := min_le_left _ _
          linarith only [h1, h2]
        nlinarith only [ht_sh_pos, ht_le_half]
      have h1 : ‖ξ - t_sh • e₀‖ ≤ 1 - t_sh ^ 2 / 2 := by
        nlinarith only [hsq, norm_nonneg (ξ - t_sh • e₀), ht_le1]
      have hθ_le_t : θ ≤ t_sh ^ 2 / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith only [h1, hθ_le_t]
    · -- Subcase B2: `⟨ξ, e₀⟩ < t_sh` ⇒ project out positive `e₀` part and apply `hperp_meas`!
      have hlt : inner ℝ ξ e₀ < t_sh := not_le.mp hhi
      let α : ℝ := max 0 (inner ℝ ξ e₀)
      have hα_nn : 0 ≤ α := le_max_left _ _
      have hα_lt : α < t_sh := max_lt ht_sh_pos hlt
      let ξ_p : EuclideanSpace ℝ (Fin n) := ξ - α • e₀
      have hξp_dot : inner ℝ ξ_p e₀ ≤ 0 := by
        dsimp only [ξ_p, α]
        rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₀]
        have hle_m := le_max_right (0 : ℝ) (inner ℝ ξ e₀)
        linarith only [hle_m]
      have hθ_le_half2 : θ ≤ θ₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have ht_le_half2 : t_sh ≤ θ₂ / 2 := min_le_right _ _
      by_cases hξp0 : ξ_p = 0
      · have hξ_eq : ξ = α • e₀ := sub_eq_zero.mp hξp0
        have hξ_norm : ‖ξ‖ = α := by
          rw [hξ_eq, norm_smul, Real.norm_of_nonneg hα_nn, he₀, mul_one]
        have htri : ‖ξ - t_sh • e₀‖ ≤ ‖ξ‖ + t_sh := by
          have hsub := norm_sub_le ξ (t_sh • e₀)
          rw [norm_smul, Real.norm_of_nonneg ht_sh_pos.le, he₀, mul_one] at hsub; exact hsub
        have hθ₂_le : θ₂ ≤ 1 / 2 := min_le_left _ _
        linarith only [htri, hξ_norm, hα_lt, ht_le_half2, hθ₂_le, hθ_le_half2]
      · have hξp_pos : 0 < ‖ξ_p‖ := norm_pos_iff.mpr hξp0
        let e : EuclideanSpace ℝ (Fin n) := ‖ξ_p‖⁻¹ • ξ_p
        have he : ‖e‖ = 1 := by
          dsimp only [e]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hξp_pos.le),
            inv_mul_cancel₀ hξp_pos.ne']
        have he_dot : inner ℝ e e₀ ≤ 0 := by
          dsimp only [e]; rw [inner_smul_left, RCLike.conj_to_real]
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hξp_pos.le) hξp_dot
        have hα_dot : α * inner ℝ e₀ e = 0 := by
          rcases le_or_gt (inner ℝ ξ e₀) 0 with hneg | hpos
          · have hα0 : α = 0 := max_eq_left hneg
            rw [hα0, zero_mul]
          · have hαe : α = inner ℝ ξ e₀ := max_eq_right hpos.le
            have h0 : inner ℝ ξ_p e₀ = 0 := by
              dsimp only [ξ_p]; rw [hαe, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
                real_inner_self_eq_norm_sq, he₀]; ring
            have h1 : inner ℝ e₀ e = 0 := by
              rw [real_inner_comm]; dsimp only [e]; rw [inner_smul_left, RCLike.conj_to_real, h0,
                mul_zero]
            rw [h1, mul_zero]
        have hξ_in_e : inner ℝ ξ e = ‖ξ_p‖ := by
          have hdecomp : ξ = ξ_p + α • e₀ := by dsimp only [ξ_p]; abel
          rw [hdecomp, inner_add_left, inner_smul_left, RCLike.conj_to_real, hα_dot, add_zero]
          dsimp only [e]; rw [inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [hξp_pos.ne']
        have hξ_le_p : ‖ξ‖ ≤ ‖ξ_p‖ + t_sh := by
          have hdecomp : ξ = ξ_p + α • e₀ := by dsimp only [ξ_p]; abel
          have htri : ‖ξ‖ ≤ ‖ξ_p‖ + ‖α • e₀‖ := by rw [hdecomp]; exact norm_add_le _ _
          rw [norm_smul, Real.norm_of_nonneg hα_nn, he₀, mul_one] at htri
          linarith only [htri, hα_lt]
        have hdec := directional_exp_decay hn hlam hM₁.le hLa hLb hLF hwh
          hr hR_pos hR_le le_rfl he
          hu_cd ha_parab ha_diff ha_bd hb_diff hb_bd hF_diff hF_bd hpde hgrad_bd hball
          (hperp_meas e he he_dot) hR_ge x hx t ht
        have hKL : 2 * K₀ * (2 / ((1 - (9 / 10 : ℝ)) * K₀ * R)) = 40 / R := by
          rw [show (1 - (9 / 10 : ℝ)) = 1 / 10 by norm_num]
          field_simp [hK₀_pos.ne', hR_pos.ne']; ring
        have hin_v : inner ℝ v_pt e = R * inner ℝ ξ e := by
          rw [hξ_def, inner_smul_left, RCLike.conj_to_real]
          field_simp [hR_pos.ne']
        have hnorm_v_eq : ‖v_pt‖ = R * ‖ξ‖ := by
          rw [hξ_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
          field_simp [hR_pos.ne']
        have hineq : 40 * (inner ℝ ξ e - 1) + K₀ * R ^ 2 * (‖ξ‖ ^ 2 - 1) ≤ -η₀ := by
          change 2 * K₀ * (2 / ((1 - (9 / 10 : ℝ)) * K₀ * R)) * (inner ℝ v_pt e - R) +
            K₀ * (‖v_pt‖ ^ 2 - R ^ 2) ≤ -η₀ at hdec
          rw [hKL, hin_v, hnorm_v_eq] at hdec
          have h1 : 40 / R * (R * inner ℝ ξ e - R) = 40 * (inner ℝ ξ e - 1) := by
            field_simp [hR_pos.ne']
          have h2 : K₀ * ((R * ‖ξ‖) ^ 2 - R ^ 2) = K₀ * R ^ 2 * (‖ξ‖ ^ 2 - 1) := by ring
          linarith only [hdec, h1, h2]
        have ht_le_eta : 40 * t_sh ≤ η₀ / 4 := by
          have hle_t : t_sh ≤ η₀ / 160 := min_le_left _ _; linarith only [hle_t]
        have hsq_ge : 2 * (‖ξ‖ - 1) ≤ ‖ξ‖ ^ 2 - 1 := by nlinarith only [sq_nonneg (‖ξ‖ - 1)]
        have hKR2_le : K₀ * R ^ 2 ≤ K₀ * (2 * M₁) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR_pos.le hR_le 2) hK₀_pos.le
        have hlin : (40 + 2 * K₀ * (2 * M₁) ^ 2) * (‖ξ‖ - 1) ≤ -η₀ / 2 := by
          have h1 : K₀ * R ^ 2 * (2 * (‖ξ‖ - 1)) ≤ K₀ * R ^ 2 * (‖ξ‖ ^ 2 - 1) :=
            mul_le_mul_of_nonneg_left hsq_ge (by positivity)
          have h2 : 2 * K₀ * (2 * M₁) ^ 2 * (‖ξ‖ - 1) ≤ 2 * K₀ * R ^ 2 * (‖ξ‖ - 1) :=
            mul_le_mul_of_nonpos_right (by linarith only [hKR2_le]) (by linarith only [hξ_le1])
          linarith only [hineq, h1, h2, hξ_in_e, hξ_le_p, ht_le_eta, hη₀_pos]
        have hξ_bd : ‖ξ‖ ≤ 1 - θ₂ := by
          have hdenom_pos : 0 < 40 + 2 * K₀ * (2 * M₁) ^ 2 := by positivity
          have hdiv : (η₀ / 2) / (40 + 2 * K₀ * (2 * M₁) ^ 2) ≤ 1 - ‖ξ‖ :=
            (div_le_iff₀ hdenom_pos).mpr (by linarith only [hlin])
          have hθ₂_le : θ₂ ≤ 1 - ‖ξ‖ := (min_le_right _ _).trans hdiv
          linarith only [hθ₂_le]
        have htri : ‖ξ - t_sh • e₀‖ ≤ ‖ξ‖ + t_sh := by
          have hsub := norm_sub_le ξ (t_sh • e₀)
          rw [norm_smul, Real.norm_of_nonneg ht_sh_pos.le, he₀, mul_one] at hsub; exact hsub
        linarith only [htri, hξ_bd, ht_le_half2, hθ_le_half2]

end BallContraction

/-! ### Main interior gradient Hölder theorem -/

section InteriorGradHolder

/-- **Interior parabolic gradient Hölder estimate for quasilinear parabolic equations**:
for any `(lam, Lam)`-uniformly parabolic `C¹` quasilinear PDE
`∂_t u = ∑ i j, a_{ij}(x, u, ∇u) D²_{ij} u + b(x, u, ∇u) + F(x, t)` on `ball 0 1 ×ˢ Icc (-1) 0`
with `‖∇u‖ ≤ M₁` and pointwise first-derivative bounds `(L_a, L_b, L_F)`, there exist
`γ ∈ (0, 1)` and `C_γ ≥ 0` depending only on `(n, lam, Lam, M₁, L_a, L_b, L_F)` such that
`‖∇u z₁ - ∇u z₂‖ ≤ C_γ * parabolicDist z₁ z₂ ^ γ` for all
`z₁, z₂ ∈ closedBall 0 (1 / 2) ×ˢ Icc (-1 / 4) 0`. -/
theorem quasilinear_interior_grad_holder (hn : 0 < n) {lam Lam M₁ L_a L_b L_F : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hM₁ : 0 ≤ M₁) (hLa : 0 ≤ L_a) (hLb : 0 ≤ L_b)
    (hLF : 0 ≤ L_F) :
    ∃ γ C_γ : ℝ, 0 < γ ∧ γ < 1 ∧ 0 ≤ C_γ ∧
      ∀ {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
        {F u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
        (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc (-1 : ℝ) 0,
          ContDiffAt ℝ 3 (uncurry u) z) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t ∈ Ioo (-1 : ℝ) 0,
          IsUniformlyParabolicMatrix lam Lam (a x (u x t) (gradient (fun y ↦ u y t) x))) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t ∈ Ioo (-1 : ℝ) 0, ∀ i j,
          DifferentiableAt ℝ
            (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
              a q.1 q.2.1 q.2.2 i j) (x, u x t, gradient (fun y ↦ u y t) x)) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t ∈ Ioo (-1 : ℝ) 0, ∀ i j,
          ‖fderiv ℝ
            (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
              a q.1 q.2.1 q.2.2 i j) (x, u x t, gradient (fun y ↦ u y t) x)‖ ≤ L_a) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t ∈ Ioo (-1 : ℝ) 0,
          DifferentiableAt ℝ
            (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
              b q.1 q.2.1 q.2.2) (x, u x t, gradient (fun y ↦ u y t) x)) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t ∈ Ioo (-1 : ℝ) 0,
          ‖fderiv ℝ
            (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
              b q.1 q.2.1 q.2.2) (x, u x t, gradient (fun y ↦ u y t) x)‖ ≤ L_b) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t ∈ Ioo (-1 : ℝ) 0,
          DifferentiableAt ℝ (fun y ↦ F y t) x) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t ∈ Ioo (-1 : ℝ) 0,
          ‖fderiv ℝ (fun y ↦ F y t) x‖ ≤ L_F) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t ∈ Ioo (-1 : ℝ) 0,
          deriv (u x) t =
            (∑ i, ∑ j, a x (u x t) (gradient (fun z ↦ u z t) x) i j *
              hessianMatrix (fun z ↦ u z t) x i j) +
            b x (u x t) (gradient (fun z ↦ u z t) x) + F x t) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t ∈ Icc (-1 : ℝ) 0,
          ‖gradient (fun y ↦ u y t) x‖ ≤ M₁) →
        ∀ z₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Icc (-1 / 4 : ℝ) 0,
        ∀ z₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Icc (-1 / 4 : ℝ) 0,
          ‖gradient (fun y ↦ u y z₁.2) z₁.1 - gradient (fun y ↦ u y z₂.2) z₂.1‖ ≤
            C_γ * parabolicDist z₁ z₂ ^ γ := by
  let M₁' : ℝ := M₁ + 1
  have hM₁' : 0 < M₁' := by positivity
  obtain ⟨c_wh, ε_wh, hc_wh, hε_wh, hwh⟩ :=
    parabolic_weak_harnack_unit (n := n) hn hlam hLam (α₀ := 1 / 2) (by norm_num)
  obtain ⟨θ, C_7, hθ_pos, hθ_le, hC_7_pos, hstep⟩ :=
    ball_contraction_step hn hlam hM₁' hLa hLb hLF hc_wh hε_wh hwh
  -- Choose `γ ∈ (0, 1/2]` so that `1 - θ ≤ (1 / 2) ^ γ`.
  let γ : ℝ := min (1 / 2) (-Real.log (1 - θ) / Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1mθ_pos : 0 < 1 - θ := by linarith
  have h1mθ_lt1 : 1 - θ < 1 := by linarith
  have hγ_pos : 0 < γ :=
    lt_min (by norm_num) (div_pos (by linarith [Real.log_neg h1mθ_pos h1mθ_lt1]) hlog2_pos)
  have hγ_le_half : γ ≤ 1 / 2 := min_le_left _ _
  have hγ_lt1 : γ < 1 := lt_of_le_of_lt hγ_le_half (by norm_num)
  have hhalf_pow : 1 - θ ≤ (1 / 2 : ℝ) ^ γ := by
    have hγ_le : γ ≤ -Real.log (1 - θ) / Real.log 2 := min_le_right _ _
    have h1 : γ * Real.log 2 ≤ -Real.log (1 - θ) := (le_div_iff₀ hlog2_pos).mp hγ_le
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), Real.log_div one_ne_zero two_ne_zero,
      Real.log_one, zero_sub]
    rw [← Real.exp_log h1mθ_pos]
    exact Real.exp_le_exp.mpr (by linarith)
  have hhalf_ge : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ γ := by
    have h1 : (1 / 2 : ℝ) ^ (1 : ℝ) ≤ (1 / 2 : ℝ) ^ γ :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hγ_lt1.le
    simpa using h1
  let A_hold : ℝ := max (4 * M₁') C_7
  have hA_pos : 0 < A_hold := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let C_γ : ℝ := max (2 * M₁' * (8 : ℝ) ^ γ) (4 * A_hold)
  refine ⟨γ, C_γ, hγ_pos, hγ_lt1, by positivity, ?_⟩
  intro a b F u hu_cd ha_parab ha_diff ha_bd hb_diff hb_bd hF_diff hF_bd hpde hgrad_bd
  have hgrad_bd' : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t ∈ Icc (-1 : ℝ) 0,
      ‖gradient (fun y ↦ u y t) x‖ ≤ M₁' := fun x hx t ht ↦
    (hgrad_bd x hx t ht).trans (by dsimp only [M₁']; linarith)
  -- Dyadic radius `r m = (1 / 4) * (1 / 2) ^ m` keeps `closedBall x₀ (r m) ×ˢ [t₀ - r m ^ 2, t₀]`
  -- strictly inside `ball 0 1 ×ˢ Icc (-1) 0` for any `(x₀, t₀) ∈ closedBall 0 (1/2) ×ˢ [-1/4, 0]`.
  let r_dy : ℕ → ℝ := fun m ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m
  have hr_pos : ∀ m, 0 < r_dy m := fun m ↦ by dsimp only [r_dy]; positivity
  have hr_le : ∀ m, r_dy m ≤ 1 / 4 := fun m ↦ by
    dsimp only [r_dy]
    have h1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hr_succ : ∀ m, r_dy (m + 1) = r_dy m / 2 := fun m ↦ by
    dsimp only [r_dy]; rw [pow_succ]; ring
  have hdyadic : ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ),
      x₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) → t₀ ∈ Icc (-1 / 4 : ℝ) 0 →
      ∀ m : ℕ, ∃ q_m : EuclideanSpace ℝ (Fin n),
        ∀ x ∈ closedBall x₀ (r_dy m), ∀ t ∈ Icc (t₀ - r_dy m ^ 2) t₀,
          ‖gradient (fun y ↦ u y t) x - q_m‖ ≤ A_hold * r_dy m ^ γ := by
    intro x₀ t₀ hx₀ ht₀ m
    have hx₀_norm : ‖x₀‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hx₀
    have hball_in : ∀ k, closedBall x₀ (r_dy k) ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      fun k x hx ↦ by
        have hdx : ‖x - x₀‖ ≤ r_dy k := by simpa [mem_closedBall, dist_eq_norm] using hx
        have htri := norm_add_le (x - x₀) x₀
        rw [sub_add_cancel] at htri
        rw [mem_ball, dist_zero_right]
        linarith [hr_le k]
    have hIcc_in : ∀ k, Icc (t₀ - r_dy k ^ 2) t₀ ⊆ Icc (-1 : ℝ) 0 := fun k t ht ↦ by
      have hsq : r_dy k ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (hr_pos k).le (hr_le k) 2
      exact ⟨by linarith [ht₀.1, ht.1], ht.2.trans ht₀.2⟩
    have hIoo_in : ∀ k, Ioo (t₀ - r_dy k ^ 2) t₀ ⊆ Ioo (-1 : ℝ) 0 := fun k t ht ↦ by
      have hsq : r_dy k ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (hr_pos k).le (hr_le k) 2
      exact ⟨by linarith [ht₀.1, ht.1], ht.2.trans_le ht₀.2⟩
    induction m with
    | zero =>
      refine ⟨0, fun x hx t ht ↦ ?_⟩
      rw [sub_zero]
      have h14_le : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ γ := by
        have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 4)
          (by norm_num : (1 / 4 : ℝ) ≤ 1) hγ_lt1.le
        simpa using h
      have hA_ge : 4 * M₁' ≤ A_hold := le_max_left _ _
      calc ‖gradient (fun y ↦ u y t) x‖
          ≤ M₁' := hgrad_bd' x (hball_in 0 hx) t (hIcc_in 0 ht)
        _ = (4 * M₁') * (1 / 4 : ℝ) := by ring
        _ ≤ A_hold * (1 / 4 : ℝ) ^ γ :=
            mul_le_mul hA_ge h14_le (by norm_num) hA_pos.le
        _ = A_hold * r_dy 0 ^ γ := by simp [r_dy]
    | succ m ih =>
      obtain ⟨q_m, hq_m⟩ := ih
      let R_m : ℝ := A_hold * r_dy m ^ γ
      have hRm_pos : 0 < R_m := mul_pos hA_pos (Real.rpow_pos_of_pos (hr_pos m) γ)
      have hR_succ : A_hold * r_dy (m + 1) ^ γ = (1 / 2 : ℝ) ^ γ * R_m := by
        rw [hr_succ m, div_eq_mul_inv, mul_comm (r_dy m),
          Real.mul_rpow (by norm_num) (hr_pos m).le, ← one_div]
        dsimp only [R_m]; ring
      by_cases hbig : 2 * M₁' ≤ R_m
      · refine ⟨0, fun x hx t ht ↦ ?_⟩
        rw [sub_zero, hR_succ]
        calc ‖gradient (fun y ↦ u y t) x‖
            ≤ M₁' := hgrad_bd' x (hball_in (m + 1) hx) t (hIcc_in (m + 1) ht)
          _ = (1 / 2 : ℝ) * (2 * M₁') := by ring
          _ ≤ (1 / 2 : ℝ) ^ γ * R_m :=
              mul_le_mul hhalf_ge hbig (by positivity) (by positivity)
      · have hRm_le : R_m ≤ 2 * M₁' := le_of_not_ge hbig
        have hC7_le : C_7 * r_dy m ≤ R_m := by
          have hr_le_rpow : r_dy m ≤ r_dy m ^ γ := by
            have h := Real.rpow_le_rpow_of_exponent_ge (hr_pos m)
              ((hr_le m).trans (by norm_num)) hγ_lt1.le
            simpa using h
          exact mul_le_mul (le_max_right _ _) hr_le_rpow (hr_pos m).le hA_pos.le
        obtain ⟨q_new, hq_new⟩ := hstep (hr_pos m) hC7_le hRm_le
          (fun z hz ↦ hu_cd z ⟨hball_in m (ball_subset_closedBall hz.1), hIcc_in m hz.2⟩)
          (fun x hx t ht ↦ ha_parab x (hball_in m (ball_subset_closedBall hx)) t (hIoo_in m ht))
          (fun x hx t ht i j ↦
            ha_diff x (hball_in m (ball_subset_closedBall hx)) t (hIoo_in m ht) i j)
          (fun x hx t ht i j ↦
            ha_bd x (hball_in m (ball_subset_closedBall hx)) t (hIoo_in m ht) i j)
          (fun x hx t ht ↦
            hb_diff x (hball_in m (ball_subset_closedBall hx)) t (hIoo_in m ht))
          (fun x hx t ht ↦
            hb_bd x (hball_in m (ball_subset_closedBall hx)) t (hIoo_in m ht))
          (fun x hx t ht ↦
            hF_diff x (hball_in m (ball_subset_closedBall hx)) t (hIoo_in m ht))
          (fun x hx t ht ↦
            hF_bd x (hball_in m (ball_subset_closedBall hx)) t (hIoo_in m ht))
          (fun x hx t ht ↦
            hpde x (hball_in m (ball_subset_closedBall hx)) t (hIoo_in m ht))
          (fun x hx t ht ↦
            hgrad_bd' x (hball_in m (ball_subset_closedBall hx)) t (hIcc_in m ht))
          (fun x hx t ht ↦ hq_m x (ball_subset_closedBall hx) t ht)
        refine ⟨q_new, fun x hx t ht ↦ ?_⟩
        rw [hr_succ m] at hx ht
        have hsq4 : (r_dy m / 2) ^ 2 = r_dy m ^ 2 / 4 := by ring
        rw [hsq4] at ht
        rw [hR_succ]
        exact (hq_new x hx t ht).trans (mul_le_mul_of_nonneg_right hhalf_pow hRm_pos.le)
  -- Pairwise parabolic Hölder bound: first handle `z₁.2 ≤ z₂.2`, then symmetrize.
  have hpair : ∀ z₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Icc (-1 / 4 : ℝ) 0,
      ∀ z₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Icc (-1 / 4 : ℝ) 0,
      z₁.2 ≤ z₂.2 →
      ‖gradient (fun y ↦ u y z₁.2) z₁.1 - gradient (fun y ↦ u y z₂.2) z₂.1‖ ≤
        C_γ * parabolicDist z₁ z₂ ^ γ := by
    intro z₁ hz₁ z₂ hz₂ htle
    set d : ℝ := parabolicDist z₁ z₂
    have hd_def : d = ‖z₁.1 - z₂.1‖ + Real.sqrt |z₁.2 - z₂.2| := parabolicDist_def z₁ z₂
    have hd_nn : 0 ≤ d := by rw [hd_def]; positivity
    have hball12 : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Icc (-1 / 4 : ℝ) 0,
        z.1 ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∧ z.2 ∈ Icc (-1 : ℝ) 0 := fun z hz ↦
      ⟨closedBall_subset_ball (by norm_num) hz.1, ⟨by linarith [hz.2.1], hz.2.2⟩⟩
    by_cases hd0 : d = 0
    · have hx_eq : z₁.1 = z₂.1 := by
        have h1 : ‖z₁.1 - z₂.1‖ ≤ 0 := by
          have : 0 ≤ Real.sqrt |z₁.2 - z₂.2| := Real.sqrt_nonneg _
          linarith [hd_def, hd0]
        exact sub_eq_zero.mp (norm_le_zero_iff.mp h1)
      have ht_eq : z₁.2 = z₂.2 := by
        have h1 : Real.sqrt |z₁.2 - z₂.2| ≤ 0 := by
          have : 0 ≤ ‖z₁.1 - z₂.1‖ := norm_nonneg _
          linarith [hd_def, hd0]
        have h2 : |z₁.2 - z₂.2| = 0 := by
          have hsq : Real.sqrt |z₁.2 - z₂.2| ^ 2 = 0 := by
            have := le_antisymm h1 (Real.sqrt_nonneg _); simp [this]
          rwa [Real.sq_sqrt (abs_nonneg _)] at hsq
        exact sub_eq_zero.mp (abs_eq_zero.mp h2)
      rw [hx_eq, ht_eq, sub_self, norm_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg hd_nn γ)
    · have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd0)
      by_cases hfar : 1 / 8 ≤ d
      · have h8d : 1 ≤ 8 * d := by linarith
        have h1_le : (1 : ℝ) ≤ (8 : ℝ) ^ γ * d ^ γ := by
          rw [← Real.mul_rpow (by norm_num) hd_nn]
          exact Real.one_le_rpow h8d hγ_pos.le
        have h1 := hgrad_bd' z₁.1 (hball12 z₁ hz₁).1 z₁.2 (hball12 z₁ hz₁).2
        have h2 := hgrad_bd' z₂.1 (hball12 z₂ hz₂).1 z₂.2 (hball12 z₂ hz₂).2
        have htri : ‖gradient (fun y ↦ u y z₁.2) z₁.1 - gradient (fun y ↦ u y z₂.2) z₂.1‖ ≤
            2 * M₁' := (norm_sub_le _ _).trans (by linarith)
        calc ‖gradient (fun y ↦ u y z₁.2) z₁.1 - gradient (fun y ↦ u y z₂.2) z₂.1‖
            ≤ 2 * M₁' * 1 := by linarith
          _ ≤ 2 * M₁' * ((8 : ℝ) ^ γ * d ^ γ) :=
              mul_le_mul_of_nonneg_left h1_le (by positivity)
          _ = (2 * M₁' * (8 : ℝ) ^ γ) * d ^ γ := by ring
          _ ≤ C_γ * d ^ γ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hd_nn γ)
      · have hd_lt : d < 1 / 8 := lt_of_not_ge hfar
        classical
        have hex : ∃ k : ℕ, r_dy k ≤ d := by
          obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 4 * d)
            (by norm_num : (1 / 2 : ℝ) < 1)
          exact ⟨k, by dsimp only [r_dy]; linarith⟩
        let k : ℕ := Nat.find hex
        have hk_le : r_dy k ≤ d := Nat.find_spec hex
        have hk_ne0 : k ≠ 0 := by
          intro h0
          have : (1 / 4 : ℝ) ≤ d := by simpa [h0, r_dy] using hk_le
          linarith
        obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne0
        have hm_gt : d < r_dy m := lt_of_not_ge (Nat.find_min hex (by omega))
        have hrm_le_2d : r_dy m ≤ 2 * d := by
          have hle : r_dy m / 2 ≤ d := by
            rw [← hr_succ m, show m + 1 = k from hm_eq.symm]; exact hk_le
          linarith only [hle]
        have hrm_rpow : r_dy m ^ γ ≤ 2 * d ^ γ := by
          have h2_le : (2 : ℝ) ^ γ ≤ 2 := by
            have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hγ_lt1.le
            simpa using h
          calc r_dy m ^ γ ≤ (2 * d) ^ γ := Real.rpow_le_rpow (hr_pos m).le hrm_le_2d hγ_pos.le
            _ = (2 : ℝ) ^ γ * d ^ γ := Real.mul_rpow (by norm_num) hd_nn
            _ ≤ 2 * d ^ γ := mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hd_nn γ)
        have hz1_x : z₁.1 ∈ closedBall z₂.1 (r_dy m) := by
          rw [mem_closedBall, dist_eq_norm]
          have : 0 ≤ Real.sqrt |z₁.2 - z₂.2| := Real.sqrt_nonneg _
          linarith [hd_def, hm_gt]
        have hz1_t : z₁.2 ∈ Icc (z₂.2 - r_dy m ^ 2) z₂.2 := by
          refine ⟨?_, htle⟩
          have hsq_le : Real.sqrt |z₁.2 - z₂.2| ≤ r_dy m := by
            have : 0 ≤ ‖z₁.1 - z₂.1‖ := norm_nonneg _
            linarith [hd_def, hm_gt]
          have habs : |z₁.2 - z₂.2| ≤ r_dy m ^ 2 := by
            have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_le 2
            rwa [Real.sq_sqrt (abs_nonneg _)] at hsq
          rw [abs_of_nonpos (sub_nonpos.mpr htle)] at habs
          linarith
        have hz2_x : z₂.1 ∈ closedBall z₂.1 (r_dy m) := mem_closedBall_self (hr_pos m).le
        have hz2_t : z₂.2 ∈ Icc (z₂.2 - r_dy m ^ 2) z₂.2 :=
          ⟨by nlinarith [sq_nonneg (r_dy m)], le_rfl⟩
        obtain ⟨q_m, hq_m⟩ := hdyadic z₂.1 z₂.2 hz₂.1 hz₂.2 m
        have h1 := hq_m z₁.1 hz1_x z₁.2 hz1_t
        have h2 := hq_m z₂.1 hz2_x z₂.2 hz2_t
        have htri : ‖gradient (fun y ↦ u y z₁.2) z₁.1 - gradient (fun y ↦ u y z₂.2) z₂.1‖ ≤
            2 * (A_hold * r_dy m ^ γ) := by
          have hsub : gradient (fun y ↦ u y z₁.2) z₁.1 - gradient (fun y ↦ u y z₂.2) z₂.1 =
              (gradient (fun y ↦ u y z₁.2) z₁.1 - q_m) -
                (gradient (fun y ↦ u y z₂.2) z₂.1 - q_m) := by abel
          rw [hsub]
          exact (norm_sub_le _ _).trans (by linarith)
        calc ‖gradient (fun y ↦ u y z₁.2) z₁.1 - gradient (fun y ↦ u y z₂.2) z₂.1‖
            ≤ 2 * A_hold * r_dy m ^ γ := by linarith
          _ ≤ 2 * A_hold * (2 * d ^ γ) := mul_le_mul_of_nonneg_left hrm_rpow (by positivity)
          _ = (4 * A_hold) * d ^ γ := by ring
          _ ≤ C_γ * d ^ γ :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hd_nn γ)
  intro z₁ hz₁ z₂ hz₂
  by_cases htle : z₁.2 ≤ z₂.2
  · exact hpair z₁ hz₁ z₂ hz₂ htle
  · rw [norm_sub_rev]
    have hsymm : parabolicDist z₂ z₁ = parabolicDist z₁ z₂ := by
      rw [parabolicDist_def, parabolicDist_def, norm_sub_rev, abs_sub_comm]
    rw [← hsymm]
    exact hpair z₂ hz₂ z₁ hz₁ (le_of_not_ge htle)

end InteriorGradHolder

end TauCeti.PDE

end
