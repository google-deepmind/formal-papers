module

public import PaperLib.Dynamics.Meromorphic.LogarithmicTract
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Logarithmic-Tract Child Disk Packing and Local Bi-Lipschitz Exponential Transfer

This module develops the geometric ingredients connecting logarithmic-tract coordinates (`G` on a
right half-plane `{w : ℂ | a < w.re}` with disjoint `2πi`-translates and two-sided growth bounds)
to planar Hausdorff-dimension lower bounds:

1. **Local bi-Lipschitz transfer under `z ↦ z_ref + Complex.exp z`**: on every closed ball
   `Metric.closedBall c (1 / 8)`, `Complex.exp` is explicitly bi-Lipschitz (injective with
   linear upper and lower distortion bounds derived via `Real.exp_one_lt_d9` and the complex mean
   value theorem), yielding `Dynamics.dimH_le_dimH_image_add_exp`:
   `dimH E ≤ dimH ((fun ζ ↦ z_ref + Complex.exp ζ) '' E)` for every `E : Set ℂ`.
2. **Concentric Koebe bounds and bi-Lipschitz estimates**: uniform `4 / 27` to `12` derivative
   distortion on `Metric.ball s (s / 4) ⊆ Metric.ball s (s / 2)` for injective analytic maps,
   inner/outer ball inclusions, interior buffer disks for `closedBall s (s / 8)`, and explicit
   two-sided bi-Lipschitz bounds `(4 / 75) * ‖deriv F s‖ * ‖z₂ - z₁‖ ≤ ‖F z₂ - F z₁‖ ≤
   12 * ‖deriv F s‖ * ‖z₂ - z₁‖` on `closedBall s (s / 8)`.
3. **Logarithmic-tract child-disk packing (`Dynamics.exists_child_disks_of_logarithmicTract`)**:
   given `G` analytic on `{w : ℂ | a < w.re}` with disjoint `2πi`-translates, finite-order
   logarithmic lower bound `log (w.re / C) / A ≤ (G w).re`, Koebe `4(π + 1) / (w.re - a)`
   derivative bound, and real-ray upper bound, every sufficiently large scale `s ≥ s₀` produces a
   finite family of child pairs `(s', k)` whose branches `w ↦ G w + k * 2πi` map
   `Metric.ball (s' : ℂ) (s' / 2)` into `Metric.ball (s : ℂ) (s / 8)` with pairwise disjoint
   images, cardinality at least `c_card * s ^ 2`, scale growth `2 * s ≤ s'`, and uniform normalized
   derivative bounds `c_min ≤ s' * ‖deriv G s'‖ ≤ 8 * (Real.pi + 1)`.

## Main declarations

* `Dynamics.biLipschitzOn_add_exp_closedBall`
* `Dynamics.dimH_le_dimH_image_add_exp`
* `Dynamics.koebe_quarter_concentric_bounds`
* `Dynamics.exists_child_disks_of_logarithmicTract`

## References

* Volker Mayer, Mariusz Urbański, *The exact value of Hausdorff dimension of escaping sets of
  class $\mathcal{B}$ meromorphic functions*, arXiv:2103.02254 (2021) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Filter Metric Real Set Topology
open scoped ENNReal NNReal

/-! ### Section 1: Local Bi-Lipschitz Transfer under `z ↦ z_ref + exp z` -/

section ExpBiLipschitz

private lemma exp_norm_le_three_halves_on_ball {w : ℂ}
    (hw : w ∈ Metric.closedBall (0 : ℂ) (1 / 4)) :
    ‖Complex.exp w‖ ≤ (3 / 2 : ℝ) := by
  have hwn : ‖w‖ ≤ (1 / 4 : ℝ) := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  have hre : w.re ≤ 1 / 4 := (le_abs_self w.re).trans ((Complex.abs_re_le_norm w).trans hwn)
  rw [Complex.norm_exp]
  have hlt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hpow : Real.exp (1 / 4 : ℝ) ^ 4 < (3 / 2 : ℝ) ^ 4 := by
    rw [← exp_natCast_mul]
    norm_num
    exact hlt3.trans (by norm_num)
  have h14 : Real.exp (1 / 4 : ℝ) < 3 / 2 := by
    by_contra hge
    exact hpow.not_ge (pow_le_pow_left₀ (by norm_num) (not_lt.mp hge) 4)
  exact (Real.exp_le_exp.mpr hre).trans h14.le

private lemma norm_exp_sub_one_bounds {u : ℂ} (hu : ‖u‖ ≤ 1 / 4) :
    (1 / 2 : ℝ) * ‖u‖ ≤ ‖Complex.exp u - 1‖ ∧ ‖Complex.exp u - 1‖ ≤ (3 / 2 : ℝ) * ‖u‖ := by
  have hball_u : u ∈ Metric.closedBall (0 : ℂ) (1 / 4) := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hu
  have hup_deriv : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 4),
      ‖deriv Complex.exp z‖ ≤ (3 / 2 : ℝ) := fun z hz ↦ by
    rw [Complex.deriv_exp]
    exact exp_norm_le_three_halves_on_ball hz
  have hup := (convex_closedBall (0 : ℂ) (1 / 4)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ Complex.differentiableAt_exp) hup_deriv
    (mem_closedBall_self (by norm_num)) hball_u
  simp only [Complex.exp_zero, sub_zero] at hup
  have hsub_ball : ∀ z ∈ Metric.closedBall (0 : ℂ) ‖u‖,
      z ∈ Metric.closedBall (0 : ℂ) (1 / 4) := fun z hz ↦
    closedBall_subset_closedBall hu hz
  have hdiff_sub : ∀ z ∈ Metric.closedBall (0 : ℂ) ‖u‖,
      ‖deriv (fun w : ℂ ↦ Complex.exp w - w) z‖ ≤ (3 / 8 : ℝ) := by
    intro z hz
    have hd : deriv (fun w : ℂ ↦ Complex.exp w - w) z = Complex.exp z - 1 :=
      ((Complex.hasDerivAt_exp z).sub (hasDerivAt_id z)).deriv
    rw [hd]
    have hzm := (convex_closedBall (0 : ℂ) (1 / 4)).norm_image_sub_le_of_norm_deriv_le
      (fun w _ ↦ Complex.differentiableAt_exp) hup_deriv
      (mem_closedBall_self (by norm_num)) (hsub_ball z hz)
    simp only [Complex.exp_zero, sub_zero] at hzm
    have hzn : ‖z‖ ≤ 1 / 4 :=
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz : ‖z‖ ≤ ‖u‖).trans hu
    linarith
  have hlow := (convex_closedBall (0 : ℂ) ‖u‖).norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ Complex.differentiableAt_exp.sub differentiableAt_id)
    hdiff_sub (mem_closedBall_self (norm_nonneg u))
    (by simpa [Metric.mem_closedBall, dist_eq_norm] using le_rfl)
  have hlow_rw : ‖Complex.exp u - u - 1‖ ≤ (3 / 8 : ℝ) * ‖u‖ := by
    simpa [Pi.sub_apply, id_eq, Complex.exp_zero, sub_zero] using hlow
  have htri : ‖u‖ - ‖Complex.exp u - 1‖ ≤ ‖Complex.exp u - u - 1‖ := by
    calc ‖u‖ - ‖Complex.exp u - 1‖ ≤ ‖u - (Complex.exp u - 1)‖ := norm_sub_norm_le _ _
      _ = ‖Complex.exp u - 1 - u‖ := norm_sub_rev _ _
      _ = ‖Complex.exp u - u - 1‖ := by rw [sub_right_comm]
  exact ⟨by linarith, hup⟩

/-- On every closed ball `Metric.closedBall c (1 / 8)`, the exponential chart
`ζ ↦ z_ref + Complex.exp ζ` is bi-Lipschitz (both `AntilipschitzWith` on the subtype and
`LipschitzOnWith`). -/
theorem biLipschitzOn_add_exp_closedBall (z_ref c : ℂ) :
    ∃ (K_lo K_hi : NNReal), 0 < K_lo ∧
      AntilipschitzWith K_lo
        (Set.domRestrict (Metric.closedBall c (1 / 8)) (fun ζ : ℂ ↦ z_ref + Complex.exp ζ)) ∧
      LipschitzOnWith K_hi (fun ζ : ℂ ↦ z_ref + Complex.exp ζ)
        (Metric.closedBall c (1 / 8)) := by
  let L_lo : ℝ := (1 / 2 : ℝ) * Real.exp (c.re - 1 / 8)
  let L_hi : ℝ := (3 / 2 : ℝ) * Real.exp (c.re + 1 / 8)
  have hL_lo_pos : 0 < L_lo := by positivity
  have hL_hi_pos : 0 < L_hi := by positivity
  let K_lo : NNReal := ⟨L_lo⁻¹, (inv_pos.mpr hL_lo_pos).le⟩
  let K_hi : NNReal := ⟨L_hi, hL_hi_pos.le⟩
  have hK_lo_coe : (K_lo : ℝ≥0∞) = ENNReal.ofReal L_lo⁻¹ := by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  have hK_hi_coe : (K_hi : ℝ≥0∞) = ENNReal.ofReal L_hi := by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  refine ⟨K_lo, K_hi, inv_pos.mpr hL_lo_pos, ?_, ?_⟩
  · intro x y
    have hxn : ‖(x : ℂ) - c‖ ≤ 1 / 8 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using x.property
    have hyn : ‖(y : ℂ) - c‖ ≤ 1 / 8 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using y.property
    have hxy_le : ‖(x : ℂ) - (y : ℂ)‖ ≤ 1 / 4 := by
      have h := norm_add_le ((x : ℂ) - c) (c - (y : ℂ))
      rw [show (x : ℂ) - c + (c - (y : ℂ)) = (x : ℂ) - (y : ℂ) by ring,
        norm_sub_rev c (y : ℂ)] at h
      linarith
    have hy_re : c.re - 1 / 8 ≤ (y : ℂ).re := by
      have h1 := (Complex.abs_re_le_norm ((y : ℂ) - c)).trans hyn
      rw [Complex.sub_re] at h1
      linarith [(abs_le.mp h1).1]
    have hdiff_eq : (z_ref + Complex.exp (x : ℂ)) - (z_ref + Complex.exp (y : ℂ)) =
        Complex.exp (y : ℂ) * (Complex.exp ((x : ℂ) - (y : ℂ)) - 1) := by
      rw [add_sub_add_left_eq_sub, mul_sub, mul_one, ← Complex.exp_add, add_sub_cancel]
    have hlow := (norm_exp_sub_one_bounds hxy_le).1
    have hexp_ge : Real.exp (c.re - 1 / 8) ≤ ‖Complex.exp (y : ℂ)‖ := by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr hy_re
    have hdist : L_lo * ‖(x : ℂ) - (y : ℂ)‖ ≤
        ‖(z_ref + Complex.exp (x : ℂ)) - (z_ref + Complex.exp (y : ℂ))‖ := by
      rw [hdiff_eq, norm_mul]
      calc L_lo * ‖(x : ℂ) - (y : ℂ)‖
          = Real.exp (c.re - 1 / 8) * ((1 / 2 : ℝ) * ‖(x : ℂ) - (y : ℂ)‖) := by
            dsimp [L_lo]; ring
        _ ≤ ‖Complex.exp (y : ℂ)‖ * ‖Complex.exp ((x : ℂ) - (y : ℂ)) - 1‖ :=
            mul_le_mul hexp_ge hlow (by positivity) (norm_nonneg _)
    change edist (x : ℂ) (y : ℂ) ≤ (K_lo : ℝ≥0∞) *
      edist (z_ref + Complex.exp (x : ℂ)) (z_ref + Complex.exp (y : ℂ))
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, hK_lo_coe,
      ← ENNReal.ofReal_mul (inv_pos.mpr hL_lo_pos).le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖(x : ℂ) - (y : ℂ)‖
        = L_lo⁻¹ * (L_lo * ‖(x : ℂ) - (y : ℂ)‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hL_lo_pos.ne', one_mul]
      _ ≤ L_lo⁻¹ * ‖(z_ref + Complex.exp (x : ℂ)) - (z_ref + Complex.exp (y : ℂ))‖ :=
          mul_le_mul_of_nonneg_left hdist (inv_pos.mpr hL_lo_pos).le
  · intro x hx y hy
    have hxn : ‖x - c‖ ≤ 1 / 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hyn : ‖y - c‖ ≤ 1 / 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have hxy_le : ‖x - y‖ ≤ 1 / 4 := by
      have h := norm_add_le (x - c) (c - y)
      rw [show x - c + (c - y) = x - y by ring, norm_sub_rev c y] at h
      linarith
    have hy_re : y.re ≤ c.re + 1 / 8 := by
      have h1 := (Complex.abs_re_le_norm (y - c)).trans hyn
      rw [Complex.sub_re] at h1
      linarith [(abs_le.mp h1).2]
    have hdiff_eq : (z_ref + Complex.exp x) - (z_ref + Complex.exp y) =
        Complex.exp y * (Complex.exp (x - y) - 1) := by
      rw [add_sub_add_left_eq_sub, mul_sub, mul_one, ← Complex.exp_add, add_sub_cancel]
    have hup := (norm_exp_sub_one_bounds hxy_le).2
    have hexp_le : ‖Complex.exp y‖ ≤ Real.exp (c.re + 1 / 8) := by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr hy_re
    have hdist : ‖(z_ref + Complex.exp x) - (z_ref + Complex.exp y)‖ ≤ L_hi * ‖x - y‖ := by
      rw [hdiff_eq, norm_mul]
      calc ‖Complex.exp y‖ * ‖Complex.exp (x - y) - 1‖
          ≤ Real.exp (c.re + 1 / 8) * ((3 / 2 : ℝ) * ‖x - y‖) :=
            mul_le_mul hexp_le hup (norm_nonneg _) (Real.exp_pos _).le
        _ = L_hi * ‖x - y‖ := by dsimp [L_hi]; ring
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, hK_hi_coe,
      ← ENNReal.ofReal_mul hL_hi_pos.le]
    exact ENNReal.ofReal_le_ofReal hdist

/-- The shifted exponential map `ζ ↦ z_ref + Complex.exp ζ` cannot lower Hausdorff dimension:
for every `E : Set ℂ`, `dimH E ≤ dimH ((fun ζ ↦ z_ref + Complex.exp ζ) '' E)`. -/
theorem dimH_le_dimH_image_add_exp (z_ref : ℂ) (E : Set ℂ) :
    dimH E ≤ dimH ((fun ζ : ℂ ↦ z_ref + Complex.exp ζ) '' E) := by
  let c_grid : ℤ × ℤ → ℂ := fun q ↦ ((q.1 : ℝ) / 8 : ℂ) + ((q.2 : ℝ) / 8 : ℂ) * Complex.I
  let B_grid : ℤ × ℤ → Set ℂ := fun q ↦ Metric.closedBall (c_grid q) (1 / 8)
  have hcov : E = ⋃ q : ℤ × ℤ, E ∩ B_grid q := by
    ext z; simp only [mem_iUnion, mem_inter_iff]
    refine ⟨fun hz ↦ ?_, fun ⟨_, hz, _⟩ ↦ hz⟩
    let q : ℤ × ℤ := (round (8 * z.re), round (8 * z.im))
    refine ⟨q, hz, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hre : |z.re - (q.1 : ℝ) / 8| ≤ 1 / 16 := by
      have h := abs_sub_round (8 * z.re)
      rw [show z.re - (q.1 : ℝ) / 8 = (8 * z.re - (q.1 : ℝ)) / 8 by ring, abs_div]
      norm_num at *
      linarith
    have him : |z.im - (q.2 : ℝ) / 8| ≤ 1 / 16 := by
      have h := abs_sub_round (8 * z.im)
      rw [show z.im - (q.2 : ℝ) / 8 = (8 * z.im - (q.2 : ℝ)) / 8 by ring, abs_div]
      norm_num at *
      linarith
    have hnsq : ‖z - c_grid q‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre_sub : (z - c_grid q).re = z.re - (q.1 : ℝ) / 8 := by simp [c_grid]
      have him_sub : (z - c_grid q).im = z.im - (q.2 : ℝ) / 8 := by simp [c_grid]
      rw [hre_sub, him_sub]
      have h1 : (z.re - (q.1 : ℝ) / 8) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 :=
        sq_le_sq.mpr (by rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)])
      have h2 : (z.im - (q.2 : ℝ) / 8) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 :=
        sq_le_sq.mpr (by rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)])
      linarith
    nlinarith [norm_nonneg (z - c_grid q)]
  rw [hcov, dimH_iUnion]
  refine iSup_le fun q ↦ ?_
  obtain ⟨K_lo, _, _, hanti, _⟩ := biLipschitzOn_add_exp_closedBall z_ref (c_grid q)
  have hanti_sub :
      AntilipschitzWith K_lo (fun x : ↥(E ∩ B_grid q) ↦ z_ref + Complex.exp (x : ℂ)) :=
    fun x y ↦ hanti ⟨x.val, x.property.2⟩ ⟨y.val, y.property.2⟩
  have hval_im : (Subtype.val : ↥(E ∩ B_grid q) → ℂ) '' Set.univ = E ∩ B_grid q := by
    ext w; simp
  have hdim_piece : dimH (E ∩ B_grid q) ≤
      dimH ((fun ζ : ℂ ↦ z_ref + Complex.exp ζ) '' (E ∩ B_grid q)) := by
    calc dimH (E ∩ B_grid q)
        = dimH ((Subtype.val : ↥(E ∩ B_grid q) → ℂ) '' Set.univ) := by rw [hval_im]
      _ = dimH (Set.univ : Set ↥(E ∩ B_grid q)) := isometry_subtypeVal.dimH_image Set.univ
      _ ≤ dimH ((fun x : ↥(E ∩ B_grid q) ↦ z_ref + Complex.exp (x : ℂ)) '' Set.univ) :=
          hanti_sub.le_dimH_image Set.univ
      _ = dimH ((fun ζ : ℂ ↦ z_ref + Complex.exp ζ) '' (E ∩ B_grid q)) := by
          congr 1; ext w; simp
  exact hdim_piece.trans (dimH_mono (image_mono (subset_iUnion (fun r ↦ E ∩ B_grid r) q)))

end ExpBiLipschitz

/-! ### Section 2: Concentric Koebe Distortion, Buffer Balls, and Bi-Lipschitz Bounds -/

section ConcentricKoebe

/-- For any map `F : ℂ → ℂ` analytic and injective on `Metric.ball s (s / 2)` (`0 < s`):
1. Uniform derivative distortion `4 / 27` to `12` holds on `Metric.ball s (s / 4)`.
2. `F '' Metric.ball s (s / 8)` contains `Metric.ball (F s) (‖deriv F s‖ * s / 32)`.
3. Every point `w ∈ Metric.closedBall s (s / 8)` satisfies
   `‖F w - F s‖ ≤ (3 / 2) * ‖deriv F s‖ * s`.
4. Every point `z ∈ Metric.closedBall s (s / 8)` satisfies
   `Metric.ball (F z) (‖deriv F s‖ * s / 216) ⊆ F '' Metric.ball s (s / 4)`.
5. `F` is explicitly bi-Lipschitz on `Metric.closedBall s (s / 8)` with constants
   `(4 / 75) * ‖deriv F s‖` and `12 * ‖deriv F s‖`. -/
theorem koebe_quarter_concentric_bounds {F : ℂ → ℂ} {s : ℝ} (hs : 0 < s)
    (hF_diff : DifferentiableOn ℂ F (Metric.ball (s : ℂ) (s / 2)))
    (hF_inj : InjOn F (Metric.ball (s : ℂ) (s / 2))) :
    (∀ w ∈ Metric.ball (s : ℂ) (s / 4),
      (4 / 27 : ℝ) * ‖deriv F (s : ℂ)‖ ≤ ‖deriv F w‖ ∧
        ‖deriv F w‖ ≤ 12 * ‖deriv F (s : ℂ)‖) ∧
    (Metric.ball (F (s : ℂ)) (‖deriv F (s : ℂ)‖ * s / 32) ⊆
      F '' Metric.ball (s : ℂ) (s / 8)) ∧
    (∀ w ∈ Metric.closedBall (s : ℂ) (s / 8),
      ‖F w - F (s : ℂ)‖ ≤ (3 / 2 : ℝ) * ‖deriv F (s : ℂ)‖ * s) ∧
    (∀ z ∈ Metric.closedBall (s : ℂ) (s / 8),
      Metric.ball (F z) (‖deriv F (s : ℂ)‖ * s / 216) ⊆
        F '' Metric.ball (s : ℂ) (s / 4)) ∧
    (∀ z₁ ∈ Metric.closedBall (s : ℂ) (s / 8), ∀ z₂ ∈ Metric.closedBall (s : ℂ) (s / 8),
      (4 / 75 : ℝ) * ‖deriv F (s : ℂ)‖ * ‖z₂ - z₁‖ ≤ ‖F z₂ - F z₁‖ ∧
        ‖F z₂ - F z₁‖ ≤ 12 * ‖deriv F (s : ℂ)‖ * ‖z₂ - z₁‖) := by
  have hdist : ∀ w ∈ Metric.ball (s : ℂ) (s / 4),
      (4 / 27 : ℝ) * ‖deriv F (s : ℂ)‖ ≤ ‖deriv F w‖ ∧
        ‖deriv F w‖ ≤ 12 * ‖deriv F (s : ℂ)‖ := by
    intro w hw
    have hb := norm_deriv_bounds_on_concentric_ball_of_injOn (r := s / 4) (R := s / 2)
      (by positivity) (by linarith) hF_diff hF_inj hw
    have hdiv : (s / 4) / (s / 2) = (1 / 2 : ℝ) := by field_simp [hs.ne']; ring
    rw [hdiv] at hb
    norm_num at hb
    exact hb
  have hcb_diff : ∀ w ∈ Metric.closedBall (s : ℂ) (s / 8), DifferentiableAt ℂ F w := fun w hw ↦
    hF_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.closedBall_subset_ball (by linarith) hw))
  have hcb_lip : ∀ z₁ ∈ Metric.closedBall (s : ℂ) (s / 8),
      ∀ z₂ ∈ Metric.closedBall (s : ℂ) (s / 8),
        ‖F z₂ - F z₁‖ ≤ 12 * ‖deriv F (s : ℂ)‖ * ‖z₂ - z₁‖ := fun z₁ hz₁ z₂ hz₂ ↦
    (convex_closedBall (s : ℂ) (s / 8)).norm_image_sub_le_of_norm_deriv_le
      hcb_diff (fun z hz ↦ (hdist z (Metric.closedBall_subset_ball (by linarith) hz)).2) hz₁ hz₂
  refine ⟨hdist, ?_, ?_, ?_, ?_⟩
  · have h8_sub : Metric.ball (s : ℂ) (s / 8) ⊆ Metric.ball (s : ℂ) (s / 2) :=
      Metric.ball_subset_ball (by linarith)
    have hq := ball_subset_image_ball_of_injOn (R := s / 8) (by positivity)
      (hF_diff.mono h8_sub) (hF_inj.mono h8_sub)
    refine (Metric.ball_subset_ball ?_).trans hq
    linarith
  · intro w hw
    have hle := hcb_lip (s : ℂ) (mem_closedBall_self (by positivity)) w hw
    have hwn : ‖w - (s : ℂ)‖ ≤ s / 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    calc ‖F w - F (s : ℂ)‖ ≤ 12 * ‖deriv F (s : ℂ)‖ * ‖w - (s : ℂ)‖ := hle
      _ ≤ 12 * ‖deriv F (s : ℂ)‖ * (s / 8) :=
          mul_le_mul_of_nonneg_left hwn (by positivity)
      _ = (3 / 2 : ℝ) * ‖deriv F (s : ℂ)‖ * s := by ring
  · intro z hz
    have hzs : ‖z - (s : ℂ)‖ ≤ s / 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hzb_sub : Metric.ball z (s / 8) ⊆ Metric.ball (s : ℂ) (s / 4) := fun w hw ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
      have htri := norm_add_le (w - z) (z - (s : ℂ))
      rw [sub_add_sub_cancel] at htri
      linarith
    have hzb_sub2 : Metric.ball z (s / 8) ⊆ Metric.ball (s : ℂ) (s / 2) :=
      hzb_sub.trans (Metric.ball_subset_ball (by linarith))
    have hq := ball_subset_image_ball_of_injOn (R := s / 8) (by positivity)
      (hF_diff.mono hzb_sub2) (hF_inj.mono hzb_sub2)
    have hz_in : z ∈ Metric.ball (s : ℂ) (s / 4) := Metric.closedBall_subset_ball (by linarith) hz
    have hlow_z : (4 / 27 : ℝ) * ‖deriv F (s : ℂ)‖ ≤ ‖deriv F z‖ := (hdist z hz_in).1
    have hrad : ‖deriv F (s : ℂ)‖ * s / 216 ≤ (s / 8) * ‖deriv F z‖ / 4 := by
      calc ‖deriv F (s : ℂ)‖ * s / 216
          = (s / 8) * ((4 / 27 : ℝ) * ‖deriv F (s : ℂ)‖) / 4 := by ring
        _ ≤ (s / 8) * ‖deriv F z‖ / 4 := by gcongr
    exact (Metric.ball_subset_ball hrad).trans (hq.trans (Set.image_mono hzb_sub))
  · intro z₁ hz₁ z₂ hz₂
    refine ⟨?_, hcb_lip z₁ hz₁ z₂ hz₂⟩
    let R : ℝ := 3 * s / 8
    have hR_pos : 0 < R := by dsimp [R]; positivity
    have hz₁_s : ‖z₁ - (s : ℂ)‖ ≤ s / 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz₁
    have hz₂_s : ‖z₂ - (s : ℂ)‖ ≤ s / 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz₂
    have hsub : Metric.ball z₁ R ⊆ Metric.ball (s : ℂ) (s / 2) := fun w hw ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
      have htri := norm_add_le (w - z₁) (z₁ - (s : ℂ))
      rw [sub_add_sub_cancel] at htri
      dsimp [R] at hw
      linarith
    have hz₂_ball : z₂ ∈ Metric.ball z₁ R := by
      rw [Metric.mem_ball, dist_eq_norm]
      have htri := norm_add_le (z₂ - (s : ℂ)) ((s : ℂ) - z₁)
      rw [show z₂ - (s : ℂ) + ((s : ℂ) - z₁) = z₂ - z₁ by ring,
        norm_sub_rev (s : ℂ) z₁] at htri
      dsimp [R]
      linarith
    have hk := (norm_sub_bounds_on_ball_of_injOn hR_pos (hF_diff.mono hsub) (hF_inj.mono hsub)
      hz₂_ball).1
    have hρ_le : ‖z₂ - z₁‖ / R ≤ 2 / 3 := by
      have h1 : ‖z₂ - z₁‖ ≤ s / 4 := by
        have htri := norm_add_le (z₂ - (s : ℂ)) ((s : ℂ) - z₁)
        rw [show z₂ - (s : ℂ) + ((s : ℂ) - z₁) = z₂ - z₁ by ring,
          norm_sub_rev (s : ℂ) z₁] at htri
        linarith
      rw [div_le_iff₀ hR_pos]
      dsimp [R]; linarith
    have hden_le : (1 + ‖z₂ - z₁‖ / R) ^ 2 ≤ (5 / 3 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hlow_z₁ : (4 / 27 : ℝ) * ‖deriv F (s : ℂ)‖ ≤ ‖deriv F z₁‖ :=
      (hdist z₁ (Metric.closedBall_subset_ball (by linarith) hz₁)).1
    have hnum_eq : ‖z₂ - z₁‖ / R / (1 + ‖z₂ - z₁‖ / R) ^ 2 * (R * ‖deriv F z₁‖) =
        ‖z₂ - z₁‖ * ‖deriv F z₁‖ / (1 + ‖z₂ - z₁‖ / R) ^ 2 := by
      field_simp [hR_pos.ne']
    rw [hnum_eq] at hk
    calc (4 / 75 : ℝ) * ‖deriv F (s : ℂ)‖ * ‖z₂ - z₁‖
        = ‖z₂ - z₁‖ * ((4 / 27 : ℝ) * ‖deriv F (s : ℂ)‖) / (5 / 3 : ℝ) ^ 2 := by ring
      _ ≤ ‖z₂ - z₁‖ * ‖deriv F z₁‖ / (5 / 3 : ℝ) ^ 2 := by gcongr
      _ ≤ ‖z₂ - z₁‖ * ‖deriv F z₁‖ / (1 + ‖z₂ - z₁‖ / R) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
      _ ≤ ‖F z₂ - F z₁‖ := hk

end ConcentricKoebe

/-! ### Section 3: Logarithmic-Tract Child-Disk Packing -/

section ChildPacking

private lemma re_sub_re_le_of_norm_deriv_le {G : ℂ → ℂ} {a C₀ t₁ t₂ : ℝ}
    (hG_an : AnalyticOnNhd ℂ G {w : ℂ | a < w.re})
    (hderiv : ∀ s : ℝ, a < s → ‖deriv G (s : ℂ)‖ ≤ C₀ / (s - a))
    (ht₁ : a < t₁) (ht : t₁ ≤ t₂) :
    |(G (t₂ : ℂ)).re - (G (t₁ : ℂ)).re| ≤ C₀ * (t₂ - t₁) / (t₁ - a) := by
  let g : ℝ → ℝ := fun s ↦ (G (s : ℂ)).re
  let g' : ℝ → ℝ := fun s ↦ (deriv G (s : ℂ)).re
  have hg_diff : ∀ s ∈ Set.Icc t₁ t₂, HasDerivAt g (g' s) s := fun s hs ↦
    ((hG_an (s : ℂ)
      (by simpa using ht₁.trans_le hs.1)).differentiableAt.hasDerivAt).real_of_complex
  rcases eq_or_lt_of_le ht with rfl | ht_lt
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' ht_lt
      (fun s hs ↦ (hg_diff s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hg_diff s ⟨hs.1.le, hs.2.le⟩)
    have hsub_pos : 0 < t₂ - t₁ := sub_pos.mpr ht_lt
    have hc_gt : a < c := ht₁.trans hc.1
    have ht₁_pos : 0 < t₁ - a := sub_pos.mpr ht₁
    have hder_c : |g' c| ≤ C₀ / (t₁ - a) := by
      calc |g' c| ≤ ‖deriv G (c : ℂ)‖ := Complex.abs_re_le_norm _
        _ ≤ C₀ / (c - a) := hderiv c hc_gt
        _ ≤ C₀ / (t₁ - a) := by
            have hC0_nn : 0 ≤ C₀ := by
              have := (norm_nonneg (deriv G (c : ℂ))).trans (hderiv c hc_gt)
              exact (div_nonneg_iff.mp this).elim (fun h ↦ h.1) (fun h ↦ by linarith)
            exact div_le_div_of_nonneg_left hC0_nn ht₁_pos (by linarith [hc.1])
    have heq_sub : g t₂ - g t₁ = g' c * (t₂ - t₁) :=
      (div_eq_iff hsub_pos.ne').mp hslope.symm
    change |g t₂ - g t₁| ≤ C₀ * (t₂ - t₁) / (t₁ - a)
    rw [heq_sub, abs_mul, abs_of_pos hsub_pos]
    calc |g' c| * (t₂ - t₁) ≤ (C₀ / (t₁ - a)) * (t₂ - t₁) :=
          mul_le_mul_of_nonneg_right hder_c hsub_pos.le
      _ = C₀ * (t₂ - t₁) / (t₁ - a) := by ring

private lemma norm_sub_le_eight_pi_add_eight {G : ℂ → ℂ} {a s' : ℝ}
    (hG_an : AnalyticOnNhd ℂ G {w : ℂ | a < w.re})
    (hG_deriv : ∀ w : ℂ, a < w.re → ‖deriv G w‖ ≤ 4 * (Real.pi + 1) / (w.re - a))
    (hs'_ge : max (4 * a + 2) 2 ≤ s') :
    ∀ w ∈ Metric.ball (s' : ℂ) (s' / 2),
      ‖G w - G (s' : ℂ)‖ ≤ 8 * (Real.pi + 1) := by
  intro w hw
  have hs'_pos : 0 < s' := by linarith [le_max_right (4 * a + 2) 2]
  have ha_le : 4 * a + 2 ≤ s' := (le_max_left _ _).trans hs'_ge
  have hsub : Metric.ball (s' : ℂ) (s' / 2) ⊆ {z : ℂ | a < z.re} := fun z hz ↦ by
    have hre : |z.re - s'| < s' / 2 := by
      have h1 := Complex.abs_re_le_norm (z - (s' : ℂ))
      have h2 : ‖z - (s' : ℂ)‖ < s' / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      simpa [Complex.sub_re] using h1.trans_lt h2
    have hze : s' / 2 < z.re := by linarith [(abs_lt.mp hre).1]
    change a < z.re
    linarith
  have hdiff : ∀ z ∈ Metric.ball (s' : ℂ) (s' / 2), DifferentiableAt ℂ G z := fun z hz ↦
    (hG_an z (hsub hz)).differentiableAt
  have hder_bound : ∀ z ∈ Metric.ball (s' : ℂ) (s' / 2),
      ‖deriv G z‖ ≤ 16 * (Real.pi + 1) / s' := fun z hz ↦ by
    have hre : |z.re - s'| < s' / 2 := by
      have h1 := Complex.abs_re_le_norm (z - (s' : ℂ))
      have h2 : ‖z - (s' : ℂ)‖ < s' / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      simpa [Complex.sub_re] using h1.trans_lt h2
    have hza : s' / 4 ≤ z.re - a := by linarith [(abs_lt.mp hre).1]
    calc ‖deriv G z‖ ≤ 4 * (Real.pi + 1) / (z.re - a) := hG_deriv z (hsub hz)
      _ ≤ 4 * (Real.pi + 1) / (s' / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hza
      _ = 16 * (Real.pi + 1) / s' := by ring
  have hle := (convex_ball (s' : ℂ) (s' / 2)).norm_image_sub_le_of_norm_deriv_le hdiff hder_bound
    (mem_ball_self (by positivity)) hw
  have hwn : ‖w - (s' : ℂ)‖ ≤ s' / 2 :=
    (by simpa [Metric.mem_ball, dist_eq_norm] using hw : ‖w - (s' : ℂ)‖ < s' / 2).le
  calc ‖G w - G (s' : ℂ)‖ ≤ (16 * (Real.pi + 1) / s') * ‖w - (s' : ℂ)‖ := hle
    _ ≤ (16 * (Real.pi + 1) / s') * (s' / 2) := mul_le_mul_of_nonneg_left hwn (by positivity)
    _ = 8 * (Real.pi + 1) := by field_simp [hs'_pos.ne']; ring

private lemma exists_shift_int_small_im (y : ℝ) :
    ∃ k₀ : ℤ, |y + (k₀ : ℝ) * (2 * Real.pi)| ≤ 2 * Real.pi := by
  let k₀ : ℤ := -⌊y / (2 * Real.pi)⌋
  refine ⟨k₀, ?_⟩
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hlo := Int.floor_le (y / (2 * Real.pi))
  have hhi := Int.lt_floor_add_one (y / (2 * Real.pi))
  have hy1 : (⌊y / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ≤ y := (le_div_iff₀ h2pi).mp hlo
  have hy2 : y < ((⌊y / (2 * Real.pi)⌋ : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hhi
  have hk_eq : (k₀ : ℝ) = -(⌊y / (2 * Real.pi)⌋ : ℝ) := by simp [k₀]
  rw [hk_eq, abs_le]
  constructor <;> linarith

private lemma exists_dyadic_step_endpoints {G : ℂ → ℂ} {a A C W₀ t₀ s : ℝ}
    (hA : 1 ≤ A) (hC : 0 < C)
    (hG_an : AnalyticOnNhd ℂ G {w : ℂ | a < w.re})
    (hG_low : ∀ w : ℂ, W₀ ≤ w.re → Real.log (w.re / C) / A ≤ (G w).re)
    (hG_ray : ∀ u₀ u : ℝ, a + 1 ≤ u₀ → u₀ ≤ u →
      (G (u : ℂ)).re ≤ (G (u₀ : ℂ)).re + 4 * (Real.pi + 1) * Real.log (u - a))
    (ht₀_W₀ : W₀ ≤ t₀) (ht₀_2 : 2 ≤ t₀) (ht₀_a1 : a + 1 ≤ t₀) (ht₀_a : a < t₀)
    (hs_1024 : 1024 * (Real.pi + 1) < s)
    (hs_re : 32 * |(G (t₀ : ℂ)).re| + 32 ≤ s)
    (hs_Ke : 6 * (8 * (Real.pi + 1)) ^ 2 + |a| + 2 ≤ s)
    (hs_logC : 2 * |Real.log C| + 1 ≤ s) :
    ∃ t_min t_max : ℝ,
      t₀ ≤ t_min ∧ t_min < t_max ∧ 2 * s ≤ t_min ∧
      t_max ≤ C * Real.exp (A * (17 / 16 * s)) ∧
      (G (t_min : ℂ)).re = 15 / 16 * s ∧
      (G (t_max : ℂ)).re = 17 / 16 * s ∧
      (∀ t : ℝ, t₀ ≤ t → (G (t : ℂ)).re ≤ 15 / 16 * s → t ≤ t_min) ∧
      (∀ t : ℝ, t_min ≤ t → 17 / 16 * s ≤ (G (t : ℂ)).re → t_max ≤ t) ∧
      Real.log (t_max / t_min) ≤ 2 * A * s := by
  let K_e : ℝ := 8 * (Real.pi + 1)
  have hKe_pos : 0 < K_e := by positivity
  have hs_pos : 0 < s := by linarith [Real.pi_pos]
  have hA_pos : 0 < A := by linarith
  let X₁ : ℝ := 15 / 16 * s
  let X₂ : ℝ := 17 / 16 * s
  have hX₁_gt : (G (t₀ : ℂ)).re < X₁ := by
    have h1 : (G (t₀ : ℂ)).re ≤ |(G (t₀ : ℂ)).re| := le_abs_self _
    dsimp [X₁]; linarith
  have hcont_re : ContinuousOn (fun t : ℝ ↦ (G (t : ℂ)).re) (Set.Ici t₀) := fun t ht ↦ by
    have han := hG_an (t : ℂ) (by simpa using ht₀_a.trans_le ht)
    exact (Complex.continuous_re.continuousAt.comp
      (han.continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  let S₁ : Set ℝ := {t : ℝ | t₀ ≤ t ∧ (G (t : ℂ)).re ≤ X₁}
  have hS₁_ne : S₁.Nonempty := ⟨t₀, le_rfl, hX₁_gt.le⟩
  have hS₁_bdd : BddAbove S₁ := by
    refine ⟨C * Real.exp (A * X₁), fun t ht ↦ ?_⟩
    have hlow := hG_low (t : ℂ) (by simpa using ht₀_W₀.trans ht.1)
    rw [Complex.ofReal_re] at hlow
    have ht_pos : 0 < t := by linarith [ht.1, ht₀_2]
    have hlog_le : Real.log (t / C) ≤ A * X₁ := by
      rw [div_le_iff₀ hA_pos] at hlow
      nlinarith [ht.2]
    have hdiv_le : t / C ≤ Real.exp (A * X₁) :=
      (Real.log_le_iff_le_exp (div_pos ht_pos hC)).mp hlog_le
    exact ((div_le_iff₀ hC).mp hdiv_le).trans_eq (mul_comm _ _)
  let t_min : ℝ := sSup S₁
  have ht_min_ge_t₀ : t₀ ≤ t_min := le_csSup hS₁_bdd ⟨le_rfl, hX₁_gt.le⟩
  have hS₁_closed : IsClosed S₁ := by
    have hpre : S₁ = Set.Ici t₀ ∩ (fun t : ℝ ↦ (G (t : ℂ)).re) ⁻¹' Set.Iic X₁ := rfl
    rw [hpre]
    exact hcont_re.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
  have ht_min_mem : t_min ∈ S₁ := hS₁_closed.csSup_mem hS₁_ne hS₁_bdd
  have ht_min_eq : (G (t_min : ℂ)).re = X₁ := by
    refine le_antisymm ht_min_mem.2 ?_
    by_contra hlt
    have hcont_at : ContinuousAt (fun t : ℝ ↦ (G (t : ℂ)).re) t_min :=
      Complex.continuous_re.continuousAt.comp
        ((hG_an (t_min : ℂ) (by simpa using ht₀_a.trans_le ht_min_ge_t₀)).continuousAt.comp
          Complex.continuous_ofReal.continuousAt)
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.continuousAt_iff.mp hcont_at (X₁ - (G (t_min : ℂ)).re)
      (sub_pos.mpr (lt_of_not_ge hlt))
    have hmem_next : t_min + δ / 2 ∈ S₁ := by
      refine ⟨by linarith, ?_⟩
      have hd := hδ_lt
        (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]; linarith)
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).2]
    linarith [le_csSup hS₁_bdd hmem_next]
  let S₂ : Set ℝ := {t : ℝ | t_min ≤ t ∧ X₂ ≤ (G (t : ℂ)).re}
  have hS₂_ne : S₂.Nonempty := by
    let T := max t_min (C * Real.exp (A * X₂) + 1)
    have hT_ge : t_min ≤ T := le_max_left _ _
    have hT_gt : C * Real.exp (A * X₂) < T := by
      linarith [le_max_right t_min (C * Real.exp (A * X₂) + 1)]
    have hT_W₀ : W₀ ≤ (T : ℂ).re := by simpa using ht₀_W₀.trans (ht_min_ge_t₀.trans hT_ge)
    have hlow := hG_low (T : ℂ) hT_W₀
    rw [Complex.ofReal_re] at hlow
    have hdiv_gt : Real.exp (A * X₂) < T / C := (lt_div_iff₀ hC).mpr (by linarith)
    have hlog_gt : A * X₂ < Real.log (T / C) :=
      (Real.lt_log_iff_exp_lt (div_pos (by linarith [Real.exp_pos (A * X₂)]) hC)).mpr hdiv_gt
    have hX₂_lt : X₂ < (G (T : ℂ)).re := by
      have h1 : X₂ < Real.log (T / C) / A := (lt_div_iff₀ hA_pos).mpr (by linarith)
      exact h1.trans_le hlow
    exact ⟨T, hT_ge, hX₂_lt.le⟩
  have hS₂_bdd : BddBelow S₂ := ⟨t_min, fun _ ht ↦ ht.1⟩
  have hS₂_closed : IsClosed S₂ := by
    have hpre : S₂ = Set.Ici t_min ∩ (fun t : ℝ ↦ (G (t : ℂ)).re) ⁻¹' Set.Ici X₂ := rfl
    rw [hpre]
    exact (hcont_re.mono (Set.Ici_subset_Ici.mpr ht_min_ge_t₀)).preimage_isClosed_of_isClosed
      isClosed_Ici isClosed_Ici
  let t_max : ℝ := sInf S₂
  have ht_max_mem : t_max ∈ S₂ := hS₂_closed.csInf_mem hS₂_ne hS₂_bdd
  have ht_min_lt_max : t_min < t_max := by
    refine lt_of_le_of_ne ht_max_mem.1 fun heq ↦ ?_
    have h1 := ht_max_mem.2
    rw [← heq, ht_min_eq] at h1
    dsimp [X₁, X₂] at h1; linarith
  have ht_max_eq : (G (t_max : ℂ)).re = X₂ := by
    refine le_antisymm ?_ ht_max_mem.2
    by_contra hlt
    have hcont_at : ContinuousAt (fun t : ℝ ↦ (G (t : ℂ)).re) t_max :=
      Complex.continuous_re.continuousAt.comp
        ((hG_an (t_max : ℂ)
          (by simpa using ht₀_a.trans_le (ht_min_ge_t₀.trans ht_max_mem.1))).continuousAt.comp
          Complex.continuous_ofReal.continuousAt)
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.continuousAt_iff.mp hcont_at ((G (t_max : ℂ)).re - X₂)
      (sub_pos.mpr (lt_of_not_ge hlt))
    let t_prev := max t_min (t_max - δ / 2)
    have hprev_lt : t_prev < t_max := max_lt ht_min_lt_max (by linarith)
    have hprev_dist : dist t_prev t_max < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hprev_lt)]
      have : t_max - δ / 2 ≤ t_prev := le_max_right _ _
      linarith
    have hd := hδ_lt hprev_dist
    rw [Real.dist_eq] at hd
    have hmem_prev : t_prev ∈ S₂ := ⟨le_max_left _ _, by linarith [(abs_lt.mp hd).1]⟩
    linarith [csInf_le hS₂_bdd hmem_prev]
  have ht_min_ge_2s : 2 * s ≤ t_min := by
    have hray := hG_ray t₀ t_min ht₀_a1 ht_min_ge_t₀
    rw [ht_min_eq] at hray
    have hX₁_sub : s / 2 ≤ X₁ - (G (t₀ : ℂ)).re := by
      have h1 : (G (t₀ : ℂ)).re ≤ |(G (t₀ : ℂ)).re| := le_abs_self _
      dsimp [X₁]; linarith
    have hlog_ge : s / K_e ≤ Real.log (t_min - a) := by
      have h4pi : 0 < 4 * (Real.pi + 1) := by positivity
      have h1 : s / 2 ≤ 4 * (Real.pi + 1) * Real.log (t_min - a) := hX₁_sub.trans (by linarith)
      have h2 := (div_le_iff₀' h4pi).mpr h1
      refine le_trans ?_ h2
      have hke_eq : K_e = 2 * (4 * (Real.pi + 1)) := by dsimp [K_e]; ring
      rw [div_div, ← hke_eq]
    have hexp_le_sub : Real.exp (s / K_e) ≤ t_min - a := by
      have hpos : 0 < t_min - a := by linarith [ht_min_ge_t₀, ht₀_a]
      exact (Real.le_log_iff_exp_le hpos).mp hlog_ge
    have hquad : (s / K_e) ^ 2 / 2 ≤ Real.exp (s / K_e) := by
      simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (s / K_e) (by positivity) 2
    have h3s_le : 3 * s ≤ (s / K_e) ^ 2 / 2 := by
      have hsq_ge : 6 * K_e ^ 2 * s ≤ s ^ 2 := by
        dsimp [K_e]; nlinarith [abs_nonneg a]
      calc 3 * s = (6 * K_e ^ 2 * s) / (2 * K_e ^ 2) := by
            field_simp [hKe_pos.ne']; ring
        _ ≤ s ^ 2 / (2 * K_e ^ 2) := div_le_div_of_nonneg_right hsq_ge (by positivity)
        _ = (s / K_e) ^ 2 / 2 := by field_simp [hKe_pos.ne']
    have ha_le_abs : -a ≤ |a| := neg_le_abs a
    have hKe_sq_nn : 0 ≤ K_e ^ 2 := sq_nonneg K_e
    have hs_Ke' : 6 * K_e ^ 2 + |a| + 2 ≤ s := hs_Ke
    linarith
  have ht_max_le : t_max ≤ C * Real.exp (A * X₂) := by
    have hlow := hG_low (t_max : ℂ) (by simpa using ht₀_W₀.trans (ht_min_ge_t₀.trans ht_max_mem.1))
    rw [Complex.ofReal_re, ht_max_eq] at hlow
    have ht_pos : 0 < t_max := by linarith [ht_min_ge_2s, ht_min_lt_max]
    have hlog_le : Real.log (t_max / C) ≤ A * X₂ := by
      rw [div_le_iff₀ hA_pos] at hlow
      linarith
    exact ((div_le_iff₀ hC).mp
      ((Real.log_le_iff_le_exp (div_pos ht_pos hC)).mp hlog_le)).trans_eq (mul_comm _ _)
  have hlog_ratio_le : Real.log (t_max / t_min) ≤ 2 * A * s := by
    have ht_min_ge1 : 1 ≤ t_min := by linarith [ht_min_ge_2s]
    have ht_max_pos : 0 < t_max := by linarith [ht_min_ge1, ht_min_lt_max]
    have hdiv_le : t_max / t_min ≤ t_max := div_le_self ht_max_pos.le ht_min_ge1
    have h1 : Real.log (t_max / t_min) ≤ Real.log (C * Real.exp (A * X₂)) :=
      Real.log_le_log (div_pos ht_max_pos (by linarith)) (hdiv_le.trans ht_max_le)
    rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    have hlogC : Real.log C ≤ (1 / 2 : ℝ) * s := by linarith [le_abs_self (Real.log C)]
    dsimp [X₂] at h1
    nlinarith [hA]
  exact ⟨t_min, t_max, ht_min_ge_t₀, ht_min_lt_max, ht_min_ge_2s, ht_max_le,
    ht_min_eq, ht_max_eq, fun t ht1 ht2 ↦ le_csSup hS₁_bdd ⟨ht1, ht2⟩,
    fun t ht1 ht2 ↦ csInf_le hS₂_bdd ⟨ht1, ht2⟩, hlog_ratio_le⟩

private lemma exists_good_dyadic_subinterval_points {G : ℂ → ℂ} {a A s t_min t_max : ℝ}
    (hA : 1 ≤ A) (hG_an : AnalyticOnNhd ℂ G {w : ℂ | a < w.re})
    (hG_deriv : ∀ w : ℂ, a < w.re → ‖deriv G w‖ ≤ 4 * (Real.pi + 1) / (w.re - a))
    (ha_4a : 4 * a + 2 ≤ t_min) (ha_t : a < t_min)
    (hs_256pi : 256 * (Real.pi + 1) ≤ s) (ht_min_ge_2s : 2 * s ≤ t_min)
    (ht_lt : t_min < t_max)
    (ht_min_eq : (G (t_min : ℂ)).re = 15 / 16 * s)
    (ht_max_eq : (G (t_max : ℂ)).re = 17 / 16 * s)
    (hlog_ratio_le : Real.log (t_max / t_min) ≤ 2 * A * s) :
    let c_min : ℝ := Real.log 2 / (192 * A)
    let t_dy : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ j * t_min
    ∃ (J r_mod : ℕ) (GoodJ : Finset ℕ) (s_fn : ℕ → ℝ),
      GoodJ.Nonempty ∧
      s / (768 * (Real.pi + 1)) ≤ (GoodJ.card : ℝ) ∧
      Set.InjOn s_fn GoodJ ∧
      ∀ j ∈ GoodJ,
        j ∈ Finset.range J ∧ j % 3 = r_mod ∧
        t_dy j < s_fn j ∧ s_fn j < t_dy (j + 1) ∧ t_dy (j + 1) ≤ t_max ∧
        c_min ≤ s_fn j * ‖deriv G (s_fn j : ℂ)‖ := by
  classical
  intro c_min t_dy
  have hs_pos : 0 < s := by linarith [Real.pi_pos]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA_pos : 0 < A := by linarith
  have hc_min_pos : 0 < c_min := by dsimp [c_min]; positivity
  let J : ℕ := ⌊Real.log (t_max / t_min) / Real.log 2⌋₊
  have hlog_ratio_nn : 0 ≤ Real.log (t_max / t_min) :=
    Real.log_nonneg ((one_le_div (by linarith)).mpr ht_lt.le)
  have hJ_le_log : (J : ℝ) ≤ Real.log (t_max / t_min) / Real.log 2 :=
    Nat.floor_le (div_nonneg hlog_ratio_nn hlog2_pos.le)
  have hlog_lt_J1 : Real.log (t_max / t_min) / Real.log 2 < (J : ℝ) + 1 := Nat.lt_floor_add_one _
  have hJ_bound : (J : ℝ) ≤ (2 * A / Real.log 2) * s := by
    calc (J : ℝ) ≤ Real.log (t_max / t_min) / Real.log 2 := hJ_le_log
      _ ≤ (2 * A * s) / Real.log 2 := div_le_div_of_nonneg_right hlog_ratio_le hlog2_pos.le
      _ = (2 * A / Real.log 2) * s := by ring
  have ht_dy_J_le : t_dy J ≤ t_max := by
    have hmul : (J : ℝ) * Real.log 2 ≤ Real.log (t_max / t_min) :=
      (le_div_iff₀ hlog2_pos).mp hJ_le_log
    have hpow : (2 : ℝ) ^ J ≤ t_max / t_min := by
      rw [← Real.rpow_natCast (2 : ℝ) J]
      refine (Real.rpow_le_iff_le_log two_pos (div_pos (by linarith) (by linarith))).mpr ?_
      linarith
    exact (le_div_iff₀ (by linarith)).mp hpow
  have ht_max_lt_dy_J1 : t_max < 2 * t_dy J := by
    have hmul : Real.log (t_max / t_min) < ((J : ℝ) + 1) * Real.log 2 :=
      (div_lt_iff₀ hlog2_pos).mp hlog_lt_J1
    have hlog_pow : Real.log (t_max / t_min) < Real.log ((2 : ℝ) ^ (J + 1)) := by
      rw [Real.log_pow]; push_cast; exact hmul
    have hpow : t_max / t_min < (2 : ℝ) ^ (J + 1) :=
      (Real.log_lt_log_iff (div_pos (by linarith) (by linarith)) (pow_pos two_pos _)).mp hlog_pow
    have h1 : t_max < (2 : ℝ) ^ (J + 1) * t_min := (div_lt_iff₀ (by linarith)).mp hpow
    dsimp [t_dy]; rw [pow_succ'] at h1; linarith
  have hderiv_ray : ∀ r : ℝ, a < r → ‖deriv G (r : ℂ)‖ ≤ 4 * (Real.pi + 1) / (r - a) :=
    fun r hr ↦ hG_deriv (r : ℂ) (by simpa using hr)
  have ht_dy_ge : ∀ j : ℕ, t_min ≤ t_dy j := fun j ↦
    le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
  have ht_dy_mono : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → t_dy j₁ ≤ t_dy j₂ := fun hle ↦ by
    dsimp [t_dy]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hle) (by linarith)
  have hlast_err : |(G (t_max : ℂ)).re - (G (t_dy J : ℂ)).re| ≤ 8 * (Real.pi + 1) := by
    have htJ_ge : t_min ≤ t_dy J := ht_dy_ge J
    have hta : a < t_dy J := by linarith
    have h_est := re_sub_re_le_of_norm_deriv_le hG_an hderiv_ray hta ht_dy_J_le
    have hden : t_dy J / 2 ≤ t_dy J - a := by linarith
    have hposJ : 0 < t_dy J := by linarith
    calc |(G (t_max : ℂ)).re - (G (t_dy J : ℂ)).re|
        ≤ 4 * (Real.pi + 1) * (t_max - t_dy J) / (t_dy J - a) := h_est
      _ ≤ 4 * (Real.pi + 1) * (t_dy J) / (t_dy J / 2) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity) hden
      _ = 8 * (Real.pi + 1) := by field_simp [hposJ.ne']; ring
  let Δ : ℕ → ℝ := fun j ↦ (G (t_dy (j + 1) : ℂ)).re - (G (t_dy j : ℂ)).re
  have hsum_ge : s / 16 ≤ ∑ j ∈ Finset.range J, Δ j := by
    have htel := Finset.sum_range_sub (fun j ↦ (G (t_dy j : ℂ)).re) J
    change ∑ j ∈ Finset.range J, ((G (t_dy (j + 1) : ℂ)).re - (G (t_dy j : ℂ)).re) = _ at htel
    rw [htel]
    have h0 : t_dy 0 = t_min := by simp [t_dy]
    rw [h0]
    have hdiff_tot : (G (t_max : ℂ)).re - (G (t_min : ℂ)).re = s / 8 := by
      rw [ht_max_eq, ht_min_eq]; ring
    have h8pi : 8 * (Real.pi + 1) ≤ s / 16 := by linarith
    linarith [(abs_le.mp hlast_err).2]
  have hsplit3 : ∑ j ∈ Finset.range J, Δ j =
      (∑ j ∈ (Finset.range J).filter (· % 3 = 0), Δ j) +
      (∑ j ∈ (Finset.range J).filter (· % 3 = 1), Δ j) +
      (∑ j ∈ (Finset.range J).filter (· % 3 = 2), Δ j) := by
    have h01 : Disjoint ((Finset.range J).filter (· % 3 = 0))
        ((Finset.range J).filter (· % 3 = 1)) := by
      rw [Finset.disjoint_left]; intro j hj0 hj1
      rw [Finset.mem_filter] at hj0 hj1; omega
    have h012 : Disjoint (((Finset.range J).filter (· % 3 = 0)) ∪
        ((Finset.range J).filter (· % 3 = 1))) ((Finset.range J).filter (· % 3 = 2)) := by
      rw [Finset.disjoint_left]; intro j hj01 hj2
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hj01
      rw [Finset.mem_filter] at hj2; omega
    have huni : ((Finset.range J).filter (· % 3 = 0) ∪
        (Finset.range J).filter (· % 3 = 1)) ∪
        (Finset.range J).filter (· % 3 = 2) = Finset.range J := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
    conv_lhs => rw [← huni, Finset.sum_union h012, Finset.sum_union h01]
  have hex_res : ∃ r ∈ ({0, 1, 2} : Finset ℕ),
      s / 48 ≤ ∑ j ∈ (Finset.range J).filter (· % 3 = r), Δ j := by
    by_contra hnone; push Not at hnone
    have h0 := hnone 0 (by simp)
    have h1 := hnone 1 (by simp)
    have h2 := hnone 2 (by simp)
    linarith
  obtain ⟨r_mod, -, hr_sum⟩ := hex_res
  let GoodJ : Finset ℕ := (Finset.range J).filter (fun j ↦ j % 3 = r_mod ∧ c_min ≤ Δ j)
  have hΔ_le_8pi : ∀ j : ℕ, Δ j ≤ 8 * (Real.pi + 1) := fun j ↦ by
    have htj_ge : t_min ≤ t_dy j := ht_dy_ge j
    have htj_a : a < t_dy j := by linarith
    have htj_le : t_dy j ≤ t_dy (j + 1) := ht_dy_mono (Nat.le_succ j)
    have h_est := re_sub_re_le_of_norm_deriv_le hG_an hderiv_ray htj_a htj_le
    have hsub_eq : t_dy (j + 1) - t_dy j = t_dy j := by dsimp [t_dy]; rw [pow_succ']; ring
    have hden : t_dy j / 2 ≤ t_dy j - a := by linarith
    have hposj : 0 < t_dy j := by linarith
    calc Δ j ≤ |Δ j| := le_abs_self _
      _ ≤ 4 * (Real.pi + 1) * (t_dy (j + 1) - t_dy j) / (t_dy j - a) := h_est
      _ ≤ 4 * (Real.pi + 1) * t_dy j / (t_dy j / 2) := by
          rw [hsub_eq]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 8 * (Real.pi + 1) := by field_simp [hposj.ne']; ring
  have hGoodJ_card : s / (768 * (Real.pi + 1)) ≤ (GoodJ.card : ℝ) := by
    let RestJ : Finset ℕ := (Finset.range J).filter (fun j ↦ j % 3 = r_mod ∧ Δ j < c_min)
    have hdisj_gr : Disjoint GoodJ RestJ := by
      rw [Finset.disjoint_left]; intro j h1 h2
      rw [Finset.mem_filter] at h1 h2; linarith [h1.2.2, h2.2.2]
    have huni_gr : GoodJ ∪ RestJ = (Finset.range J).filter (· % 3 = r_mod) := by
      ext j; simp only [GoodJ, RestJ, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        rcases le_or_gt c_min (Δ j) with hle | hlt
        · exact Or.inl ⟨h1, h2, hle⟩
        · exact Or.inr ⟨h1, h2, hlt⟩
    have hsum_good : ∑ j ∈ GoodJ, Δ j ≤ (GoodJ.card : ℝ) * (8 * (Real.pi + 1)) :=
      (Finset.sum_le_sum fun j _ ↦ hΔ_le_8pi j).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hsum_rest : ∑ j ∈ RestJ, Δ j ≤ (J : ℝ) * c_min := by
      calc ∑ j ∈ RestJ, Δ j ≤ ∑ _ ∈ RestJ, c_min :=
            Finset.sum_le_sum fun j hj ↦ (Finset.mem_filter.mp hj).2.2.le
        _ = (RestJ.card : ℝ) * c_min := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (J : ℝ) * c_min := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range J))
            hc_min_pos.le
    have hJ_cmin : (J : ℝ) * c_min ≤ s / 96 := by
      calc (J : ℝ) * c_min ≤ ((2 * A / Real.log 2) * s) * (Real.log 2 / (192 * A)) :=
            mul_le_mul_of_nonneg_right hJ_bound hc_min_pos.le
        _ = s / 96 := by field_simp [hlog2_pos.ne', hA_pos.ne']; ring
    have hsplit_sum : ∑ j ∈ (Finset.range J).filter (· % 3 = r_mod), Δ j =
        ∑ j ∈ GoodJ, Δ j + ∑ j ∈ RestJ, Δ j := by
      rw [← huni_gr, Finset.sum_union hdisj_gr]
    have hgood_ge : s / 96 ≤ (GoodJ.card : ℝ) * (8 * (Real.pi + 1)) := by linarith
    calc s / (768 * (Real.pi + 1))
        = (s / 96) / (8 * (Real.pi + 1)) := by
          rw [div_div, show (96 : ℝ) * (8 * (Real.pi + 1)) = 768 * (Real.pi + 1) by ring]
      _ ≤ (GoodJ.card : ℝ) := (div_le_iff₀ (by positivity)).mpr hgood_ge
  have hGoodJ_ne : GoodJ.Nonempty := by
    rw [← Finset.card_pos]
    have hpos : (0 : ℝ) < (GoodJ.card : ℝ) := lt_of_lt_of_le (by positivity) hGoodJ_card
    exact_mod_cast hpos
  have hex_pt : ∀ j : ℕ, j ∈ GoodJ → ∃ s_j : ℝ,
      t_dy j < s_j ∧ s_j < t_dy (j + 1) ∧ c_min ≤ s_j * ‖deriv G (s_j : ℂ)‖ := by
    intro j hj
    have htj_lt : t_dy j < t_dy (j + 1) := by
      dsimp [t_dy]; rw [pow_succ']; linarith [ht_dy_ge j]
    have htj_ge : t_min ≤ t_dy j := ht_dy_ge j
    let g : ℝ → ℝ := fun x ↦ (G (x : ℂ)).re
    let g' : ℝ → ℝ := fun r ↦ (deriv G (r : ℂ)).re
    have hg_diff : ∀ r ∈ Set.Icc (t_dy j) (t_dy (j + 1)), HasDerivAt g (g' r) r := fun r hr ↦ by
      have hr_mem : (r : ℂ) ∈ {w : ℂ | a < w.re} := by
        simpa using ha_t.trans_le (htj_ge.trans hr.1)
      exact ((hG_an (r : ℂ) hr_mem).differentiableAt.hasDerivAt).real_of_complex
    obtain ⟨s_j, hsj_mem, hslope⟩ := exists_hasDerivAt_eq_slope g g' htj_lt
      (fun r hr ↦ (hg_diff r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ hg_diff r ⟨hr.1.le, hr.2.le⟩)
    have hΔ_eq : Δ j = g' s_j * t_dy j := by
      have hsub : t_dy (j + 1) - t_dy j = t_dy j := by dsimp [t_dy]; rw [pow_succ']; ring
      have h := (div_eq_iff (by linarith [ht_dy_ge j])).mp hslope.symm
      dsimp [Δ, g] at h ⊢; rw [hsub] at h; exact h
    have hlow_sj : c_min ≤ s_j * ‖deriv G (s_j : ℂ)‖ := by
      have hc_mem := (Finset.mem_filter.mp hj).2.2
      have htj_nn : 0 ≤ t_dy j := by linarith [ht_dy_ge j]
      calc c_min ≤ Δ j := hc_mem
        _ = g' s_j * t_dy j := hΔ_eq
        _ ≤ ‖deriv G (s_j : ℂ)‖ * s_j :=
            mul_le_mul (Complex.re_le_norm _) hsj_mem.1.le htj_nn (norm_nonneg _)
        _ = s_j * ‖deriv G (s_j : ℂ)‖ := mul_comm _ _
    exact ⟨s_j, hsj_mem.1, hsj_mem.2, hlow_sj⟩
  choose s_pt hs_pt_gt hs_pt_lt hs_pt_deriv using hex_pt
  let s_fn : ℕ → ℝ := fun j ↦ if h : j ∈ GoodJ then s_pt j h else 0
  have hs_fn_eq : ∀ j (hj : j ∈ GoodJ), s_fn j = s_pt j hj := fun j hj ↦ by
    simp [s_fn, hj]
  have hs_fn_inj : Set.InjOn s_fn GoodJ := by
    intro j₁ hj₁ j₂ hj₂ heq
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exfalso
      have h1 : s_fn j₁ < t_dy (j₁ + 1) := (hs_fn_eq j₁ hj₁).symm ▸ hs_pt_lt j₁ hj₁
      have h2 : t_dy j₂ < s_fn j₂ := (hs_fn_eq j₂ hj₂).symm ▸ hs_pt_gt j₂ hj₂
      have hpow : t_dy (j₁ + 1) ≤ t_dy j₂ := ht_dy_mono (by omega)
      linarith
    · rfl
    · exfalso
      have h1 : s_fn j₂ < t_dy (j₂ + 1) := (hs_fn_eq j₂ hj₂).symm ▸ hs_pt_lt j₂ hj₂
      have h2 : t_dy j₁ < s_fn j₁ := (hs_fn_eq j₁ hj₁).symm ▸ hs_pt_gt j₁ hj₁
      have hpow : t_dy (j₂ + 1) ≤ t_dy j₁ := ht_dy_mono (by omega)
      linarith
  refine ⟨J, r_mod, GoodJ, s_fn, hGoodJ_ne, hGoodJ_card, hs_fn_inj, fun j hj ↦ ?_⟩
  have hmem := Finset.mem_filter.mp hj
  have hj_lt : j < J := Finset.mem_range.mp hmem.1
  refine ⟨hmem.1, hmem.2.1, (hs_fn_eq j hj).symm ▸ hs_pt_gt j hj,
    (hs_fn_eq j hj).symm ▸ hs_pt_lt j hj,
    (ht_dy_mono (by omega : j + 1 ≤ J)).trans ht_dy_J_le,
    (hs_fn_eq j hj).symm ▸ hs_pt_deriv j hj⟩

private lemma child_mapsTo_ball {G : ℂ → ℂ} {a s s_j : ℝ} {k : ℤ}
    (hG_an : AnalyticOnNhd ℂ G {w : ℂ | a < w.re})
    (hG_deriv : ∀ w : ℂ, a < w.re → ‖deriv G w‖ ≤ 4 * (Real.pi + 1) / (w.re - a))
    (hs_256pi : 256 * (Real.pi + 1) ≤ s) (hsj_4a : max (4 * a + 2) 2 ≤ s_j)
    (hre_range : 15 / 16 * s ≤ (G (s_j : ℂ)).re ∧ (G (s_j : ℂ)).re ≤ 17 / 16 * s)
    (him_k : |(G (s_j : ℂ)).im + (k : ℝ) * (2 * Real.pi)| ≤ s / 32) :
    MapsTo (fun w : ℂ ↦ G w + (k : ℂ) * (2 * Real.pi * Complex.I))
      (Metric.ball (s_j : ℂ) (s_j / 2)) (Metric.ball (s : ℂ) (s / 8)) := by
  intro w hw
  have hs_pos : 0 < s := by linarith [Real.pi_pos]
  have hdiff_G := norm_sub_le_eight_pi_add_eight hG_an hG_deriv hsj_4a w hw
  have h8pi_le : 8 * (Real.pi + 1) ≤ s / 32 := by linarith
  have hre_diff : |(G w).re - (G (s_j : ℂ)).re| ≤ s / 32 := by
    have h1 : |(G w).re - (G (s_j : ℂ)).re| ≤ ‖G w - G (s_j : ℂ)‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (G w - G (s_j : ℂ))
    exact h1.trans (hdiff_G.trans h8pi_le)
  have him_diff : |(G w).im - (G (s_j : ℂ)).im| ≤ s / 32 := by
    have h1 : |(G w).im - (G (s_j : ℂ)).im| ≤ ‖G w - G (s_j : ℂ)‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (G w - G (s_j : ℂ))
    exact h1.trans (hdiff_G.trans h8pi_le)
  let z_im : ℂ := G w + (k : ℂ) * (2 * Real.pi * Complex.I)
  have hre_s : |z_im.re - s| ≤ 3 * s / 32 := by
    have hrew : z_im.re = (G w).re := by simp [z_im]
    rw [hrew, abs_le]
    constructor <;> linarith [(abs_le.mp hre_diff).1, (abs_le.mp hre_diff).2]
  have him_s : |z_im.im| ≤ s / 16 := by
    have hrew : z_im.im = (G w).im + (k : ℝ) * (2 * Real.pi) := by simp [z_im]
    rw [hrew]
    have hsplit : (G w).im + (k : ℝ) * (2 * Real.pi) =
        ((G w).im - (G (s_j : ℂ)).im) + ((G (s_j : ℂ)).im + (k : ℝ) * (2 * Real.pi)) := by ring
    have htri := abs_add_le ((G w).im - (G (s_j : ℂ)).im)
      ((G (s_j : ℂ)).im + (k : ℝ) * (2 * Real.pi))
    rw [← hsplit] at htri
    linarith
  rw [Metric.mem_ball, dist_eq_norm]
  have hr1 : (z_im.re - s) ^ 2 ≤ (3 * s / 32) ^ 2 := by
    rw [← sq_abs (z_im.re - s)]
    exact pow_le_pow_left₀ (abs_nonneg _) hre_s 2
  have hi1 : z_im.im ^ 2 ≤ (s / 16) ^ 2 := by
    rw [← sq_abs z_im.im]
    exact pow_le_pow_left₀ (abs_nonneg _) him_s 2
  have hnsq : ‖z_im - (s : ℂ)‖ ^ 2 < (s / 8) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre_z : (z_im - (s : ℂ)).re = z_im.re - s := by simp
    have him_z : (z_im - (s : ℂ)).im = z_im.im := by simp
    rw [hre_z, him_z]
    nlinarith [sq_pos_of_pos hs_pos]
  nlinarith [norm_nonneg (z_im - (s : ℂ))]

private lemma exists_children_at_scale {G : ℂ → ℂ} {a A C W₀ t₀ s₀ s : ℝ}
    (hA : 1 ≤ A) (hC : 0 < C)
    (hG_an : AnalyticOnNhd ℂ G {w : ℂ | a < w.re})
    (hG_disj : ∀ w₁ w₂ : ℂ, a < w₁.re → a < w₂.re → ∀ k : ℤ,
      G w₁ = G w₂ + (k : ℂ) * (2 * Real.pi * Complex.I) → w₁ = w₂ ∧ k = 0)
    (hG_low : ∀ w : ℂ, W₀ ≤ w.re → Real.log (w.re / C) / A ≤ (G w).re)
    (hG_deriv : ∀ w : ℂ, a < w.re → ‖deriv G w‖ ≤ 4 * (Real.pi + 1) / (w.re - a))
    (hG_ray : ∀ u₀ u : ℝ, a + 1 ≤ u₀ → u₀ ≤ u →
      (G (u : ℂ)).re ≤ (G (u₀ : ℂ)).re + 4 * (Real.pi + 1) * Real.log (u - a))
    (ht₀_W₀ : W₀ ≤ t₀) (ht₀_4a : 4 * a + 2 ≤ t₀) (ht₀_2 : 2 ≤ t₀)
    (ht₀_a1 : a + 1 ≤ t₀) (ht₀_a : a < t₀)
    (hs₀_le : s₀ ≤ s)
    (hs_1024 : 1024 * (Real.pi + 1) < s)
    (hs_re : 32 * |(G (t₀ : ℂ)).re| + 32 ≤ s)
    (hs_Ke : 6 * (8 * (Real.pi + 1)) ^ 2 + |a| + 2 ≤ s)
    (hs_logC : 2 * |Real.log C| + 1 ≤ s) :
    let c_min : ℝ := Real.log 2 / (192 * A)
    let c_card : ℝ := 1 / (768 * (Real.pi + 1) * 210)
    ∃ ch : Finset (ℝ × ℤ),
      ch.Nonempty ∧
      c_card * s ^ 2 ≤ (ch.card : ℝ) ∧
      (∀ p ∈ ch, 2 * s ≤ p.1 ∧ s₀ ≤ p.1 ∧
        c_min ≤ p.1 * ‖deriv G (p.1 : ℂ)‖ ∧ p.1 * ‖deriv G (p.1 : ℂ)‖ ≤ 8 * (Real.pi + 1) ∧
        MapsTo (fun w : ℂ ↦ G w + (p.2 : ℂ) * (2 * Real.pi * Complex.I))
          (Metric.ball (p.1 : ℂ) (p.1 / 2)) (Metric.ball (s : ℂ) (s / 8))) ∧
      (ch : Set (ℝ × ℤ)).PairwiseDisjoint
        (fun p ↦ (fun w : ℂ ↦ G w + (p.2 : ℂ) * (2 * Real.pi * Complex.I)) ''
          Metric.ball (p.1 : ℂ) (p.1 / 2)) := by
  classical
  intro c_min c_card
  have hs_pos : 0 < s := by linarith [Real.pi_pos]
  have hs_256pi : 256 * (Real.pi + 1) ≤ s := by linarith [Real.pi_pos]
  have hA_pos : 0 < A := by linarith
  have hc_card_pos : 0 < c_card := by dsimp [c_card]; positivity
  obtain ⟨t_min, t_max, ht_min_ge_t₀, ht_min_lt_max, ht_min_ge_2s, _, ht_min_eq, ht_max_eq,
      hX₁_imp, hX₂_imp, hlog_ratio_le⟩ :=
    exists_dyadic_step_endpoints hA hC hG_an hG_low hG_ray ht₀_W₀ ht₀_2 ht₀_a1 ht₀_a
      hs_1024 hs_re hs_Ke hs_logC
  let t_dy : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ j * t_min
  have ht_dy_ge : ∀ j : ℕ, t_min ≤ t_dy j := fun j ↦
    le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
  have ht_dy_mono : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → t_dy j₁ ≤ t_dy j₂ := fun hle ↦ by
    dsimp [t_dy]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hle) (by linarith)
  obtain ⟨J, r_mod, GoodJ, s_fn, hGoodJ_ne, hGoodJ_card, hs_fn_inj, hGoodJ_spec⟩ :=
    exists_good_dyadic_subinterval_points hA hG_an hG_deriv (ht₀_4a.trans ht_min_ge_t₀)
      (ht₀_a.trans_le ht_min_ge_t₀) hs_256pi ht_min_ge_2s ht_min_lt_max ht_min_eq ht_max_eq
      hlog_ratio_le
  let K_rad : ℕ := ⌊(s / 32 - 2 * Real.pi) / (2 * Real.pi)⌋₊
  have hK_rad_ge : 3 ≤ K_rad := by
    refine Nat.le_floor ?_
    refine (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mpr ?_
    linarith [Real.pi_pos]
  have hK_rad_card : s / 210 ≤ (2 * (K_rad : ℝ) + 1) := by
    have hlt : (s / 32 - 2 * Real.pi) / (2 * Real.pi) < (K_rad : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2pi : 0 < 2 * Real.pi := by positivity
    have h1 : s / 32 - 2 * Real.pi < ((K_rad : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hlt
    have hpi_le : Real.pi < 3.15 := Real.pi_lt_d2
    have hK_ge3 : (3 : ℝ) ≤ (K_rad : ℝ) := by exact_mod_cast hK_rad_ge
    have h2pi_lt : 2 * Real.pi < 6.3 := by linarith
    have hK2_pos : (0 : ℝ) < (K_rad : ℝ) + 2 := by linarith
    have hmul : s / 32 < ((K_rad : ℝ) + 2) * 6.3 :=
      (by linarith : s / 32 < ((K_rad : ℝ) + 2) * (2 * Real.pi)).trans
        (mul_lt_mul_of_pos_left h2pi_lt hK2_pos)
    have hlt_k : s / (32 * 6.3) < (K_rad : ℝ) + 2 := by
      rw [← div_div]; exact (div_lt_iff₀ (by norm_num)).mpr hmul
    have hdiv : s / 210 ≤ s / (32 * 6.3) := by gcongr; norm_num
    linarith
  let k_int : Finset ℤ := Finset.Icc (-(K_rad : ℤ)) (K_rad : ℤ)
  let k_set : ℝ → Finset ℤ := fun y ↦
    k_int.image (fun m ↦ Classical.choose (exists_shift_int_small_im y) + m)
  have hk_set_card : ∀ y : ℝ, (k_set y).card = 2 * K_rad + 1 := fun y ↦ by
    dsimp only [k_set]
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ add_left_cancel h)]
    dsimp only [k_int]; rw [Int.card_Icc]; omega
  have hk_set_bound : ∀ y : ℝ, ∀ k ∈ k_set y, |y + (k : ℝ) * (2 * Real.pi)| ≤ s / 32 := by
    intro y k hk
    dsimp only [k_set] at hk; rw [Finset.mem_image] at hk
    obtain ⟨m, hm, rfl⟩ := hk; rw [Finset.mem_Icc] at hm
    let k₀ : ℤ := Classical.choose (exists_shift_int_small_im y)
    have hk₀ : |y + (k₀ : ℝ) * (2 * Real.pi)| ≤ 2 * Real.pi :=
      Classical.choose_spec (exists_shift_int_small_im y)
    have hm_abs : |(m : ℝ)| ≤ (K_rad : ℝ) :=
      abs_le.mpr ⟨by exact_mod_cast hm.1, by exact_mod_cast hm.2⟩
    have hKm : (K_rad : ℝ) * (2 * Real.pi) ≤ s / 32 - 2 * Real.pi :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp
        (Nat.floor_le (div_nonneg (by linarith) (by positivity)))
    have heq : y + ((k₀ + m : ℤ) : ℝ) * (2 * Real.pi) =
        (y + (k₀ : ℝ) * (2 * Real.pi)) + (m : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [heq]
    calc |(y + (k₀ : ℝ) * (2 * Real.pi)) + (m : ℝ) * (2 * Real.pi)|
        ≤ |y + (k₀ : ℝ) * (2 * Real.pi)| + |(m : ℝ) * (2 * Real.pi)| := abs_add_le _ _
      _ ≤ 2 * Real.pi + (K_rad : ℝ) * (2 * Real.pi) := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]; gcongr
      _ ≤ s / 32 := by linarith
  let ch : Finset (ℝ × ℤ) :=
    GoodJ.biUnion fun j ↦ (k_set (G (s_fn j : ℂ)).im).image fun k ↦ (s_fn j, k)
  have hch_card : (ch.card : ℝ) = ∑ j ∈ GoodJ, ((k_set (G (s_fn j : ℂ)).im).card : ℝ) := by
    have hdisj_b : (GoodJ : Set ℕ).PairwiseDisjoint
        (fun j ↦ (k_set (G (s_fn j : ℂ)).im).image fun k ↦ (s_fn j, k)) := by
      rw [PairwiseDisjoint]; intro j₁ hj₁ j₂ hj₂ hne
      dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p hp₁ hp₂
      rw [Finset.mem_image] at hp₁ hp₂
      obtain ⟨k₁, _, rfl⟩ := hp₁; obtain ⟨k₂, _, hpeq⟩ := hp₂
      exact hne (hs_fn_inj hj₁ hj₂ (congrArg Prod.fst hpeq).symm)
    rw [Finset.card_biUnion hdisj_b, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_image_of_injective _ (fun k₁ k₂ h ↦ congrArg Prod.snd h)]
  have hch_card_ge : c_card * s ^ 2 ≤ (ch.card : ℝ) := by
    rw [hch_card]
    have hsum_k : ∀ j ∈ GoodJ, s / 210 ≤ ((k_set (G (s_fn j : ℂ)).im).card : ℝ) := fun j _ ↦ by
      rw [hk_set_card]; exact_mod_cast hK_rad_card
    calc c_card * s ^ 2
        = (s / (768 * (Real.pi + 1))) * (s / 210) := by
          dsimp [c_card]; field_simp [(by positivity : 0 < 768 * (Real.pi + 1))]
      _ ≤ (GoodJ.card : ℝ) * (s / 210) :=
          mul_le_mul_of_nonneg_right hGoodJ_card (by positivity)
      _ = ∑ _ ∈ GoodJ, (s / 210) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ GoodJ, ((k_set (G (s_fn j : ℂ)).im).card : ℝ) := Finset.sum_le_sum hsum_k
  have hch_ne : ch.Nonempty := by
    rw [← Finset.card_pos]
    have hc_pos : 0 < c_card * s ^ 2 := mul_pos hc_card_pos (sq_pos_of_pos hs_pos)
    exact_mod_cast lt_of_lt_of_le hc_pos hch_card_ge
  have hch_maps : ∀ p ∈ ch,
      2 * s ≤ p.1 ∧ s₀ ≤ p.1 ∧
      c_min ≤ p.1 * ‖deriv G (p.1 : ℂ)‖ ∧
      p.1 * ‖deriv G (p.1 : ℂ)‖ ≤ 8 * (Real.pi + 1) ∧
      MapsTo (fun w : ℂ ↦ G w + (p.2 : ℂ) * (2 * Real.pi * Complex.I))
        (Metric.ball (p.1 : ℂ) (p.1 / 2)) (Metric.ball (s : ℂ) (s / 8)) := by
    intro p hp
    rw [Finset.mem_biUnion] at hp; obtain ⟨j, hj, hp_im⟩ := hp
    rw [Finset.mem_image] at hp_im; obtain ⟨k, hk, rfl⟩ := hp_im
    obtain ⟨_, _, hsj_gt, hsj_lt, hdy1_max, hderiv_low⟩ := hGoodJ_spec j hj
    have hsj_ge_min : t_min ≤ s_fn j := (ht_dy_ge j).trans hsj_gt.le
    have hsj_lt_max : s_fn j < t_max := hsj_lt.trans_le hdy1_max
    have h2s : 2 * s ≤ s_fn j := ht_min_ge_2s.trans hsj_ge_min
    have hs₀_p : s₀ ≤ s_fn j := hs₀_le.trans (by linarith)
    have hsj_4a : max (4 * a + 2) 2 ≤ s_fn j :=
      max_le (ht₀_4a.trans (ht_min_ge_t₀.trans hsj_ge_min))
        (ht₀_2.trans (ht_min_ge_t₀.trans hsj_ge_min))
    have hderiv_up : s_fn j * ‖deriv G (s_fn j : ℂ)‖ ≤ 8 * (Real.pi + 1) := by
      have hsj_pos : 0 < s_fn j := by linarith
      have ha_sj : a < s_fn j := by linarith [ht₀_a, ht_min_ge_t₀, hsj_ge_min]
      have hden : s_fn j / 2 ≤ s_fn j - a := by
        linarith [(le_max_left (4 * a + 2) 2).trans hsj_4a]
      calc s_fn j * ‖deriv G (s_fn j : ℂ)‖
          ≤ s_fn j * (4 * (Real.pi + 1) / (s_fn j - a)) :=
            mul_le_mul_of_nonneg_left (hG_deriv _ (by simpa using ha_sj)) hsj_pos.le
        _ ≤ s_fn j * (4 * (Real.pi + 1) / (s_fn j / 2)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hden) hsj_pos.le
        _ = 8 * (Real.pi + 1) := by field_simp [hsj_pos.ne']; ring
    have hre_range : 15 / 16 * s ≤ (G (s_fn j : ℂ)).re ∧ (G (s_fn j : ℂ)).re ≤ 17 / 16 * s := by
      refine ⟨?_, ?_⟩
      · by_contra hlt; push Not at hlt
        have hle := hX₁_imp (s_fn j) (ht_min_ge_t₀.trans hsj_ge_min) hlt.le
        linarith [ht_dy_ge j]
      · by_contra hgt; push Not at hgt
        have hle := hX₂_imp (s_fn j) hsj_ge_min hgt.le
        linarith
    exact ⟨h2s, hs₀_p, hderiv_low, hderiv_up,
      child_mapsTo_ball hG_an hG_deriv hs_256pi hsj_4a hre_range
        (hk_set_bound (G (s_fn j : ℂ)).im k hk)⟩
  have hch_disj : (ch : Set (ℝ × ℤ)).PairwiseDisjoint
      (fun p ↦ (fun w : ℂ ↦ G w + (p.2 : ℂ) * (2 * Real.pi * Complex.I)) ''
        Metric.ball (p.1 : ℂ) (p.1 / 2)) := by
    rw [PairwiseDisjoint]; intro p₁ hp₁ p₂ hp₂ hne
    rw [Finset.mem_coe, Finset.mem_biUnion] at hp₁ hp₂
    obtain ⟨j₁, hj₁, hp₁_im⟩ := hp₁; obtain ⟨j₂, hj₂, hp₂_im⟩ := hp₂
    rw [Finset.mem_image] at hp₁_im hp₂_im
    obtain ⟨k₁, _, rfl⟩ := hp₁_im; obtain ⟨k₂, _, rfl⟩ := hp₂_im
    dsimp only [Function.onFun]; rw [Set.disjoint_iff]
    rintro _ ⟨⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, heq⟩⟩
    have hre_mem : ∀ j ∈ GoodJ, ∀ w ∈ Metric.ball (s_fn j : ℂ) (s_fn j / 2), a < w.re := by
      intro j hj w hw
      have hsj_ge : t_min ≤ s_fn j := (ht_dy_ge j).trans (hGoodJ_spec j hj).2.2.1.le
      have h4a : 4 * a + 2 ≤ s_fn j := ht₀_4a.trans (ht_min_ge_t₀.trans hsj_ge)
      have hre : |w.re - s_fn j| < s_fn j / 2 := by
        have h1 := Complex.abs_re_le_norm (w - (s_fn j : ℂ))
        have h2 : ‖w - (s_fn j : ℂ)‖ < s_fn j / 2 := by
          simpa [Metric.mem_ball, dist_eq_norm] using hw
        simpa [Complex.sub_re] using h1.trans_lt h2
      linarith [(abs_lt.mp hre).1]
    have hshift : G w₁ = G w₂ + ((k₂ - k₁ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; linear_combination -heq
    obtain ⟨rfl, hk_sub⟩ := hG_disj w₁ w₂ (hre_mem j₁ hj₁ w₁ hw₁) (hre_mem j₂ hj₂ w₂ hw₂)
      (k₂ - k₁) hshift
    have hk_eq : k₁ = k₂ := by omega
    subst hk_eq
    rcases eq_or_ne j₁ j₂ with rfl | hj_ne
    · exact hne rfl
    · have hr₁ : j₁ % 3 = r_mod := (hGoodJ_spec j₁ hj₁).2.1
      have hr₂ : j₂ % 3 = r_mod := (hGoodJ_spec j₂ hj₂).2.1
      have hsep_re : ∀ {a₁ a₂ : ℕ}, a₁ ∈ GoodJ → a₂ ∈ GoodJ → a₁ + 3 ≤ a₂ →
          w₁ ∈ Metric.ball (s_fn a₁ : ℂ) (s_fn a₁ / 2) →
          w₁ ∈ Metric.ball (s_fn a₂ : ℂ) (s_fn a₂ / 2) → False := by
        intro a₁ a₂ ha₁ ha₂ hgap hw_a₁ hw_a₂
        have h1_lt : s_fn a₁ < t_dy (a₁ + 1) := (hGoodJ_spec a₁ ha₁).2.2.2.1
        have h2_gt : t_dy a₂ < s_fn a₂ := (hGoodJ_spec a₂ ha₂).2.2.1
        have hw1_re : w₁.re < 3 / 2 * s_fn a₁ := by
          have h := (Complex.abs_re_le_norm (w₁ - (s_fn a₁ : ℂ))).trans_lt
            (by simpa [Metric.mem_ball, dist_eq_norm] using hw_a₁)
          simp only [Complex.sub_re, Complex.ofReal_re] at h
          linarith [(abs_lt.mp h).2]
        have hw2_re : 1 / 2 * s_fn a₂ < w₁.re := by
          have h := (Complex.abs_re_le_norm (w₁ - (s_fn a₂ : ℂ))).trans_lt
            (by simpa [Metric.mem_ball, dist_eq_norm] using hw_a₂)
          simp only [Complex.sub_re, Complex.ofReal_re] at h
          linarith [(abs_lt.mp h).1]
        have hpow : 4 * t_dy (a₁ + 1) ≤ t_dy a₂ := by
          have h4 : (4 : ℝ) * (2 : ℝ) ^ (a₁ + 1) = (2 : ℝ) ^ (a₁ + 3) := by
            rw [show a₁ + 3 = (a₁ + 1) + 2 by omega, pow_add]; ring
          calc 4 * t_dy (a₁ + 1) = (4 * (2 : ℝ) ^ (a₁ + 1)) * t_min := by
                dsimp [t_dy]; ring
            _ = (2 : ℝ) ^ (a₁ + 3) * t_min := by rw [h4]
            _ ≤ t_dy a₂ := by
                dsimp [t_dy]
                exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hgap)
                  (by linarith)
        have h2_pos : 0 < s_fn a₂ := by linarith [ht_dy_ge a₂]
        linarith
      rcases lt_or_gt_of_ne hj_ne with hj_lt | hj_gt
      · exact hsep_re hj₁ hj₂ (by omega) hw₁ hw₂
      · exact hsep_re hj₂ hj₁ (by omega) hw₂ hw₁
  exact ⟨ch, hch_ne, hch_card_ge, hch_maps, hch_disj⟩

/-- **Logarithmic-tract child-disk packing theorem**: given `G` analytic on `{w : ℂ | a < w.re}`
with disjoint `2πi`-translates, finite-order logarithmic lower bound
`Real.log (w.re / C) / A ≤ (G w).re` (`W₀ ≤ w.re`), derivative upper bound
`‖deriv G w‖ ≤ 4 * (Real.pi + 1) / (w.re - a)`, and real-ray upper bound
`(G (t : ℂ)).re ≤ (G (t₀ : ℂ)).re + 4 * (Real.pi + 1) * Real.log (t - a)`, there exist uniform
constants `s₀ > max (4 * a + 2) (1024 * (Real.pi + 1))`, `c_min > 0`, `c_card > 0`, and a child
family `children : ℝ → Finset (ℝ × ℤ)` on `s ≥ s₀` whose `2πi`-shifted `G`-branches map
`Metric.ball (s' : ℂ) (s' / 2)` disjointly into `Metric.ball (s : ℂ) (s / 8)` with
`2 * s ≤ s'`, `c_min ≤ s' * ‖deriv G (s' : ℂ)‖ ≤ 8 * (Real.pi + 1)`, and
`c_card * s ^ 2 ≤ ((children s).card : ℝ)`. -/
theorem exists_child_disks_of_logarithmicTract {a A C W₀ : ℝ} {G : ℂ → ℂ}
    (hA : 1 ≤ A) (hC : 0 < C)
    (hG_an : AnalyticOnNhd ℂ G {w : ℂ | a < w.re})
    (hG_disj : ∀ w₁ w₂ : ℂ, a < w₁.re → a < w₂.re → ∀ k : ℤ,
      G w₁ = G w₂ + (k : ℂ) * (2 * Real.pi * Complex.I) → w₁ = w₂ ∧ k = 0)
    (hG_low : ∀ w : ℂ, W₀ ≤ w.re → Real.log (w.re / C) / A ≤ (G w).re)
    (hG_deriv : ∀ w : ℂ, a < w.re → ‖deriv G w‖ ≤ 4 * (Real.pi + 1) / (w.re - a))
    (hG_ray : ∀ t₀ t : ℝ, a + 1 ≤ t₀ → t₀ ≤ t →
      (G (t : ℂ)).re ≤ (G (t₀ : ℂ)).re + 4 * (Real.pi + 1) * Real.log (t - a)) :
    ∃ (s₀ c_min c_card : ℝ) (children : ℝ → Finset (ℝ × ℤ)),
      max (4 * a + 2) (1024 * (Real.pi + 1)) < s₀ ∧ 0 < c_min ∧ 0 < c_card ∧
      ∀ s : ℝ, s₀ ≤ s →
        (children s).Nonempty ∧
        c_card * s ^ 2 ≤ ((children s).card : ℝ) ∧
        (∀ p ∈ children s,
          2 * s ≤ p.1 ∧ s₀ ≤ p.1 ∧
          c_min ≤ p.1 * ‖deriv G (p.1 : ℂ)‖ ∧
          p.1 * ‖deriv G (p.1 : ℂ)‖ ≤ 8 * (Real.pi + 1) ∧
          MapsTo (fun w : ℂ ↦ G w + (p.2 : ℂ) * (2 * Real.pi * Complex.I))
            (Metric.ball (p.1 : ℂ) (p.1 / 2)) (Metric.ball (s : ℂ) (s / 8))) ∧
        (children s : Set (ℝ × ℤ)).PairwiseDisjoint
          (fun p ↦ (fun w : ℂ ↦ G w + (p.2 : ℂ) * (2 * Real.pi * Complex.I)) ''
            Metric.ball (p.1 : ℂ) (p.1 / 2)) := by
  classical
  let t₀ : ℝ := max W₀ (max (4 * a + 2) 2)
  have ht₀_W₀ : W₀ ≤ t₀ := le_max_left _ _
  have ht₀_4a : 4 * a + 2 ≤ t₀ := (le_max_left _ _).trans (le_max_right _ _)
  have ht₀_2 : 2 ≤ t₀ := (le_max_right _ _).trans (le_max_right _ _)
  have ht₀_a1 : a + 1 ≤ t₀ := by linarith
  have ht₀_a : a < t₀ := by linarith
  let K_e : ℝ := 8 * (Real.pi + 1)
  let s₀ : ℝ := max (max (4 * a + 2) (1024 * (Real.pi + 1)))
    (max (32 * |(G (t₀ : ℂ)).re| + 32)
      (max (6 * K_e ^ 2 + |a| + 2) (2 * |Real.log C| + 1))) + 1
  have hs₀_top : max (4 * a + 2) (1024 * (Real.pi + 1)) < s₀ :=
    (le_max_left _ _).trans_lt (by dsimp [s₀]; linarith)
  have hs₀_1024 : 1024 * (Real.pi + 1) < s₀ := (le_max_right _ _).trans_lt hs₀_top
  have hs₀_right : max (32 * |(G (t₀ : ℂ)).re| + 32)
      (max (6 * K_e ^ 2 + |a| + 2) (2 * |Real.log C| + 1)) ≤ s₀ :=
    (le_max_right (max (4 * a + 2) (1024 * (Real.pi + 1))) _).trans (by dsimp [s₀]; linarith)
  have hs₀_re : 32 * |(G (t₀ : ℂ)).re| + 32 ≤ s₀ := (le_max_left _ _).trans hs₀_right
  have hs₀_tail : max (6 * K_e ^ 2 + |a| + 2) (2 * |Real.log C| + 1) ≤ s₀ :=
    (le_max_right _ _).trans hs₀_right
  have hs₀_Ke : 6 * K_e ^ 2 + |a| + 2 ≤ s₀ := (le_max_left _ _).trans hs₀_tail
  have hs₀_logC : 2 * |Real.log C| + 1 ≤ s₀ := (le_max_right _ _).trans hs₀_tail
  let c_min : ℝ := Real.log 2 / (192 * A)
  let c_card : ℝ := 1 / (768 * (Real.pi + 1) * 210)
  have hc_min_pos : 0 < c_min := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hA_pos : 0 < A := by linarith
    dsimp [c_min]; positivity
  have hc_card_pos : 0 < c_card := by
    dsimp [c_card]; positivity
  have hex_children : ∀ s : ℝ, s₀ ≤ s → ∃ ch : Finset (ℝ × ℤ),
      ch.Nonempty ∧
      c_card * s ^ 2 ≤ (ch.card : ℝ) ∧
      (∀ p ∈ ch, 2 * s ≤ p.1 ∧ s₀ ≤ p.1 ∧
        c_min ≤ p.1 * ‖deriv G (p.1 : ℂ)‖ ∧ p.1 * ‖deriv G (p.1 : ℂ)‖ ≤ 8 * (Real.pi + 1) ∧
        MapsTo (fun w : ℂ ↦ G w + (p.2 : ℂ) * (2 * Real.pi * Complex.I))
          (Metric.ball (p.1 : ℂ) (p.1 / 2)) (Metric.ball (s : ℂ) (s / 8))) ∧
      (ch : Set (ℝ × ℤ)).PairwiseDisjoint
        (fun p ↦ (fun w : ℂ ↦ G w + (p.2 : ℂ) * (2 * Real.pi * Complex.I)) ''
          Metric.ball (p.1 : ℂ) (p.1 / 2)) := fun s hs ↦
    exists_children_at_scale hA hC hG_an hG_disj hG_low hG_deriv hG_ray
      ht₀_W₀ ht₀_4a ht₀_2 ht₀_a1 ht₀_a hs
      (hs₀_1024.trans_le hs) (hs₀_re.trans hs) (hs₀_Ke.trans hs) (hs₀_logC.trans hs)
  choose ch hch using hex_children
  refine ⟨s₀, c_min, c_card, fun s ↦ if hs : s₀ ≤ s then ch s hs else ∅,
    hs₀_top, hc_min_pos, hc_card_pos, fun s hs ↦ ?_⟩
  simp only [hs, ↓reduceDIte]
  exact hch s hs

end ChildPacking

end Dynamics
