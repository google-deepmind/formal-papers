module

public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.Complex.Convex

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Analytic Continuation of Generalized Hypergeometric Functions on the Cut Plane

Constructs the single-valued analytic continuation `Hypergeometric.generalizedSlit` of
`{}_{q+1}F_q(a; b; z)` from `‖z‖ < 1` to `Hypergeometric.cutPlane = ℂ \ [1, ∞)`:
- **Cut plane**: `cutPlane`, geometry, unit-disk inclusion, and Möbius slit-mapping lemmas.
- **Euler–Beta recursion**: `generalizedSlit` on `q : ℕ`, Cauchy derivative estimates, `m`-fold
  integration by parts, identity principle in `w`, and `l`-fold `eulerThetaOp` shifts.
- **Transformations & witnesses**: unit-disk agreement, uniqueness, `₂F₁` specialization, Pfaff
  transformation, terminating polynomials, permutation symmetries, and witnesses.

## Main declarations

* `Hypergeometric.cutPlane`, `cutPlane_def`, `mem_cutPlane_iff`,
  `mem_cutPlane_iff_not_real_ge_one`, `isOpen_cutPlane`, `starConvex_zero_cutPlane`,
  `isPreconnected_cutPlane`, `zero_mem_cutPlane`, `ball_subset_cutPlane`,
  `mem_cutPlane_of_norm_lt_one`, `div_sub_one_mem_cutPlane`, `div_sub_one_mem_cutPlane_iff`,
  `div_sub_one_mem_cutPlane_of_norm_lt_one`, `neg_four_mul_div_one_sub_sq_mem_cutPlane`,
  `one_sub_cexp_mul_div_sub_one_mem_cutPlane`.
* `Hypergeometric.generalizedSlit`, `generalizedSlit_zero`, `analyticOnNhd_generalizedSlit`,
  `generalizedSlit_eq_generalized`, `eqOn_generalizedSlit_of_analyticOnNhd`,
  `generalizedSlit_two_one_eq_ordinaryHypergeometric`, `generalizedSlit_pfaff`,
  `generalizedSlit_terminating`, `generalizedSlit_comp_perm_upper`,
  `generalizedSlit_comp_perm_lower`, `generalizedSlit_one_two_two_neg_three`,
  `one_notMem_cutPlane`, `neg_one_mem_cutPlane`.

## References

* Michael A. Baeder, Howard S. Cohl, Hans Volkmer, *Generalizations of generating functions for
  higher continuous hypergeometric orthogonal polynomials in the Askey scheme*, arXiv:1405.1918
  (2014) (source licensed under CC-PDDC).
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory Metric Polynomial Set Topology

namespace Hypergeometric

/-! ### 1. The Cut Complex Plane `cutPlane` and Slit-Mapping Lemmas -/

section CutPlane

/-- The cut complex plane `ℂ \ [1, ∞)`, defined as `{z : ℂ | 1 - z ∈ Complex.slitPlane}`. -/
def cutPlane : Set ℂ := {z : ℂ | 1 - z ∈ Complex.slitPlane}

/-- Definitional expansion of `Hypergeometric.cutPlane`. -/
theorem cutPlane_def : cutPlane = {z : ℂ | 1 - z ∈ Complex.slitPlane} := by rfl

/-- Membership characterization of `Hypergeometric.cutPlane`. -/
@[simp, grind =] theorem mem_cutPlane_iff {z : ℂ} : z ∈ cutPlane ↔ z.re < 1 ∨ z.im ≠ 0 := by
  simp [cutPlane, Complex.mem_slitPlane_iff]

/-- `Hypergeometric.cutPlane` is the complement of the closed ray `[1, ∞) ⊂ ℝ`. -/
theorem mem_cutPlane_iff_not_real_ge_one {z : ℂ} : z ∈ cutPlane ↔ ¬ (1 ≤ z.re ∧ z.im = 0) := by
  rw [mem_cutPlane_iff, not_and_or, not_le]

private lemma mem_cutPlane_iff_one_sub_mem_slitPlane {z : ℂ} :
    z ∈ cutPlane ↔ 1 - z ∈ Complex.slitPlane := by rfl

/-- `Hypergeometric.cutPlane` is open in `ℂ`. -/
theorem isOpen_cutPlane : IsOpen cutPlane := by
  rw [cutPlane_def]; exact Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)

/-- `0` lies in `Hypergeometric.cutPlane`. -/
theorem zero_mem_cutPlane : (0 : ℂ) ∈ cutPlane := by simp

/-- `Hypergeometric.cutPlane` is star-convex at `0` over `ℝ`. -/
theorem starConvex_zero_cutPlane : StarConvex ℝ (0 : ℂ) cutPlane := by
  intro z hz a b ha hb hab
  have h1 := Complex.starConvex_one_slitPlane
    (mem_cutPlane_iff_one_sub_mem_slitPlane.mp hz) ha hb hab
  have h1c : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  have heq : 1 - (a • (0 : ℂ) + b • z) = a • (1 : ℂ) + b • (1 - z) := by
    simp only [smul_zero, zero_add, Complex.real_smul]; linear_combination -h1c
  exact mem_cutPlane_iff_one_sub_mem_slitPlane.mpr (heq ▸ h1)

/-- `Hypergeometric.cutPlane` is preconnected. -/
theorem isPreconnected_cutPlane : IsPreconnected cutPlane :=
  (starConvex_zero_cutPlane.isPathConnected zero_mem_cutPlane).isConnected.isPreconnected

/-- The open unit disk `Metric.ball 0 1` is contained in `Hypergeometric.cutPlane`. -/
theorem ball_subset_cutPlane : Metric.ball (0 : ℂ) 1 ⊆ cutPlane := fun z hz ↦ by
  rw [Metric.mem_ball, dist_zero_right] at hz
  exact mem_cutPlane_iff_one_sub_mem_slitPlane.mpr (by
    simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one (by simpa using hz))

/-- Every `z : ℂ` with `‖z‖ < 1` belongs to `Hypergeometric.cutPlane`. -/
theorem mem_cutPlane_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : z ∈ cutPlane :=
  ball_subset_cutPlane (by simpa using hz)

private lemma ofReal_mul_mem_cutPlane {z : ℂ} (hz : z ∈ cutPlane) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (t : ℂ) * z ∈ cutPlane := by
  simpa [Complex.real_smul] using
    starConvex_zero_cutPlane hz (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

private lemma inv_mem_slitPlane_iff {w : ℂ} :
    w⁻¹ ∈ Complex.slitPlane ↔ w ∈ Complex.slitPlane := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have hns : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
    rw [Complex.mem_slitPlane_iff, Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im,
      div_pos_iff_of_pos_right hns, neg_div, neg_ne_zero, div_ne_zero_iff]; simp [hns.ne']

/-- Away from `z = 1`, the Möbius involution `z ↦ z / (z - 1)` preserves `cutPlane`. -/
theorem div_sub_one_mem_cutPlane_iff {z : ℂ} (hz : z ≠ 1) :
    z / (z - 1) ∈ cutPlane ↔ z ∈ cutPlane := by
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hid : 1 - z / (z - 1) = (1 - z)⁻¹ := by field_simp [hz1]; ring
  rw [mem_cutPlane_iff_one_sub_mem_slitPlane, mem_cutPlane_iff_one_sub_mem_slitPlane, hid,
    inv_mem_slitPlane_iff]

/-- The Möbius map `z ↦ z / (z - 1)` maps `Hypergeometric.cutPlane` into itself. -/
theorem div_sub_one_mem_cutPlane {z : ℂ} (hz : z ∈ cutPlane) : z / (z - 1) ∈ cutPlane :=
  (div_sub_one_mem_cutPlane_iff fun h ↦ by simp [h] at hz).mpr hz

/-- For `‖ρ‖ < 1`, `ρ / (ρ - 1) ∈ Hypergeometric.cutPlane`. -/
theorem div_sub_one_mem_cutPlane_of_norm_lt_one {ρ : ℂ} (hρ : ‖ρ‖ < 1) :
    ρ / (ρ - 1) ∈ cutPlane :=
  div_sub_one_mem_cutPlane (mem_cutPlane_of_norm_lt_one hρ)

/-- Koebe–type slit map: for `‖ρ‖ < 1`, `-4 * ρ / (1 - ρ) ^ 2 ∈ Hypergeometric.cutPlane`. -/
theorem neg_four_mul_div_one_sub_sq_mem_cutPlane {ρ : ℂ} (hρ : ‖ρ‖ < 1) :
    -4 * ρ / (1 - ρ) ^ 2 ∈ cutPlane := by
  have h1ρ : 1 - ρ ≠ 0 := Complex.slitPlane_ne_zero (mem_cutPlane_of_norm_lt_one hρ)
  have hid : 1 - (-4 * ρ / (1 - ρ) ^ 2) = ((1 + ρ) / (1 - ρ)) ^ 2 := by field_simp [h1ρ]; ring
  rw [mem_cutPlane_iff_one_sub_mem_slitPlane, hid]
  set w : ℂ := (1 + ρ) / (1 - ρ)
  have hw_re : 0 < w.re := by
    have hns : 0 < Complex.normSq (1 - ρ) := Complex.normSq_pos.mpr h1ρ
    have hρ2 : Complex.normSq ρ < 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg ρ]
    have hnum : ((1 + ρ) * star (1 - ρ)).re = 1 - Complex.normSq ρ := by
      simp only [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
        zero_add, Complex.star_def, map_sub, map_one, Complex.conj_re, Complex.conj_im,
        Complex.sub_re, Complex.sub_im, Complex.normSq_apply]; ring
    have hw_eq : w = (1 + ρ) * star (1 - ρ) / (Complex.normSq (1 - ρ) : ℂ) := by
      have hmul : (1 - ρ) * star (1 - ρ) = (Complex.normSq (1 - ρ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj', Complex.normSq_eq_norm_sq]; norm_cast
      rw [← hmul, show w = (1 + ρ) * star (1 - ρ) / ((1 - ρ) * star (1 - ρ)) from by
        dsimp only [w]; exact (mul_div_mul_right _ _ (star_ne_zero.mpr h1ρ)).symm]
    rw [hw_eq, Complex.div_ofReal_re, hnum]; exact div_pos (sub_pos.mpr hρ2) hns
  rw [Complex.mem_slitPlane_iff]
  by_cases him : (w ^ 2).im = 0
  · left
    have hpow2 : (w ^ 2).im = 2 * w.re * w.im := by rw [sq, Complex.mul_im]; ring
    have hw_im : w.im = 0 := (mul_eq_zero.mp (hpow2 ▸ him)).resolve_left (by positivity)
    rw [sq, Complex.mul_re, hw_im, mul_zero, sub_zero]; exact mul_pos hw_re hw_re
  · exact Or.inr him

/-- Rotated Möbius slit map: for `‖ρ‖ < 1` and any `φ : ℝ`,
`(1 - Complex.exp (-2 * Complex.I * φ)) * ρ / (ρ - 1) ∈ Hypergeometric.cutPlane`. -/
theorem one_sub_cexp_mul_div_sub_one_mem_cutPlane {ρ : ℂ} (φ : ℝ) (hρ : ‖ρ‖ < 1) :
    (1 - Complex.exp (-2 * Complex.I * φ)) * ρ / (ρ - 1) ∈ cutPlane := by
  have hρ1 : ρ - 1 ≠ 0 := fun h ↦ by rw [sub_eq_zero.mp h, norm_one] at hρ; linarith
  have h1ρ : 1 - ρ ≠ 0 := fun h ↦ hρ1 (by linear_combination -h)
  have hid : 1 - (1 - Complex.exp (-2 * Complex.I * φ)) * ρ / (ρ - 1) =
      (1 - Complex.exp (-2 * Complex.I * φ) * ρ) / (1 - ρ) := by field_simp [hρ1, h1ρ]; ring
  rw [mem_cutPlane_iff_one_sub_mem_slitPlane, hid]
  have hre1 : 0 < (1 - ρ).re := by
    have := Complex.re_le_norm ρ; rw [Complex.sub_re, Complex.one_re]; linarith
  have hexp_norm : ‖Complex.exp (-2 * Complex.I * φ)‖ = 1 := by
    rw [show (-2 * Complex.I * (φ : ℂ)) = ((-2 * φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hre2 : 0 < (1 - Complex.exp (-2 * Complex.I * φ) * ρ).re := by
    have hnorm : ‖Complex.exp (-2 * Complex.I * φ) * ρ‖ < 1 := by
      rw [norm_mul, hexp_norm, one_mul]; exact hρ
    have := Complex.re_le_norm (Complex.exp (-2 * Complex.I * φ) * ρ)
    rw [Complex.sub_re, Complex.one_re]; linarith
  exact TauCeti.div_mem_slitPlane_of_re_pos hre1 hre2

end CutPlane

open scoped Nat

/-! ### 2. Analyticity Helpers, Leibniz Derivatives, and Euler Differential Shift -/

section AnalyticHelpers

private lemma differentiable_ascPochhammer (k : ℕ) :
    Differentiable ℂ (fun w : ℂ ↦ (ascPochhammer ℂ k).eval w) := by
  induction k with
  | zero => simp [differentiable_const]
  | succ k ih =>
    simp_rw [ascPochhammer_succ_eval]; exact ih.mul (differentiable_id.add_const _)

private lemma ascPochhammer_eval_ne_zero {z : ℂ} (hz : ∀ n : ℕ, z + (n : ℂ) ≠ 0) (k : ℕ) :
    (ascPochhammer ℂ k).eval z ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨j, _, hj⟩
  exact hz j (by linear_combination hj)

private lemma analyticOnNhd_iteratedDeriv {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U)
    (r : ℕ) : AnalyticOnNhd ℂ (iteratedDeriv r f) U := by
  induction r with
  | zero => simpa using hf
  | succ r ih => intro z hz; rw [iteratedDeriv_succ]; exact (ih z hz).deriv

private lemma analyticOnNhd_integral_Ioo_of_bound {U : Set ℂ} (hU : IsOpen U) (F : ℂ → ℝ → ℂ)
    (hF_diff : ∀ p₀ ∈ U, ∃ δ > 0, Metric.ball p₀ (2 * δ) ⊆ U ∧
      (∀ p ∈ Metric.ball p₀ (2 * δ), ContinuousOn (F p) (Set.Ioo 0 1)) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableOn ℂ (fun p ↦ F p t) (Metric.ball p₀ (2 * δ))) ∧
      ∃ B : ℝ → ℝ, IntegrableOn B (Set.Ioo (0 : ℝ) 1) volume ∧
        ∀ p ∈ Metric.ball p₀ (2 * δ), ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖F p t‖ ≤ B t) :
    AnalyticOnNhd ℂ (fun p : ℂ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, F p t) U := by
  refine DifferentiableOn.analyticOnNhd (fun p₀ hp₀ ↦ ?_) hU
  obtain ⟨δ, hδ, _, hcont, hdiff, B, hB_int, hB⟩ := hF_diff p₀ hp₀
  have hp₀_ball : p₀ ∈ Metric.ball p₀ (2 * δ) := Metric.mem_ball_self (by positivity)
  have hF_meas :
      ∀ᶠ p in 𝓝 p₀, AEStronglyMeasurable (F p) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    filter_upwards [Metric.ball_mem_nhds p₀ (by linarith : 0 < 2 * δ)] with p hp
    exact (hcont p hp).aestronglyMeasurable measurableSet_Ioo
  have hF_int : Integrable (F p₀) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    hB_int.mono' ((hcont p₀ hp₀_ball).aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Eventually.of_forall fun t ht ↦ hB p₀ hp₀_ball t ht))
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (by linarith : 0 < δ)
  have hF'_meas : AEStronglyMeasurable (fun t : ℝ ↦ deriv (fun p ↦ F p t) p₀)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    let seq : ℕ → ℝ → ℂ := fun n t ↦ (((n + N₀ + 1 : ℕ) : ℝ) : ℂ) *
      (F (p₀ + ((((n + N₀ + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) t - F p₀ t)
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := seq) (fun n : ℕ ↦ ?_)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht ↦ ?_))
    · have hdist : p₀ + ((((n + N₀ + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) ∈ Metric.ball p₀ (2 * δ) := by
        rw [Metric.mem_ball, dist_self_add_left, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        have hle : ((n + N₀ + 1 : ℕ) : ℝ)⁻¹ ≤ ((N₀ : ℝ) + 1)⁻¹ := by gcongr; push_cast; linarith
        rw [one_div] at hN₀; linarith
      exact (continuousOn_const.mul ((hcont _ hdist).sub (hcont p₀ hp₀_ball))).aestronglyMeasurable
        measurableSet_Ioo
    · have hslope := hasDerivAt_iff_tendsto_slope_zero.mp ((hdiff t ht p₀ hp₀_ball).differentiableAt
        (Metric.isOpen_ball.mem_nhds hp₀_ball)).hasDerivAt
      have hinv : Tendsto (fun n : ℕ ↦ ((((n + N₀ + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ))
          atTop (𝓝[≠] (0 : ℂ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (.of_forall fun n ↦
          Complex.ofReal_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))))
        have hcomp := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (N₀ + 1))))
        rwa [Complex.ofReal_zero] at hcomp
      refine (hslope.comp hinv).congr fun n ↦ ?_
      simp only [seq, Function.comp_apply, smul_eq_mul, ← Complex.ofReal_inv, inv_inv]
  have hderiv_bound : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ∀ p ∈ Metric.ball p₀ δ,
      ‖deriv (fun q ↦ F q t) p‖ ≤ B t / δ :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht p hp ↦ by
      have hsub_cl : Metric.closedBall p δ ⊆ Metric.ball p₀ (2 * δ) := fun q hq ↦ by
        rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hq; rw [Metric.mem_ball] at hp
        linarith [dist_triangle q p p₀]
      have hdc : DiffContOnCl ℂ (fun q ↦ F q t) (Metric.ball p δ) :=
        DifferentiableOn.diffContOnCl fun q hq ↦ by
          rw [closure_ball p hδ.ne'] at hq
          exact ((hdiff t ht q (hsub_cl hq)).differentiableAt
            (Metric.isOpen_ball.mem_nhds (hsub_cl hq))).differentiableWithinAt
      exact norm_deriv_le_of_forall_mem_sphere_norm_le hδ hdc fun q hq ↦
        hB q (hsub_cl (Metric.sphere_subset_closedBall hq)) t ht)
  have hdiff_all : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ∀ p ∈ Metric.ball p₀ δ,
      HasDerivAt (fun q ↦ F q t) (deriv (fun q ↦ F q t) p) p :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht p hp ↦
      ((hdiff t ht p (Metric.ball_subset_ball (by linarith) hp)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hp))).hasDerivAt)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds p₀ hδ)
    hF_meas hF_int hF'_meas hderiv_bound (hB_int.div_const δ)
    hdiff_all).2.differentiableAt.differentiableWithinAt

private lemma iteratedDeriv_one_sub_cpow (γ : ℂ) (k : ℕ) {s : ℂ}
    (hs : 1 - s ∈ Complex.slitPlane) :
    iteratedDeriv k (fun u : ℂ ↦ (1 - u) ^ γ) s =
      (ascPochhammer ℂ k).eval (-γ) * (1 - s) ^ (γ - (k : ℂ)) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    have hev : iteratedDeriv k (fun u : ℂ ↦ (1 - u) ^ γ) =ᶠ[𝓝 s]
        fun u ↦ (ascPochhammer ℂ k).eval (-γ) * (1 - u) ^ (γ - (k : ℂ)) := by
      filter_upwards [isOpen_cutPlane.mem_nhds hs] with u hu using ih hu
    have hder : HasDerivAt (fun u : ℂ ↦ (1 - u) ^ (γ - (k : ℂ)))
        ((γ - (k : ℂ)) * (1 - s) ^ (γ - (k : ℂ) - 1) * (-1)) s :=
      ((Complex.hasStrictDerivAt_cpow_const (c := γ - (k : ℂ)) hs).hasDerivAt).comp s
        (by simpa using (hasDerivAt_id s).const_sub (1 : ℂ))
    rw [iteratedDeriv_succ, hev.deriv_eq, (hder.const_mul _).deriv, ascPochhammer_succ_eval,
      Nat.cast_succ, show γ - ((k : ℂ) + 1) = γ - (k : ℂ) - 1 by ring]; ring

private lemma iteratedDeriv_comp_mul_right {G : ℂ → ℂ} (hG : AnalyticOnNhd ℂ G cutPlane)
    (r : ℕ) {z s : ℂ} (hsz : s * z ∈ cutPlane) :
    iteratedDeriv r (fun u : ℂ ↦ G (u * z)) s = z ^ r * iteratedDeriv r G (s * z) := by
  induction r generalizing G s with
  | zero => simp
  | succ r ih =>
    have hopen : IsOpen {u : ℂ | u * z ∈ cutPlane} :=
      isOpen_cutPlane.preimage (continuous_id.mul continuous_const)
    have hev : deriv (fun u : ℂ ↦ G (u * z)) =ᶠ[𝓝 s] fun u ↦ z * deriv G (u * z) := by
      filter_upwards [hopen.mem_nhds hsz] with u hu
      have hd : HasDerivAt (fun v : ℂ ↦ G (v * z)) (deriv G (u * z) * z) u :=
        ((hG (u * z) hu).differentiableAt.hasDerivAt).comp u
          (by simpa using (hasDerivAt_id u).mul_const z)
      rw [hd.deriv, mul_comm]
    have hG1 : AnalyticOnNhd ℂ (deriv G) cutPlane := fun w hw ↦ (hG w hw).deriv
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq, iteratedDeriv_const_mul_field,
      ih hG1 hsz, ← iteratedDeriv_succ', pow_succ', mul_assoc]

private lemma nonResonantLower_snoc {q : ℕ} {b' : Fin q → ℂ}
    (hb' : ∀ j : Fin q, ∀ n : ℕ, b' j + (n : ℂ) ≠ 0) {γ : ℂ} (hγ : ∀ n : ℕ, γ + (n : ℂ) ≠ 0) :
    NonResonantLower (Fin.snoc b' γ) := fun j n ↦
  Fin.lastCases (by simpa using hγ n) (fun i ↦ by simpa using hb' i n) j

private def eulerShiftStep (γ : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  γ⁻¹ * (eulerThetaOp f z + γ * f z)

private def applyEulerShift : ℕ → ℂ → (ℂ → ℂ) → (ℂ → ℂ)
  | 0, _, f => f
  | k + 1, γ, f => eulerShiftStep γ (applyEulerShift k (γ + 1) f)

private lemma analyticOnNhd_applyEulerShift (k : ℕ) (γ : ℂ) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f cutPlane) : AnalyticOnNhd ℂ (applyEulerShift k γ f) cutPlane := by
  induction k generalizing γ f with
  | zero => exact hf
  | succ k ih =>
    intro z hz; have hg := ih (γ + 1) hf z hz
    exact analyticAt_const.mul ((analyticAt_eulerThetaOp hg).add (analyticAt_const.mul hg))

private lemma prod_snoc_ascPochhammer {q : ℕ} (v : Fin q → ℂ) (x : ℂ) (k : ℕ) :
    ∏ i : Fin (q + 1), (ascPochhammer ℂ k).eval (Fin.snoc v x i) =
      (∏ i : Fin q, (ascPochhammer ℂ k).eval (v i)) * (ascPochhammer ℂ k).eval x := by
  rw [Fin.prod_univ_castSucc]; simp

private lemma applyEulerShift_eq_generalized {q : ℕ} (a : Fin (q + 2) → ℂ) {b' : Fin q → ℂ}
    (hb' : ∀ j : Fin q, ∀ n : ℕ, b' j + (n : ℂ) ≠ 0) (k : ℕ) {γ : ℂ}
    (hγ : ∀ n : ℕ, γ + (n : ℂ) ≠ 0) {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, ‖z‖ < 1 → f z = generalized a (Fin.snoc b' (γ + (k : ℂ))) z)
    {z : ℂ} (hz : ‖z‖ < 1) :
    applyEulerShift k γ f z = generalized a (Fin.snoc b' γ) z := by
  induction k generalizing γ z with
  | zero => dsimp only [applyEulerShift]; simpa using hf z hz
  | succ k ih =>
    have hγ1 : ∀ n : ℕ, (γ + 1) + (n : ℂ) ≠ 0 := fun n ↦ by
      simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hγ (n + 1)
    have hg_eq : ∀ w : ℂ, ‖w‖ < 1 →
        applyEulerShift k (γ + 1) f w = generalized a (Fin.snoc b' (γ + 1)) w := fun w hw ↦
      ih hγ1 (fun u hu ↦ by
        rw [hf u hu, show (γ + 1 : ℂ) + (k : ℂ) = γ + ((k + 1 : ℕ) : ℂ) by push_cast; ring]) hw
    let g := applyEulerShift k (γ + 1) f
    have hev : g =ᶠ[𝓝 z] generalized a (Fin.snoc b' (γ + 1)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : ℂ) 1 by
        simpa [Metric.mem_ball, dist_zero_right] using hz)] with w hw
      rw [Metric.mem_ball, dist_zero_right] at hw; exact hg_eq w hw
    have hstep_eq : eulerShiftStep γ g z =
        γ⁻¹ * evalThetaOp (X + C γ) (generalized a (Fin.snoc b' (γ + 1))) z := by
      dsimp only [eulerShiftStep]
      rw [evalThetaOp_add, evalThetaOp_X, evalThetaOp_C,
        eulerThetaOp_congr_of_eventuallyEq hev, hev.eq_of_nhds]
    have hsum_theta := (hasSum_evalThetaOp_pow_series (X + C γ) (fun w hw ↦
      hasSum_generalized_of_norm_lt_one (le_refl (q + 2)) a (nonResonantLower_snoc hb' hγ1) hw)
      hz).mul_left γ⁻¹
    have hsum_gen :=
      hasSum_generalized_of_norm_lt_one (le_refl (q + 2)) a (nonResonantLower_snoc hb' hγ) hz
    change eulerShiftStep γ g z = generalized a (Fin.snoc b' γ) z
    rw [hstep_eq]; refine hsum_theta.unique (hsum_gen.congr_fun fun m ↦ ?_)
    have hpoch_rel : γ * (ascPochhammer ℂ m).eval (γ + 1) =
        (ascPochhammer ℂ m).eval γ * (γ + (m : ℂ)) := by
      have h1 : (ascPochhammer ℂ (m + 1)).eval γ = γ * (ascPochhammer ℂ m).eval (γ + 1) := by
        have hX : (X + 1 : ℂ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℂ) := by simp
        rw [ascPochhammer_succ_left, eval_mul, eval_X, hX, ascPochhammer_eval_comp]; simp
      rw [← h1, ascPochhammer_succ_eval]
    have hden_b' : (∏ j : Fin q, (ascPochhammer ℂ m).eval (b' j)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun j _ ↦ ascPochhammer_eval_ne_zero (hb' j) m
    simp only [eval_add, eval_X, eval_C, generalizedCoeff_def, one_pow, mul_one]
    rw [prod_snoc_ascPochhammer b' γ, prod_snoc_ascPochhammer b' (γ + 1)]
    field_simp [show γ ≠ 0 by simpa using hγ 0, hγ m, ascPochhammer_eval_ne_zero hγ1 m,
      ascPochhammer_eval_ne_zero hγ m, hden_b', Nat.cast_ne_zero.mpr m.factorial_ne_zero]
    linear_combination -((∏ i : Fin (q + 2), (ascPochhammer ℂ m).eval (a i)) * z ^ m * hpoch_rel)

end AnalyticHelpers

/-! ### 3. Recursive Euler–Beta Continuation `generalizedSlit` -/

section GeneralizedSlit

private def eulerLeibnizKernel (m : ℕ) (β' : ℂ) (G : ℂ → ℂ) (w z : ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (m + 1),
    (m.choose k : ℂ) * (ascPochhammer ℂ k).eval (w + 1 - β') *
      ((1 - t : ℝ) : ℂ) ^ (β' - w - 1 - (k : ℂ)) *
      (z ^ (m - k) * iteratedDeriv (m - k) G ((t : ℂ) * z))

private def eulerBetaStep (m : ℕ) (β' : ℂ) (G : ℂ → ℂ) (w z : ℂ) : ℂ :=
  ((-1 : ℂ) ^ m * Complex.Gamma β' / (Complex.Gamma (w + m) * Complex.Gamma (β' - w))) *
    ∫ t in Set.Ioo (0 : ℝ) 1, (t : ℂ) ^ (w + m - 1) * eulerLeibnizKernel m β' G w z t

private lemma ne_neg_natCast_of_re_pos {w : ℂ} (hw : 0 < w.re) (n : ℕ) : w ≠ -(n : ℂ) := by
  intro h; have hre : w.re = -(n : ℝ) := by simpa using congrArg Complex.re h
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma add_natCast_ne_zero_of_re_pos {w : ℂ} (hw : 0 < w.re) (n : ℕ) :
    w + (n : ℂ) ≠ 0 := by
  intro h; exact ne_neg_natCast_of_re_pos hw n (by linear_combination h)

private lemma integrableOn_rpow_sub_one {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1)) (Set.Ioo (0 : ℝ) 1) volume := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  exact intervalIntegral.intervalIntegrable_rpow' (by linarith)

private lemma exists_ball_cutPlane_segment {z₀ : ℂ} (hz₀ : z₀ ∈ cutPlane) :
    ∃ r > 0, ∀ z ∈ Metric.ball z₀ r, ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * z ∈ cutPlane := by
  let f : ℝ → ℂ := fun t ↦ (t : ℂ) * z₀
  have hK_sub : f '' Set.Icc (0 : ℝ) 1 ⊆ cutPlane := by
    rintro _ ⟨t, ht, rfl⟩; exact ofReal_mul_mem_cutPlane hz₀ ht.1 ht.2
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    (isCompact_Icc.image (by fun_prop : Continuous f)).exists_thickening_subset_open
      isOpen_cutPlane hK_sub
  refine ⟨r, hr_pos, fun z hz t ht ↦ hr_sub ?_⟩
  rw [Metric.mem_thickening_iff]
  refine ⟨f t, ⟨t, ht, rfl⟩, ?_⟩
  rw [dist_eq_norm, show (t : ℂ) * z - f t = (t : ℂ) * (z - z₀) by simp [f]; ring,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
  rw [Metric.mem_ball, dist_eq_norm] at hz
  calc t * ‖z - z₀‖ ≤ 1 * ‖z - z₀‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
    _ < r := by rwa [one_mul]

private lemma continuousOn_t_pow_eulerLeibnizKernel {k : ℕ} {β' w z : ℂ} {G : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G cutPlane) (hz : z ∈ cutPlane) :
    ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (w + (k : ℂ) - 1) * eulerLeibnizKernel k β' G w z t)
      (Set.Ioo (0 : ℝ) 1) := by
  have hpow : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (w + (k : ℂ) - 1)) (Set.Ioo (0 : ℝ) 1) :=
    continuousOn_of_forall_continuousAt fun t ht ↦
      Complex.continuousAt_ofReal_cpow_const t _ (Or.inr ht.1.ne')
  refine hpow.mul (continuousOn_finsetSum (Finset.range (k + 1)) fun j _ ↦ ?_)
  have h1t : ContinuousOn (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (β' - w - 1 - (j : ℂ)))
      (Set.Ioo (0 : ℝ) 1) :=
    continuousOn_of_forall_continuousAt fun t ht ↦
      (Complex.continuousAt_ofReal_cpow_const (1 - t) _
        (Or.inr (sub_pos.mpr ht.2).ne')).comp (by fun_prop)
  have hG_t : ContinuousOn (fun t : ℝ ↦ iteratedDeriv (k - j) G ((t : ℂ) * z))
      (Set.Ioo (0 : ℝ) 1) :=
    (analyticOnNhd_iteratedDeriv hG (k - j)).continuousOn.comp (by fun_prop) fun t ht ↦
      ofReal_mul_mem_cutPlane hz ht.1.le ht.2.le
  exact (continuousOn_const.mul h1t).mul (continuousOn_const.mul hG_t)

private lemma norm_one_sub_cpow_le_one {k m : ℕ} (hk : k ≤ m) {β' w : ℂ}
    (hw_hi : w.re ≤ β'.re - (m : ℝ) - 1) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ‖((1 - t : ℝ) : ℂ) ^ (β' - w - 1 - (k : ℂ))‖ ≤ 1 := by
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
  rw [Complex.norm_cpow_eq_rpow_re_of_pos h1t_pos]
  simp only [Complex.sub_re, Complex.one_re, Complex.natCast_re]
  have hk_real : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
  exact Real.rpow_le_one h1t_pos.le (by linarith [ht.1]) (by linarith)

private lemma exists_bound_Q_eulerLeibnizKernel {z : ℂ} (hz : z ∈ cutPlane) {G : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G cutPlane) (k : ℕ) :
    ∃ Ct ≥ 0, ∀ j ∈ Finset.range (k + 1), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖z ^ (k - j) * iteratedDeriv (k - j) G ((t : ℂ) * z)‖ ≤ Ct := by
  let S_t : ℝ → ℝ := fun t ↦ ∑ j ∈ Finset.range (k + 1),
    ‖z ^ (k - j) * iteratedDeriv (k - j) G ((t : ℂ) * z)‖
  have hS_cont : ContinuousOn S_t (Set.Icc (0 : ℝ) 1) :=
    continuousOn_finsetSum (Finset.range (k + 1)) fun j _ ↦ ContinuousOn.norm
      (continuousOn_const.mul ((analyticOnNhd_iteratedDeriv hG (k - j)).continuousOn.comp
        (by fun_prop) fun t ht ↦ ofReal_mul_mem_cutPlane hz ht.1 ht.2))
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by simp⟩ hS_cont
  exact ⟨max (S_t t_max) 0, le_max_right _ _, fun j hj t ht ↦
    (Finset.single_le_sum (fun i _ ↦
      norm_nonneg (z ^ (k - i) * iteratedDeriv (k - i) G ((t : ℂ) * z))) hj).trans
      ((ht_max ht).trans (le_max_left _ _))⟩

private lemma norm_eulerLeibnizKernel_le_sum {k m : ℕ} (hk : k ≤ m) {β' w z : ℂ} {G : ℂ → ℂ}
    (hw_hi : w.re ≤ β'.re - (m : ℝ) - 1) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {Cw Ct : ℝ}
    (hCw : 0 ≤ Cw) (hP : ∀ j ∈ Finset.range (k + 1),
      ‖(k.choose j : ℂ) * (ascPochhammer ℂ j).eval (w + 1 - β')‖ ≤ Cw)
    (hQ : ∀ j ∈ Finset.range (k + 1), ‖z ^ (k - j) * iteratedDeriv (k - j) G ((t : ℂ) * z)‖ ≤ Ct) :
    ‖eulerLeibnizKernel k β' G w z t‖ ≤ ((k + 1 : ℕ) : ℝ) * (Cw * Ct) := by
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _j ∈ Finset.range (k + 1), Cw * Ct := Finset.sum_le_sum fun j hj ↦ by
        have h1t := norm_one_sub_cpow_le_one ((Nat.lt_succ_iff.mp (mem_range.mp hj)).trans hk)
          hw_hi ht
        rw [norm_mul, norm_mul]
        calc _ ≤ (Cw * 1) * Ct := mul_le_mul (mul_le_mul (hP j hj) h1t (norm_nonneg _) hCw)
                (hQ j hj) (norm_nonneg _) (mul_nonneg hCw zero_le_one)
          _ = Cw * Ct := by ring
    _ = ((k + 1 : ℕ) : ℝ) * (Cw * Ct) := by simp

private lemma analyticOnNhd_eulerBetaStep_z {m : ℕ} {β' w : ℂ} {G : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G cutPlane) (hw_lo : -(m : ℝ) < w.re)
    (hw_hi : w.re < β'.re - (m : ℝ) - 1) :
    AnalyticOnNhd ℂ (fun z ↦ eulerBetaStep m β' G w z) cutPlane := by
  refine analyticOnNhd_const.mul (analyticOnNhd_integral_Ioo_of_bound isOpen_cutPlane
    (fun z t ↦ (t : ℂ) ^ (w + m - 1) * eulerLeibnizKernel m β' G w z t) fun z₀ hz₀ ↦ ?_)
  obtain ⟨r, hr, hseg⟩ := exists_ball_cutPlane_segment hz₀
  set δ : ℝ := r / 3 with hδ_def; have hδ : 0 < δ := by positivity
  have h2δ_r : 2 * δ < r := by rw [hδ_def]; linarith
  have h2δ_sub : Metric.ball z₀ (2 * δ) ⊆ cutPlane := fun z hz ↦ by
    simpa using hseg z (Metric.ball_subset_ball h2δ_r.le hz) 1 ⟨zero_le_one, le_rfl⟩
  have hcl_sub : ∀ q ∈ Metric.closedBall z₀ (2 * δ) ×ˢ Set.Icc (0 : ℝ) 1,
      (q.2 : ℂ) * q.1 ∈ cutPlane := fun q hq ↦
    hseg q.1 (by rw [Metric.mem_ball]; have := Metric.mem_closedBall.mp hq.1; linarith) q.2 hq.2
  have hdiff_z : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableOn ℂ
      (fun z ↦ (t : ℂ) ^ (w + m - 1) * eulerLeibnizKernel m β' G w z t)
      (Metric.ball z₀ (2 * δ)) := fun t ht z hz ↦
    (DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun k _ ↦
      (differentiableAt_const _).mul ((differentiableAt_pow (m - k)).mul
        (AnalyticAt.comp (g := iteratedDeriv (m - k) G) (f := fun q ↦ (t : ℂ) * q)
          ((analyticOnNhd_iteratedDeriv hG (m - k)) ((t : ℂ) * z)
            (hseg z (Metric.ball_subset_ball h2δ_r.le hz) t ⟨ht.1.le, ht.2.le⟩))
          (analyticAt_const.mul analyticAt_id)).differentiableAt)) _).differentiableWithinAt
  let Φ : ℂ × ℝ → ℝ := fun q ↦ ∑ k ∈ Finset.range (m + 1),
    ‖(m.choose k : ℂ) * (ascPochhammer ℂ k).eval (w + 1 - β')‖ *
      ‖q.1 ^ (m - k) * iteratedDeriv (m - k) G ((q.2 : ℂ) * q.1)‖
  have hΦ_cont : ContinuousOn Φ (Metric.closedBall z₀ (2 * δ) ×ˢ Set.Icc (0 : ℝ) 1) :=
    continuousOn_finsetSum (Finset.range (m + 1)) fun k _ ↦ continuousOn_const.mul
      (ContinuousOn.norm ((continuous_fst.pow (m - k)).continuousOn.mul
        ((analyticOnNhd_iteratedDeriv hG (m - k)).continuousOn.comp (by fun_prop) hcl_sub)))
  obtain ⟨q_max, _, hq_max⟩ := ((isCompact_closedBall z₀ (2 * δ)).prod isCompact_Icc).exists_isMaxOn
    ⟨(z₀, 0), ⟨Metric.mem_closedBall_self (by positivity), by simp⟩⟩ hΦ_cont
  set C : ℝ := max (Φ q_max) 0
  refine ⟨δ, hδ, h2δ_sub, fun z hz ↦ continuousOn_t_pow_eulerLeibnizKernel hG (h2δ_sub hz),
    hdiff_z, fun t ↦ C * t ^ (w.re + (m : ℝ) - 1),
    (integrableOn_rpow_sub_one (by linarith : 0 < w.re + (m : ℝ))).const_mul C, fun z hz t ht ↦ ?_⟩
  have hle : Φ (z, t) ≤ Φ q_max := hq_max ⟨Metric.ball_subset_closedBall hz, ⟨ht.1.le, ht.2.le⟩⟩
  have hkern : ‖eulerLeibnizKernel m β' G w z t‖ ≤ C := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk ↦ ?_).trans
      (hle.trans (le_max_left _ _)))
    have h1t := norm_one_sub_cpow_le_one (Nat.lt_succ_iff.mp (mem_range.mp hk)) hw_hi.le ht
    rw [norm_mul, norm_mul]
    calc _ ≤ ‖(m.choose k : ℂ) * (ascPochhammer ℂ k).eval (w + 1 - β')‖ * 1 *
            ‖z ^ (m - k) * iteratedDeriv (m - k) G ((t : ℂ) * z)‖ := by gcongr
      _ = _ := by rw [mul_one]
  dsimp only; rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
  simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
  rw [mul_comm C]; exact mul_le_mul_of_nonneg_left hkern (Real.rpow_nonneg ht.1.le _)

private lemma analyticOnNhd_eulerBetaStep_w {m : ℕ} {β' z : ℂ} {G : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G cutPlane) (hz : z ∈ cutPlane) :
    AnalyticOnNhd ℂ (fun w ↦ eulerBetaStep m β' G w z)
      {w : ℂ | -(m : ℝ) < w.re ∧ w.re < β'.re - (m : ℝ) - 1} := by
  let S : Set ℂ := {w : ℂ | -(m : ℝ) < w.re ∧ w.re < β'.re - (m : ℝ) - 1}
  have hS_open : IsOpen S := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hpre : AnalyticOnNhd ℂ (fun w : ℂ ↦ (-1 : ℂ) ^ m * Complex.Gamma β' /
      (Complex.Gamma (w + m) * Complex.Gamma (β' - w))) S :=
    DifferentiableOn.analyticOnNhd (fun w hw ↦ by
      have hwm : 0 < (w + m).re := by rw [Complex.add_re, Complex.natCast_re]; linarith [hw.1]
      have hβw : 0 < (β' - w).re := by
        rw [Complex.sub_re]; linarith [hw.2, show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity]
      exact ((differentiableAt_const _).div
        (((Complex.differentiableAt_Gamma _ (ne_neg_natCast_of_re_pos hwm)).comp w
            (differentiableAt_id.add_const _)).mul
          ((Complex.differentiableAt_Gamma _ (ne_neg_natCast_of_re_pos hβw)).comp w
            ((differentiableAt_const _).sub differentiableAt_id)))
        (mul_ne_zero (Complex.Gamma_ne_zero (ne_neg_natCast_of_re_pos hwm))
          (Complex.Gamma_ne_zero (ne_neg_natCast_of_re_pos hβw)))).differentiableWithinAt) hS_open
  refine hpre.mul (analyticOnNhd_integral_Ioo_of_bound hS_open
    (fun w t ↦ (t : ℂ) ^ (w + m - 1) * eulerLeibnizKernel m β' G w z t) fun w₀ hw₀ ↦ ?_)
  set dist_w : ℝ := min (w₀.re + (m : ℝ)) ((β'.re - (m : ℝ) - 1) - w₀.re) with hdw_def
  have hdist_pos : 0 < dist_w := lt_min (by linarith [hw₀.1]) (by linarith [hw₀.2])
  set δ : ℝ := dist_w / 3 with hδ_def; have hδ : 0 < δ := by positivity
  set a : ℝ := w₀.re - 2 * δ with ha_def; set b : ℝ := w₀.re + 2 * δ with hb_def
  have h2δ_dw : 2 * δ < dist_w := by rw [hδ_def]; linarith
  have ha_gt : -(m : ℝ) < a := by
    have := min_le_left (w₀.re + (m : ℝ)) ((β'.re - (m : ℝ) - 1) - w₀.re)
    rw [← hdw_def] at this; linarith [ha_def]
  have hb_lt : b < β'.re - (m : ℝ) - 1 := by
    have := min_le_right (w₀.re + (m : ℝ)) ((β'.re - (m : ℝ) - 1) - w₀.re)
    rw [← hdw_def] at this; linarith [hb_def]
  have h2δ_sub : Metric.ball w₀ (2 * δ) ⊆ S := fun w hw ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hre := abs_lt.mp
      (by simpa [Complex.sub_re] using (Complex.abs_re_le_norm (w - w₀)).trans_lt hw)
    exact ⟨by linarith [hre.1], by linarith [hre.2]⟩
  have hdiff_w : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableOn ℂ
      (fun w : ℂ ↦ (t : ℂ) ^ (w + (m : ℂ) - 1) * eulerLeibnizKernel m β' G w z t)
      (Metric.ball w₀ (2 * δ)) := fun t ht w _ ↦
    ((DifferentiableAt.const_cpow ((differentiableAt_id.add_const (m : ℂ)).sub_const 1)
        (Or.inl (Complex.slitPlane_ne_zero (Complex.ofReal_mem_slitPlane.mpr ht.1)))).mul
      (DifferentiableAt.fun_sum fun k _ ↦ (((differentiableAt_const _).mul
        (((differentiable_ascPochhammer k).comp ((differentiable_id.add_const 1).sub_const β'))
          w)).mul (DifferentiableAt.const_cpow
          ((((differentiableAt_const β').sub differentiableAt_id).sub_const 1).sub_const (k : ℂ))
          (Or.inl (Complex.slitPlane_ne_zero (Complex.ofReal_mem_slitPlane.mpr
            (sub_pos.mpr ht.2)))))).mul (differentiableAt_const _))).differentiableWithinAt
  let P_norm : ℕ → ℂ → ℝ := fun k w ↦ ‖(m.choose k : ℂ) * (ascPochhammer ℂ k).eval (w + 1 - β')‖
  obtain ⟨Cw, hCw, hCw_le⟩ : ∃ Cw ≥ 0, ∀ k ∈ Finset.range (m + 1),
      ∀ w ∈ Metric.closedBall w₀ (2 * δ), P_norm k w ≤ Cw := by
    let S_w : ℂ → ℝ := fun w ↦ ∑ k ∈ Finset.range (m + 1), P_norm k w
    have hS_cont : Continuous S_w := continuous_finsetSum _ fun k _ ↦ (continuous_const.mul
      ((differentiable_ascPochhammer k).continuous.comp
        ((continuous_id.add continuous_const).sub continuous_const))).norm
    obtain ⟨w_max, _, hw_max⟩ := (isCompact_closedBall w₀ (2 * δ)).exists_isMaxOn
      ⟨w₀, Metric.mem_closedBall_self (by positivity)⟩ hS_cont.continuousOn
    exact ⟨max (S_w w_max) 0, le_max_right _ _, fun k hk w hw ↦
      (Finset.single_le_sum (fun j _ ↦ show 0 ≤ P_norm j w from norm_nonneg _) hk).trans
        ((hw_max hw).trans (le_max_left _ _))⟩
  obtain ⟨Ct, _, hCt_le⟩ := exists_bound_Q_eulerLeibnizKernel hz hG m
  set C : ℝ := ((m + 1 : ℕ) : ℝ) * (Cw * Ct)
  refine ⟨δ, hδ, h2δ_sub, fun _ _ ↦ continuousOn_t_pow_eulerLeibnizKernel hG hz, hdiff_w,
    fun t ↦ C * t ^ (a + (m : ℝ) - 1),
    (integrableOn_rpow_sub_one (by linarith : 0 < a + (m : ℝ))).const_mul C, fun w hw t ht ↦ ?_⟩
  have hw_re : a ≤ w.re ∧ w.re ≤ b := by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hre := abs_le.mp ((Complex.abs_re_le_norm _).trans hw.le)
    rw [Complex.sub_re] at hre; exact ⟨by linarith [ha_def], by linarith [hb_def]⟩
  have ht_pow : ‖(t : ℂ) ^ (w + m - 1)‖ ≤ t ^ (a + (m : ℝ) - 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
    exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by linarith)
  have hkern := norm_eulerLeibnizKernel_le_sum le_rfl (by linarith : w.re ≤ β'.re - (m : ℝ) - 1) ht
    hCw (fun k hk ↦ hCw_le k hk w (Metric.ball_subset_closedBall hw))
    (fun k hk ↦ hCt_le k hk t ⟨ht.1.le, ht.2.le⟩)
  dsimp only; rw [norm_mul, mul_comm C]
  exact mul_le_mul ht_pow hkern (norm_nonneg _) (Real.rpow_nonneg ht.1.le _)

private lemma iteratedDeriv_euler_phi {β' w z : ℂ} {G : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G cutPlane) (hz : z ∈ cutPlane)
    (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ht1 : t < 1) :
    iteratedDeriv k (fun u : ℂ ↦ (1 - u) ^ (β' - w - 1) * G (u * z)) (t : ℂ) =
      eulerLeibnizKernel k β' G w z t := by
  have h1t_slit : 1 - (t : ℂ) ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_mem_slitPlane]
    exact sub_pos.mpr ht1
  have htz : (t : ℂ) * z ∈ cutPlane := ofReal_mul_mem_cutPlane hz ht.1 ht.2
  have hcd1 : ContDiffAt ℂ k (fun u : ℂ ↦ (1 - u) ^ (β' - w - 1)) (t : ℂ) :=
    ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const h1t_slit).contDiffAt
  have hcd2 : ContDiffAt ℂ k (fun u : ℂ ↦ G (u * z)) (t : ℂ) :=
    (AnalyticAt.comp (g := G) (f := fun u : ℂ ↦ u * z)
      (hG ((t : ℂ) * z) htz) (analyticAt_id.mul analyticAt_const)).contDiffAt
  rw [show (fun u : ℂ ↦ (1 - u) ^ (β' - w - 1) * G (u * z)) =
      (fun u : ℂ ↦ (1 - u) ^ (β' - w - 1)) * (fun u : ℂ ↦ G (u * z)) from rfl,
    iteratedDeriv_mul hcd1 hcd2, eulerLeibnizKernel]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDeriv_one_sub_cpow (β' - w - 1) j h1t_slit,
    iteratedDeriv_comp_mul_right hG (k - j) htz]
  push_cast; rw [show -(β' - w - 1) = w + 1 - β' by ring]; ring

private lemma tendsto_ofReal_cpow_zero_right {γ : ℂ} (hγ : 0 < γ.re) :
    Tendsto (fun t : ℝ ↦ (t : ℂ) ^ γ) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hreal : Tendsto (fun t : ℝ ↦ t ^ γ.re) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hγ.ne'] using
      (Real.continuousAt_rpow_const 0 γ.re (Or.inr hγ.le)).tendsto.mono_left nhdsWithin_le_nhds
  exact hreal.congr' (eventually_nhdsWithin_of_forall fun t ht ↦
    (Complex.norm_cpow_eq_rpow_re_of_pos ht γ).symm)

private lemma eulerLeibnizKernel_continuousAt_zero (k : ℕ) {β' w z : ℂ} {G : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G cutPlane) : ContinuousAt (eulerLeibnizKernel k β' G w z) 0 := by
  refine tendsto_finsetSum (Finset.range (k + 1)) fun j _ ↦ ?_
  have h1 : ContinuousAt (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (β' - w - 1 - (j : ℂ))) 0 :=
    (Complex.continuousAt_ofReal_cpow_const (1 - 0) _ (by simp)).comp (by fun_prop)
  have hG0 : ContinuousAt (fun t : ℝ ↦ iteratedDeriv (k - j) G ((t : ℂ) * z)) 0 :=
    ((analyticOnNhd_iteratedDeriv hG (k - j) 0 zero_mem_cutPlane).continuousAt).comp_of_eq
      (by fun_prop) (by simp)
  exact ((continuousAt_const.mul h1).mul (continuousAt_const.mul hG0)).tendsto

private lemma eulerLeibnizKernel_tendsto_zero_one_left {k m : ℕ} (hk : k < m) {β' w z : ℂ}
    {G : ℂ → ℂ} (hG : AnalyticOnNhd ℂ G cutPlane) (hz : z ∈ cutPlane)
    (hw_hi : w.re < β'.re - (m : ℝ) - 1) :
    Tendsto (eulerLeibnizKernel k β' G w z) (𝓝[<] 1) (𝓝 0) := by
  rw [show (0 : ℂ) = ∑ _j ∈ Finset.range (k + 1), (0 : ℂ) by simp]
  refine tendsto_finsetSum _ fun j hj ↦ ?_
  have hj_lt : j < m := lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hj)) hk
  have hexp_pos : 0 < (β' - w - 1 - (j : ℂ)).re := by
    have : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hj_lt
    simp only [Complex.sub_re, Complex.one_re, Complex.natCast_re]; linarith
  have h1t : Tendsto (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (β' - w - 1 - (j : ℂ))) (𝓝[<] 1) (𝓝 0) := by
    refine (tendsto_ofReal_cpow_zero_right hexp_pos).comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have hc : ContinuousAt (fun t : ℝ ↦ 1 - t) 1 := continuousAt_const.sub continuousAt_id
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht; exact sub_pos.mpr ht
  have hG1 : Tendsto (fun t : ℝ ↦ z ^ (k - j) * iteratedDeriv (k - j) G ((t : ℂ) * z))
      (𝓝[<] 1) (𝓝 (z ^ (k - j) * iteratedDeriv (k - j) G z)) := by
    have hcomp : ContinuousAt (fun t : ℝ ↦ iteratedDeriv (k - j) G ((t : ℂ) * z)) 1 :=
      ((analyticOnNhd_iteratedDeriv hG (k - j) z hz).continuousAt).comp_of_eq
        (by fun_prop) (by simp)
    simpa using (hcomp.tendsto.mono_left nhdsWithin_le_nhds).const_mul (z ^ (k - j))
  simpa using (tendsto_const_nhds.mul h1t).mul hG1

private lemma integrableOn_eulerLeibnizKernel {k m : ℕ} (hk : k ≤ m) {β' w z : ℂ} {G : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G cutPlane) (hz : z ∈ cutPlane)
    (hw_pos : 0 < w.re) (hw_hi : w.re < β'.re - (m : ℝ) - 1) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (w + (k : ℂ) - 1) * eulerLeibnizKernel k β' G w z t)
      (Set.Ioo (0 : ℝ) 1) volume := by
  obtain ⟨Ct, _, hCt_le⟩ := exists_bound_Q_eulerLeibnizKernel hz hG k
  let Cw : ℝ := ∑ j ∈ Finset.range (k + 1),
    ‖(k.choose j : ℂ) * (ascPochhammer ℂ j).eval (w + 1 - β')‖
  have hCw : 0 ≤ Cw := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set C : ℝ := ((k + 1 : ℕ) : ℝ) * (Cw * Ct)
  refine ((integrableOn_rpow_sub_one (by linarith [Nat.cast_nonneg (α := ℝ) k] :
      0 < w.re + (k : ℝ))).const_mul C).mono'
    ((continuousOn_t_pow_eulerLeibnizKernel hG hz).aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht ↦ ?_))
  have hkern := norm_eulerLeibnizKernel_le_sum hk hw_hi.le ht hCw
    (fun j hj ↦ Finset.single_le_sum (fun i _ ↦
      show 0 ≤ ‖(k.choose i : ℂ) * (ascPochhammer ℂ i).eval (w + 1 - β')‖ from norm_nonneg _) hj)
    (fun j hj ↦ hCt_le j hj t ⟨ht.1.le, ht.2.le⟩)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
  simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
  rw [mul_comm C]; exact mul_le_mul_of_nonneg_left hkern (Real.rpow_nonneg ht.1.le _)

private lemma eulerBetaStep_ibp_step {m : ℕ} {β' w z : ℂ} {G : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G cutPlane) (hz : z ∈ cutPlane)
    (hw_pos : 0 < w.re) (hw_hi : w.re < β'.re - (m : ℝ) - 1) {k : ℕ} (hk : k < m) :
    (∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (w + (k : ℂ) - 1) * eulerLeibnizKernel k β' G w z t) =
      -((w + (k : ℂ))⁻¹ * ∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (w + ((k + 1 : ℕ) : ℂ) - 1) * eulerLeibnizKernel (k + 1) β' G w z t) := by
  let U : Set ℂ := {u : ℂ | 1 - u ∈ Complex.slitPlane ∧ u * z ∈ cutPlane}
  let Φ : ℂ → ℂ := fun u ↦ (1 - u) ^ (β' - w - 1) * G (u * z)
  have hΦ_ana : AnalyticOnNhd ℂ Φ U := fun u hu ↦
    ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const hu.1).mul
      (AnalyticAt.comp (g := G) (f := fun v : ℂ ↦ v * z) (hG (u * z) hu.2)
        (analyticAt_id.mul analyticAt_const))
  have htU : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (t : ℂ) ∈ U := fun t ht ↦
    ⟨by rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_mem_slitPlane]
        exact sub_pos.mpr ht.2, ofReal_mul_mem_cutPlane hz ht.1.le ht.2.le⟩
  have hwk_ne := add_natCast_ne_zero_of_re_pos hw_pos k
  let F : ℝ → ℂ := fun t ↦ ((t : ℂ) ^ (w + (k : ℂ)) / (w + (k : ℂ))) * iteratedDeriv k Φ (t : ℂ)
  let F' : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (w + (k : ℂ) - 1) * iteratedDeriv k Φ (t : ℂ) +
    ((t : ℂ) ^ (w + (k : ℂ)) / (w + (k : ℂ))) * iteratedDeriv (k + 1) Φ (t : ℂ)
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (F' t) t := fun t ht ↦
    ((((Complex.hasStrictDerivAt_cpow_const (c := w + (k : ℂ))
      (Complex.ofReal_mem_slitPlane.mpr ht.1)).hasDerivAt.comp_ofReal).div_const
      (w + (k : ℂ))).congr_deriv (by field_simp [hwk_ne])).mul
      (by simpa [iteratedDeriv_succ] using ((analyticOnNhd_iteratedDeriv hΦ_ana k
        (t : ℂ) (htU t ht)).differentiableAt).hasDerivAt.comp_ofReal)
  let g₁ : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (w + (k : ℂ) - 1) * eulerLeibnizKernel k β' G w z t
  let g₂ : ℝ → ℂ := fun t ↦
    (t : ℂ) ^ (w + ((k + 1 : ℕ) : ℂ) - 1) * eulerLeibnizKernel (k + 1) β' G w z t
  have hg₁_int := integrableOn_eulerLeibnizKernel hk.le hG hz hw_pos hw_hi
  have hg₂_int := integrableOn_eulerLeibnizKernel hk hG hz hw_pos hw_hi
  have hF'_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, F' t = g₁ t + (w + (k : ℂ))⁻¹ * g₂ t := fun t ht ↦ by
    dsimp only [F', g₁, g₂, Φ]
    rw [iteratedDeriv_euler_phi hG hz k ⟨ht.1.le, ht.2.le⟩ ht.2,
      iteratedDeriv_euler_phi hG hz (k + 1) ⟨ht.1.le, ht.2.le⟩ ht.2, Nat.cast_succ,
      show w + ((k : ℂ) + 1) - 1 = w + (k : ℂ) by ring]; ring
  have hF'_int : IntervalIntegrable F' volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      ((hg₁_int.add (hg₂_int.const_mul _)).congr_fun
        (fun t ht ↦ (hF'_eq t ht).symm) measurableSet_Ioo)
  have hF_ev : ∀ t ∈ Set.Ioo (0 : ℝ) 1, F t =
      ((t : ℂ) ^ (w + (k : ℂ)) / (w + (k : ℂ))) * eulerLeibnizKernel k β' G w z t :=
    fun t ht ↦ by dsimp only [F, Φ]; rw [iteratedDeriv_euler_phi hG hz k ⟨ht.1.le, ht.2.le⟩ ht.2]
  have hF_0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hev : F =ᶠ[𝓝[>] 0] fun t : ℝ ↦
        ((t : ℂ) ^ (w + (k : ℂ)) / (w + (k : ℂ))) * eulerLeibnizKernel k β' G w z t := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht using hF_ev t ht
    refine Tendsto.congr' hev.symm ?_
    have hre : 0 < (w + (k : ℂ)).re := by
      rw [Complex.add_re, Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) k]
    simpa using ((tendsto_ofReal_cpow_zero_right hre).div_const (w + (k : ℂ))).mul
      ((eulerLeibnizKernel_continuousAt_zero k hG (z := z) (β' := β') (w := w)).tendsto.mono_left
        nhdsWithin_le_nhds)
  have hF_1 : Tendsto F (𝓝[<] 1) (𝓝 0) := by
    have hev : F =ᶠ[𝓝[<] 1] fun t : ℝ ↦
        ((t : ℂ) ^ (w + (k : ℂ)) / (w + (k : ℂ))) * eulerLeibnizKernel k β' G w z t := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht using hF_ev t ht
    refine Tendsto.congr' hev.symm ?_
    have hpow1 := ((Complex.continuousAt_ofReal_cpow_const 1 (w + (k : ℂ))
      (by simp)).tendsto.div_const (w + (k : ℂ))).mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
    simpa using hpow1.mul (eulerLeibnizKernel_tendsto_zero_one_left hk hG hz hw_hi)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv hF'_int
    hF_0 hF_1
  rw [sub_zero, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hF'_eq,
    integral_add hg₁_int (hg₂_int.const_mul _), integral_const_mul] at hftc
  exact eq_neg_of_add_eq_zero_left hftc

private lemma eulerBetaStep_eq_betaIntegral_of_re_pos (m : ℕ) {β' w z : ℂ} {G : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G cutPlane) (hz : z ∈ cutPlane)
    (hw_pos : 0 < w.re) (hw_hi : w.re < β'.re - (m : ℝ) - 1) :
    eulerBetaStep m β' G w z =
      (Complex.Gamma β' / (Complex.Gamma w * Complex.Gamma (β' - w))) *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (t : ℂ) ^ (w - 1) * ((1 - t : ℝ) : ℂ) ^ (β' - w - 1) * G ((t : ℂ) * z) := by
  have hibp : ∀ k : ℕ, k ≤ m →
      (∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (w - 1) * ((1 - t : ℝ) : ℂ) ^ (β' - w - 1) * G ((t : ℂ) * z)) =
      ((-1 : ℂ) ^ k / (ascPochhammer ℂ k).eval w) *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (t : ℂ) ^ (w + (k : ℂ) - 1) * eulerLeibnizKernel k β' G w z t := fun k hk ↦ by
    induction k with
    | zero =>
      simp only [Nat.cast_zero, add_zero, pow_zero, ascPochhammer_zero, eval_one, div_one, one_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
        simp [eulerLeibnizKernel, iteratedDeriv_zero, mul_assoc]
    | succ k ih =>
      have hk_lt : k < m := Nat.lt_of_succ_le hk
      have ihk := ih hk_lt.le
      rw [eulerBetaStep_ibp_step hG hz hw_pos hw_hi hk_lt] at ihk
      rw [ihk, pow_succ, ascPochhammer_succ_eval]; simp only [div_eq_mul_inv, mul_inv]; ring
  have hw_ne := ne_neg_natCast_of_re_pos hw_pos
  have hGw_ne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero hw_ne
  have hGwm_eq : Complex.Gamma (w + m) = (ascPochhammer ℂ m).eval w * Complex.Gamma w :=
    (div_eq_iff hGw_ne).mp (Complex.Gamma_add_nat_div_Gamma_eq w hw_ne)
  have hpoch_ne := ascPochhammer_eval_ne_zero (add_natCast_ne_zero_of_re_pos hw_pos) m
  have hβw_ne : Complex.Gamma (β' - w) ≠ 0 := Complex.Gamma_ne_zero (ne_neg_natCast_of_re_pos
    (by rw [Complex.sub_re]; linarith [show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity]))
  dsimp only [eulerBetaStep]; rw [hibp m le_rfl, hGwm_eq]; field_simp [hGw_ne, hpoch_ne, hβw_ne]

private lemma eulerBetaStep_eq_generalized_of_re_pos (m : ℕ) {q : ℕ} (a' : Fin (q + 1) → ℂ)
    {b' : Fin q → ℂ} (hb' : ∀ j : Fin q, ∀ n : ℕ, b' j + (n : ℂ) ≠ 0)
    {β' w z : ℂ} {G : ℂ → ℂ} (hG_ana : AnalyticOnNhd ℂ G cutPlane)
    (hG_eq : ∀ u : ℂ, ‖u‖ < 1 → G u = generalized a' b' u)
    (hz : ‖z‖ < 1) (hw_pos : 0 < w.re) (hw_hi : w.re < β'.re - (m : ℝ) - 1) :
    eulerBetaStep m β' G w z = generalized (Fin.snoc a' w) (Fin.snoc b' β') z := by
  rw [eulerBetaStep_eq_betaIntegral_of_re_pos m hG_ana (mem_cutPlane_of_norm_lt_one hz)
    hw_pos hw_hi]
  have hβw_pos : 0 < (β' - w).re := by
    rw [Complex.sub_re]; linarith [show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity]
  have hβ'_pos : 0 < β'.re := by linarith [hw_pos, show (β' - w).re = β'.re - w.re from rfl]
  have hB_eq : Complex.betaIntegral w (β' - w) =
      Complex.Gamma w * Complex.Gamma (β' - w) / Complex.Gamma β' := by
    have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral hw_pos hβw_pos
    rw [show w + (β' - w) = β' by ring] at hG
    rw [eq_div_iff (Complex.Gamma_ne_zero (ne_neg_natCast_of_re_pos hβ'_pos)), mul_comm, hG,
      mul_comm]
  have hB_ne : Complex.betaIntegral w (β' - w) ≠ 0 := by
    rw [hB_eq]; exact div_ne_zero (mul_ne_zero
      (Complex.Gamma_ne_zero (ne_neg_natCast_of_re_pos hw_pos))
      (Complex.Gamma_ne_zero (ne_neg_natCast_of_re_pos hβw_pos)))
      (Complex.Gamma_ne_zero (ne_neg_natCast_of_re_pos hβ'_pos))
  rw [show Complex.Gamma β' / (Complex.Gamma w * Complex.Gamma (β' - w)) =
      (Complex.betaIntegral w (β' - w))⁻¹ by rw [hB_eq, inv_div]]
  let F : ℕ → ℝ → ℂ := fun n t ↦ (generalizedCoeff a' b' 1 n * z ^ n) *
    ((t : ℂ) ^ (w + (n : ℂ) - 1) * ((1 - t : ℝ) : ℂ) ^ (β' - w - 1))
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun n ↦ by
    have hwn : 0 < (w + (n : ℂ)).re := by
      rw [Complex.add_re, Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (Complex.betaIntegral_convergent hwn hβw_pos)).congr_fun
      (fun t _ ↦ by push_cast; rfl) measurableSet_Ioo).const_mul _
  have hreal_int : IntegrableOn (fun t : ℝ ↦ t ^ (w.re - 1) * (1 - t) ^ ((β' - w).re - 1))
      (Set.Ioo (0 : ℝ) 1) volume :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hw_pos, hβw_pos⟩
  have hC_sum : Summable (fun n : ℕ ↦ ‖generalizedCoeff a' b' 1 n * z ^ n‖) :=
    (summable_generalizedCoeff_of_norm_lt_one (le_refl (q + 1)) a' hb' hz).norm.congr
      fun n ↦ by rw [generalizedCoeff_eq_mul_pow]
  have hF_sum : Summable (fun n : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, ‖F n t‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hC_sum.mul_right (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (w.re - 1) * (1 - t) ^ ((β' - w).re - 1)))
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hF_int n).norm (hreal_int.const_mul _) measurableSet_Ioo
      fun t ht ↦ ?_
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    simp only [F, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1,
      Complex.norm_cpow_eq_rpow_re_of_pos h1t, Complex.sub_re, Complex.add_re,
      Complex.natCast_re, Complex.one_re]
    have ht_pow : t ^ (w.re + (n : ℝ) - 1) ≤ t ^ (w.re - 1) := by
      rw [show w.re + (n : ℝ) - 1 = (w.re - 1) + n by ring, Real.rpow_add ht.1, Real.rpow_natCast]
      exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _) (pow_le_one₀ ht.1.le ht.2.le)
    have h1t_nn : 0 ≤ (1 - t) ^ (β'.re - w.re - 1) := Real.rpow_nonneg h1t.le _
    gcongr
  have htsum_int := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hpointwise : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (∑' n : ℕ, F n t) =
      (t : ℂ) ^ (w - 1) * ((1 - t : ℝ) : ℂ) ^ (β' - w - 1) * G ((t : ℂ) * z) := fun t ht ↦ by
    have htz : ‖(t : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg z) ht.2.le).trans_lt hz
    rw [hG_eq ((t : ℂ) * z) htz]
    refine (((hasSum_generalized_of_norm_lt_one (le_refl (q + 1)) a' hb' htz).mul_left
      ((t : ℂ) ^ (w - 1) * ((1 - t : ℝ) : ℂ) ^ (β' - w - 1))).congr_fun fun n ↦ ?_).tsum_eq
    have hcpow : (t : ℂ) ^ (w - 1) * (t : ℂ) ^ n = (t : ℂ) ^ (w + (n : ℂ) - 1) := by
      rw [← Complex.cpow_natCast (t : ℂ) n,
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.1.ne')]; congr 1; ring
    dsimp only [F]; rw [mul_pow, ← hcpow]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hpointwise] at htsum_int
  have hb_new := nonResonantLower_snoc hb' (add_natCast_ne_zero_of_re_pos hβ'_pos)
  refine ((htsum_int.mul_left (Complex.betaIntegral w (β' - w))⁻¹).congr_fun fun n ↦ ?_).unique
    (hasSum_generalized_of_norm_lt_one (le_refl (q + 2)) (Fin.snoc a' w) hb_new hz)
  have hFn_int : (∫ t in Set.Ioo (0 : ℝ) 1, F n t) =
      (generalizedCoeff a' b' 1 n * z ^ n) * Complex.betaIntegral (w + n) (β' - w) := by
    dsimp only [F]; rw [integral_const_mul]; congr 1
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by push_cast; rfl
  rw [hFn_int, Complex.betaIntegral_add_nat_left (b := w) (c := β') hw_pos hβw_pos n]
  have hpc := ascPochhammer_eval_ne_zero (add_natCast_ne_zero_of_re_pos hβ'_pos) n
  have hden_b' : (∏ j : Fin q, (ascPochhammer ℂ n).eval (b' j)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ ↦ ascPochhammer_eval_ne_zero (hb' j) n
  rw [generalizedCoeff_def, generalizedCoeff_def, prod_snoc_ascPochhammer a',
    prod_snoc_ascPochhammer b']; simp only [one_pow, mul_one]
  field_simp [hB_ne, hpc, hden_b', Nat.cast_ne_zero.mpr n.factorial_ne_zero]

private lemma exists_bound_generalizedCoeff_mul_pow {q : ℕ} (a : Fin (q + 1) → ℂ)
    {b : Fin q → ℂ} (hb : ∀ j : Fin q, ∀ n : ℕ, b j + (n : ℂ) ≠ 0) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ B > 0, ∀ k : ℕ, ‖generalizedCoeff a b 1 k‖ * r ^ k ≤ B := by
  have hsum : Summable (fun k : ℕ ↦ ‖generalizedCoeff a b 1 k‖ * r ^ k) :=
    ((summable_generalizedCoeff_of_norm_lt_one (le_refl (q + 1)) a hb (z := (r : ℂ))
      (by simpa [Complex.norm_real, Real.norm_of_nonneg hr0.le] using hr1)).norm).congr fun k ↦
      by rw [generalizedCoeff_eq_mul_pow, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr0.le]
  have htend0 : Tendsto (fun k : ℕ ↦ ‖generalizedCoeff a b 1 k‖ * r ^ k) atTop (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using hsum.tendsto_cofinite_zero
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ htend0).subset_closedBall 0
  refine ⟨max B 1, by positivity, fun k ↦ ?_⟩
  have hk := hB (Set.mem_range_self k)
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _))] at hk
  exact hk.trans (le_max_left _ _)

private lemma ascPochhammer_eval_add_nat {R : Type*} [CommSemiring R] (m n : ℕ) (a : R) :
    (ascPochhammer R (m + n)).eval a =
      (ascPochhammer R m).eval a * (ascPochhammer R n).eval (a + m) := by
  have h1 : (X + (m : R[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ R) := by simp
  rw [← ascPochhammer_mul, eval_mul, h1, ascPochhammer_eval_comp]; simp

private lemma norm_ascPochhammer_div_le {M : ℕ} (hM : 1 ≤ M) {w β' : ℂ}
    (hw : ‖w‖ ≤ (M : ℝ)) (hβ' : 1 ≤ β'.re) (k : ℕ) :
    ‖(ascPochhammer ℂ k).eval w / (ascPochhammer ℂ k).eval β'‖ ≤ ((k + M : ℝ) ^ M) := by
  have hprod_le : ‖(ascPochhammer ℂ k).eval w / (ascPochhammer ℂ k).eval β'‖ ≤
      (ascPochhammer ℝ k).eval (M : ℝ) / (ascPochhammer ℝ k).eval 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
        ascPochhammer_succ_eval, mul_div_mul_comm, mul_div_mul_comm, norm_mul]
      have hden : (1 : ℝ) + k ≤ ‖β' + (k : ℂ)‖ := by
        refine le_trans ?_ (Complex.re_le_norm _)
        simp only [Complex.add_re, Complex.natCast_re]; linarith
      have hnum : ‖w + (k : ℂ)‖ ≤ (M : ℝ) + k :=
        (norm_add_le _ _).trans (by simpa using add_le_add_right hw (k : ℝ))
      have hdiv : ‖(w + (k : ℂ)) / (β' + (k : ℂ))‖ ≤ ((M : ℝ) + k) / (1 + k) := by
        rw [norm_div]; exact div_le_div₀ (by positivity) hnum (by positivity) hden
      exact mul_le_mul ih hdiv (by positivity) (div_nonneg
        (ascPochhammer_pos _ _ (by positivity)).le (ascPochhammer_pos _ _ zero_lt_one).le)
  let m₀ := M - 1
  have hM_eq : (M : ℝ) = 1 + (m₀ : ℝ) := by exact_mod_cast (by omega : M = 1 + (M - 1))
  have hrel : (ascPochhammer ℝ m₀).eval 1 * (ascPochhammer ℝ k).eval (M : ℝ) =
      (ascPochhammer ℝ k).eval 1 * (ascPochhammer ℝ m₀).eval (1 + (k : ℝ)) := by
    rw [hM_eq, ← ascPochhammer_eval_add_nat m₀ k 1, add_comm m₀ k,
      ascPochhammer_eval_add_nat k m₀ 1]
  have hdiv_le : (ascPochhammer ℝ k).eval (M : ℝ) / (ascPochhammer ℝ k).eval 1 ≤
      (ascPochhammer ℝ m₀).eval (1 + (k : ℝ)) := by
    rw [div_le_iff₀ (ascPochhammer_pos k 1 zero_lt_one)]
    have hm₀_ge : (1 : ℝ) ≤ (ascPochhammer ℝ m₀).eval 1 := by
      rw [ascPochhammer_eval_one]; exact_mod_cast Nat.factorial_pos m₀
    calc _ ≤ (ascPochhammer ℝ m₀).eval 1 * (ascPochhammer ℝ k).eval (M : ℝ) :=
          le_mul_of_one_le_left (ascPochhammer_pos k (M : ℝ) (by positivity)).le hm₀_ge
      _ = _ := by rw [hrel, mul_comm]
  have hpoly_le : ∀ j ≤ m₀,
      (ascPochhammer ℝ j).eval (1 + (k : ℝ)) ≤ (k + M : ℝ) ^ j := fun j hj ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [ascPochhammer_succ_eval, pow_succ]
      have hlt : (j : ℝ) + 1 ≤ (M : ℝ) := by
        exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (hj.trans (Nat.sub_le M 1))
      exact mul_le_mul (ih (Nat.le_of_succ_le hj)) (by linarith) (by positivity) (by positivity)
  have hge1 : (1 : ℝ) ≤ k + M := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith [Nat.cast_nonneg (α := ℝ) k]
  exact hprod_le.trans (hdiv_le.trans ((hpoly_le m₀ le_rfl).trans
    (pow_le_pow_right₀ hge1 (Nat.sub_le M 1))))

private lemma analyticOnNhd_generalized_snoc_w {q : ℕ} (a' : Fin (q + 1) → ℂ)
    {b' : Fin q → ℂ} (hb' : ∀ j : Fin q, ∀ n : ℕ, b' j + (n : ℂ) ≠ 0)
    {β' z : ℂ} (hβ' : 1 ≤ β'.re) (hz : ‖z‖ < 1) :
    AnalyticOnNhd ℂ (fun w ↦ generalized (Fin.snoc a' w) (Fin.snoc b' β') z) Set.univ := by
  refine (Differentiable.differentiableOn ?_).analyticOnNhd isOpen_univ
  intro w₀
  set R : ℝ := ‖w₀‖ + 1; have hR : 0 < R := by positivity
  set M : ℕ := Nat.ceil (R + 2) + 1; have hM1 : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
  have hRM : R + 2 ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  let g : ℕ → ℂ → ℂ := fun k w ↦ generalizedCoeff (Fin.snoc a' w) (Fin.snoc b' β') z k
  have hg_diff : ∀ k : ℕ, Differentiable ℂ (g k) := fun k ↦ by
    have hprod_eq : g k = fun w ↦ (ascPochhammer ℂ k).eval w *
          (((∏ i : Fin (q + 1), (ascPochhammer ℂ k).eval (a' i)) * z ^ k) /
            ((k ! : ℂ) * ∏ j : Fin (q + 1), (ascPochhammer ℂ k).eval (Fin.snoc b' β' j))) := by
      ext w; dsimp only [g]; rw [generalizedCoeff_def, prod_snoc_ascPochhammer a']; ring
    rw [hprod_eq]; exact (differentiable_ascPochhammer k).mul_const _
  set r : ℝ := (‖z‖ + 1) / 2; have hr0 : 0 < r := by positivity
  obtain ⟨B₀, _, hB₀⟩ := exists_bound_generalizedCoeff_mul_pow a' hb' hr0 (by dsimp [r]; linarith)
  let q_ratio : ℝ := ‖z‖ / r; have hq0 : 0 ≤ q_ratio := by positivity
  have hq1 : q_ratio < 1 := (div_lt_one hr0).mpr (by dsimp [r]; linarith)
  let u : ℕ → ℝ := fun k ↦ B₀ * ((k + M : ℝ) ^ M * q_ratio ^ k)
  have hu : Summable u := by
    have hpoly : ∀ k : ℕ, (k + M : ℝ) ^ M ≤ (2 * (M : ℝ)) ^ M * ((k : ℝ) ^ M + 1) := fun k ↦ by
      rcases le_or_gt k M with hkM | hMk
      · have hk_real : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkM
        exact (pow_le_pow_left₀ (by positivity) (by linarith) M).trans
          (le_mul_of_one_le_right (by positivity)
            (by linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) k) M]))
      · have hM_real : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hMk.le
        have h1M : (1 : ℝ) ≤ (M : ℝ) ^ M := one_le_pow₀ (by exact_mod_cast hM1)
        calc _ ≤ (2 * (k : ℝ)) ^ M := pow_le_pow_left₀ (by positivity) (by linarith) M
          _ = 2 ^ M * (k : ℝ) ^ M := mul_pow _ _ _
          _ ≤ (2 ^ M * (M : ℝ) ^ M) * (k : ℝ) ^ M := by
              gcongr; exact le_mul_of_one_le_right (by positivity) h1M
          _ = (2 * (M : ℝ)) ^ M * (k : ℝ) ^ M := by rw [mul_pow]
          _ ≤ _ := by gcongr; linarith
    have hsum_comb := ((summable_pow_mul_geometric_of_norm_lt_one M
      (by rwa [Real.norm_of_nonneg hq0]) : Summable fun k : ℕ ↦ (k : ℝ) ^ M * q_ratio ^ k).add
      (summable_geometric_of_lt_one hq0 hq1)).mul_left (B₀ * (2 * (M : ℝ)) ^ M)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hsum_comb
    dsimp only [u]
    calc _ ≤ B₀ * (((2 * (M : ℝ)) ^ M * ((k : ℝ) ^ M + 1)) * q_ratio ^ k) := by
          gcongr; exact hpoly k
      _ = _ := by ring
  have hg_bound : ∀ k : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) (R + 2), ‖g k w‖ ≤ u k := fun k w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hg_fac : g k w = generalizedCoeff a' b' 1 k * z ^ k *
        ((ascPochhammer ℂ k).eval w / (ascPochhammer ℂ k).eval β') := by
      dsimp only [g]
      rw [generalizedCoeff_def, generalizedCoeff_def, prod_snoc_ascPochhammer a',
        prod_snoc_ascPochhammer b']; simp only [one_pow, mul_one]; ring
    have hc_le : ‖generalizedCoeff a' b' 1 k‖ * ‖z‖ ^ k ≤ B₀ * q_ratio ^ k := by
      have h1 : ‖generalizedCoeff a' b' 1 k‖ ≤ B₀ / r ^ k := by
        rw [le_div_iff₀ (pow_pos hr0 k)]; exact hB₀ k
      calc _ ≤ (B₀ / r ^ k) * ‖z‖ ^ k := by gcongr
        _ = B₀ * q_ratio ^ k := by simp only [q_ratio, div_pow]; ring
    rw [hg_fac, norm_mul, norm_mul, norm_pow]
    calc _ ≤ (B₀ * q_ratio ^ k) * ((k + M : ℝ) ^ M) := mul_le_mul hc_le
          (norm_ascPochhammer_div_le hM1 (hw.le.trans hRM) hβ' k) (norm_nonneg _) (by positivity)
      _ = u k := by dsimp only [u]; ring
  have hderiv_bound : ∀ k : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) R, ‖deriv (g k) w‖ ≤ u k := fun k w hw ↦ by
    have hsub : Metric.closedBall w 1 ⊆ Metric.ball (0 : ℂ) (R + 2) := fun v hv ↦ by
      rw [Metric.mem_ball, dist_zero_right]; rw [Metric.mem_closedBall, dist_eq_norm] at hv
      rw [Metric.mem_ball, dist_zero_right] at hw
      calc ‖v‖ = ‖(v - w) + w‖ := by ring_nf
        _ ≤ ‖v - w‖ + ‖w‖ := norm_add_le _ _
        _ < R + 2 := by linarith
    simpa only [div_one] using norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
      (hg_diff k).diffContOnCl fun v hv ↦ hg_bound k v (hsub (Metric.sphere_subset_closedBall hv))
  have hb_new := nonResonantLower_snoc hb' (add_natCast_ne_zero_of_re_pos (by linarith))
  have hg0 : Summable (fun k ↦ g k 0) :=
    (hasSum_generalized_of_norm_lt_one (le_refl (q + 2)) (Fin.snoc a' 0) hb_new hz).summable.congr
      fun k ↦ (generalizedCoeff_eq_mul_pow _ _ z k).symm
  have hd := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℂ) R) (y₀ := 0) hu
    Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected
    (fun k w _ ↦ (hg_diff k w).hasDerivAt) hderiv_bound (Metric.mem_ball_self hR) hg0
    (show w₀ ∈ Metric.ball (0 : ℂ) R by simp [Metric.mem_ball, dist_zero_right, R])
  rw [show (fun w ↦ generalized (Fin.snoc a' w) (Fin.snoc b' β') z) = fun w ↦ ∑' k, g k w from
    funext fun w ↦ generalized_def _ _ _]; exact hd.differentiableAt

private lemma eulerShifts_bounds (α β : ℂ) :
    let m := Nat.floor (max (-α.re) 0) + 1;
    let l := Nat.floor (max (α.re + m + 1 - β.re) (max (m + 1 - β.re) 0)) + 2;
    -(m : ℝ) < α.re ∧ α.re < (β + (l : ℂ)).re - (m : ℝ) - 1 ∧
      (1 : ℝ) < (β + (l : ℂ)).re - (m : ℝ) - 1 := by
  intro m l
  have hm_gt : max (-α.re) 0 < (m : ℝ) := by
    dsimp only [m]; exact_mod_cast Nat.lt_floor_add_one (max (-α.re) 0)
  have hl_gt : max (α.re + m + 1 - β.re) (max (m + 1 - β.re) 0) + 1 < (l : ℝ) := by
    dsimp only [l]
    have := Nat.lt_floor_add_one (max (α.re + m + 1 - β.re) (max (m + 1 - β.re) 0))
    push_cast; linarith
  have hre : (β + (l : ℂ)).re = β.re + (l : ℝ) := by simp
  refine ⟨by linarith [le_max_left (-α.re) 0], ?_, ?_⟩
  · have := le_max_left (α.re + (m : ℝ) + 1 - β.re) (max ((m : ℝ) + 1 - β.re) 0); linarith
  · have := (le_max_left ((m : ℝ) + 1 - β.re) 0).trans
      (le_max_right (α.re + (m : ℝ) + 1 - β.re) _); linarith

private lemma eulerBetaStep_eq_generalized {q : ℕ} (a' : Fin (q + 1) → ℂ) {b' : Fin q → ℂ}
    (hb' : ∀ j : Fin q, ∀ n : ℕ, b' j + (n : ℂ) ≠ 0) (α β : ℂ)
    {G : ℂ → ℂ} (hG_ana : AnalyticOnNhd ℂ G cutPlane)
    (hG_eq : ∀ u : ℂ, ‖u‖ < 1 → G u = generalized a' b' u) {z : ℂ} (hz : ‖z‖ < 1) :
    let m := Nat.floor (max (-α.re) 0) + 1
    let l := Nat.floor (max (α.re + m + 1 - β.re) (max (m + 1 - β.re) 0)) + 2
    eulerBetaStep m (β + l) G α z = generalized (Fin.snoc a' α) (Fin.snoc b' (β + l)) z := by
  intro m l
  set β' : ℂ := β + (l : ℂ)
  obtain ⟨hα_lo, hα_hi, hone_lt⟩ := eulerShifts_bounds α β
  have hβ'_ge : 1 ≤ β'.re := by linarith [Nat.cast_nonneg (α := ℝ) m]
  let S : Set ℂ := {w : ℂ | -(m : ℝ) < w.re ∧ w.re < β'.re - (m : ℝ) - 1}
  have hS_pre : IsPreconnected S := ((convex_halfSpace_re_gt (-(m : ℝ))).inter
    (convex_halfSpace_re_lt (β'.re - (m : ℝ) - 1))).isPreconnected
  have hf_ana := analyticOnNhd_eulerBetaStep_w (β' := β') (m := m) hG_ana
    (mem_cutPlane_of_norm_lt_one hz)
  have hg_ana : AnalyticOnNhd ℂ (fun w ↦ generalized (Fin.snoc a' w) (Fin.snoc b' β') z) S :=
    fun w _ ↦ analyticOnNhd_generalized_snoc_w a' hb' hβ'_ge hz w (Set.mem_univ w)
  have hhalf_re : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  have hw0 : (1 / 2 : ℂ) ∈ S :=
    ⟨by rw [hhalf_re]; linarith [Nat.cast_nonneg (α := ℝ) m], by rw [hhalf_re]; linarith⟩
  have hopen_sub : IsOpen {w : ℂ | 0 < w.re ∧ w.re < β'.re - (m : ℝ) - 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hev : (fun w ↦ eulerBetaStep m β' G w z) =ᶠ[𝓝 (1 / 2 : ℂ)]
      fun w ↦ generalized (Fin.snoc a' w) (Fin.snoc b' β') z := by
    filter_upwards [hopen_sub.mem_nhds ⟨by rw [hhalf_re]; norm_num, by rw [hhalf_re]; linarith⟩]
      with w hw
    exact eulerBetaStep_eq_generalized_of_re_pos m a' hb' hG_ana hG_eq hz hw.1 hw.2
  exact hf_ana.eqOn_of_preconnected_of_eventuallyEq hg_ana hS_pre hw0 hev ⟨hα_lo, hα_hi⟩

/-- Recursive analytic continuation of `{}_{q+1}F_q(a; b; z)` to `Hypergeometric.cutPlane`,
defined via `(1 - z) ^ (-(a 0))` for `q = 0` and iterated Euler–Beta integration with Euler
differential parameter-lowering shifts for `q + 1`. -/
noncomputable def generalizedSlit :
    {q : ℕ} → (Fin (q + 1) → ℂ) → (Fin q → ℂ) → ℂ → ℂ
  | 0, a, _, z => (1 - z) ^ (-(a 0))
  | q + 1, a, b, z =>
    let α := a (Fin.last (q + 1))
    let β := b (Fin.last q)
    let G := generalizedSlit (Fin.init a) (Fin.init b)
    let m := Nat.floor (max (-α.re) 0) + 1
    let l := Nat.floor (max (α.re + m + 1 - β.re) (max (m + 1 - β.re) 0)) + 2
    applyEulerShift l β (eulerBetaStep m (β + l) G α) z

/-- Base evaluation at `q = 0`: `generalizedSlit a b z = (1 - z) ^ (-(a 0))`. -/
@[simp, grind =] theorem generalizedSlit_zero (a : Fin 1 → ℂ) (b : Fin 0 → ℂ) (z : ℂ) :
    generalizedSlit a b z = (1 - z) ^ (-(a 0)) := by rfl

/-- Holomorphicity of `Hypergeometric.generalizedSlit a b` on `Hypergeometric.cutPlane` whenever
no lower parameter `b j` is a nonpositive integer. -/
theorem analyticOnNhd_generalizedSlit {q : ℕ} (a : Fin (q + 1) → ℂ) {b : Fin q → ℂ}
    (hb : ∀ j : Fin q, ∀ n : ℕ, b j + (n : ℂ) ≠ 0) :
    AnalyticOnNhd ℂ (generalizedSlit a b) cutPlane := by
  induction q with
  | zero =>
    intro z hz
    rw [show generalizedSlit a b = fun w ↦ (1 - w) ^ (-(a 0))
      from funext (generalizedSlit_zero a b)]
    exact (analyticAt_const.sub analyticAt_id).cpow analyticAt_const
      (mem_cutPlane_iff_one_sub_mem_slitPlane.mp hz)
  | succ q ih =>
    have hG := ih (Fin.init a) fun j n ↦ hb j.castSucc n
    obtain ⟨hα_lo, hα_hi, _⟩ := eulerShifts_bounds (a (Fin.last (q + 1))) (b (Fin.last q))
    exact analyticOnNhd_applyEulerShift _ (b (Fin.last q))
      (analyticOnNhd_eulerBetaStep_z hG hα_lo hα_hi)

private lemma neg_one_pow_mul_ringChoose_neg (a : ℂ) (n : ℕ) :
    (-1 : ℂ) ^ n * Ring.choose (-a) n = (ascPochhammer ℂ n).eval a / (n ! : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev : (-1 : ℂ) ^ n * Ring.choose (-a) n * (n ! : ℂ) = (ascPochhammer ℂ n).eval a :=
      (eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).mp ih
    have hchoose : ((n + 1 : ℕ) : ℂ) * Ring.choose (-a) (n + 1) =
        Ring.choose (-a) n * (-a - n) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose (-a) (Nat.le_add_right n 1)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), pow_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (-1 : ℂ) ^ n * (n ! : ℂ) * (-hchoose) + (a + (n : ℂ)) * hprev

private lemma hasSum_one_sub_cpow_neg_aux (a : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℂ n).eval a / (n ! : ℂ) * w ^ n) ((1 - w) ^ (-a)) := by
  have hw_ball : -w ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, norm_neg]; exact ENNReal.ofReal_lt_one.mpr hw
  have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := -a)).hasSum hw_ball
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [neg_eq_neg_one_mul w, mul_pow, ← mul_assoc, mul_comm (Ring.choose (-a) n),
    neg_one_pow_mul_ringChoose_neg]

/-- On `‖z‖ < 1`, `Hypergeometric.generalizedSlit a b z = Hypergeometric.generalized a b z`
whenever `b j + n ≠ 0` (`∀ j n`). -/
theorem generalizedSlit_eq_generalized {q : ℕ} (a : Fin (q + 1) → ℂ) {b : Fin q → ℂ}
    (hb : ∀ j : Fin q, ∀ n : ℕ, b j + (n : ℂ) ≠ 0) {z : ℂ} (hz : ‖z‖ < 1) :
    generalizedSlit a b z = generalized a b z := by
  induction q generalizing z with
  | zero =>
    rw [generalizedSlit_zero, generalized_def]
    exact (hasSum_one_sub_cpow_neg_aux (a 0) hz).unique
      ((summable_generalizedCoeff_of_norm_lt_one (le_refl 1) a hb hz).hasSum.congr_fun fun n ↦ by
        simp [generalizedCoeff_def]; ring)
  | succ q ih =>
    have hb' : ∀ j : Fin q, ∀ n : ℕ, Fin.init b j + (n : ℂ) ≠ 0 := fun j n ↦ hb j.castSucc n
    have hG_ana := analyticOnNhd_generalizedSlit (Fin.init a) hb'
    have hG_eq : ∀ u : ℂ, ‖u‖ < 1 →
        generalizedSlit (Fin.init a) (Fin.init b) u = generalized (Fin.init a) (Fin.init b) u :=
      fun u hu ↦ ih (Fin.init a) hb' hu
    let α := a (Fin.last (q + 1)); let β := b (Fin.last q)
    let m := Nat.floor (max (-α.re) 0) + 1
    let l := Nat.floor (max (α.re + m + 1 - β.re) (max (m + 1 - β.re) 0)) + 2
    have hbeta : ∀ u : ℂ, ‖u‖ < 1 →
        eulerBetaStep m (β + (l : ℂ)) (generalizedSlit (Fin.init a) (Fin.init b)) α u =
          generalized a (Fin.snoc (Fin.init b) (β + (l : ℂ))) u := fun u hu ↦ by
      have h1 := eulerBetaStep_eq_generalized (Fin.init a) hb' α β hG_ana hG_eq hu
      rwa [Fin.snoc_init_self] at h1
    have hshift := applyEulerShift_eq_generalized a hb' l (fun n ↦ hb (Fin.last q) n) hbeta hz
    rw [Fin.snoc_init_self] at hshift; simpa only [generalizedSlit] using hshift

/-- Uniqueness of analytic continuation on `Hypergeometric.cutPlane`: any function analytic on
`cutPlane` agreeing with `Hypergeometric.generalized a b` on `Metric.ball 0 r` (`0 < r ≤ 1`)
agrees with `Hypergeometric.generalizedSlit a b` throughout `cutPlane`. -/
theorem eqOn_generalizedSlit_of_analyticOnNhd {q : ℕ} {a : Fin (q + 1) → ℂ} {b : Fin q → ℂ}
    (hb : ∀ j : Fin q, ∀ n : ℕ, b j + (n : ℂ) ≠ 0) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f cutPlane) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hfg : Set.EqOn f (generalized a b) (Metric.ball 0 r)) :
    Set.EqOn f (generalizedSlit a b) cutPlane := by
  have hev : f =ᶠ[𝓝 (0 : ℂ)] generalizedSlit a b := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr0] with z hz
    have hz1 : ‖z‖ < 1 := by rw [Metric.mem_ball, dist_zero_right] at hz; exact hz.trans_le hr1
    rw [hfg hz, generalizedSlit_eq_generalized a hb hz1]
  exact hf.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_generalizedSlit a hb)
    isPreconnected_cutPlane zero_mem_cutPlane hev

end GeneralizedSlit

/-! ### 4. Gauss Specialization, Pfaff Transformation, Termination, and Symmetries -/

section Transformations

/-- On `‖z‖ < 1`, `Hypergeometric.generalizedSlit ![a, b] ![c] z = ordinaryHypergeometric a b c z`
whenever `c + n ≠ 0` (`∀ n : ℕ`). -/
theorem generalizedSlit_two_one_eq_ordinaryHypergeometric (a b : ℂ) {c : ℂ}
    (hc : ∀ n : ℕ, c + (n : ℂ) ≠ 0) {z : ℂ} (hz : ‖z‖ < 1) :
    generalizedSlit ![a, b] ![c] z = ordinaryHypergeometric a b c z := by
  have hb : ∀ j : Fin 1, ∀ n : ℕ, (![c] j) + (n : ℂ) ≠ 0 := fun j n ↦ by fin_cases j; exact hc n
  rw [generalizedSlit_eq_generalized ![a, b] hb hz, generalized_two_one_eq_ordinaryHypergeometric]

private lemma choose_inv_factorial_eq (k j : ℕ) :
    ((k ! : ℂ) * (j ! : ℂ))⁻¹ = ((k + j).choose k : ℂ) / ((k + j)! : ℂ) := by
  have hcast : (((k + j).choose k : ℂ) * (k ! : ℂ) * (j ! : ℂ)) = ((k + j)! : ℂ) := by
    exact_mod_cast (by simpa [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k j) :
      (k + j).choose k * k ! * j ! = (k + j)!)
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (k + j).factorial_ne_zero), ← hcast]
  field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero, Nat.cast_ne_zero.mpr j.factorial_ne_zero]

private lemma ascPochhammer_ratio_bound_two_pow {c₁ c₂ b₁ : ℂ}
    (hb : ∀ j : Fin 1, ∀ n : ℕ, (![b₁] j) + (n : ℂ) ≠ 0) :
    ∃ C > 0, ∀ k : ℕ, ‖generalizedCoeff ![c₁, c₂] ![b₁] 1 k‖ ≤ C * (2 : ℝ) ^ k := by
  obtain ⟨C, hC, hC_half⟩ := exists_bound_generalizedCoeff_mul_pow ![c₁, c₂] hb
    (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨C, hC, fun k ↦ ?_⟩
  calc ‖generalizedCoeff ![c₁, c₂] ![b₁] 1 k‖
      = (‖generalizedCoeff ![c₁, c₂] ![b₁] 1 k‖ * (1 / 2 : ℝ) ^ k) * (2 : ℝ) ^ k := by
        rw [mul_assoc, ← mul_pow]; norm_num
    _ ≤ C * (2 : ℝ) ^ k := by gcongr; exact hC_half k

private lemma ordinaryHypergeometric_pfaff_small (a b : ℂ) {c z : ℂ}
    (hc : ∀ n : ℕ, c + (n : ℂ) ≠ 0) (hz : ‖z‖ < 1 / 9) :
    ordinaryHypergeometric a b c z =
      (1 - z) ^ (-a) * ordinaryHypergeometric a (c - b) c (z / (z - 1)) := by
  have hz1 : ‖z‖ < 1 := by linarith
  have h1z_slit : 1 - z ∈ Complex.slitPlane := by
    simpa [sub_eq_add_neg] using
      Complex.mem_slitPlane_of_norm_lt_one (by simpa using hz1 : ‖-z‖ < 1)
  have h1z_ne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero h1z_slit
  have hz_sub_ne : z - 1 ≠ 0 := fun h ↦ h1z_ne (by linear_combination -h)
  have hz'_norm : ‖z / (z - 1)‖ < 1 := by
    have htri := norm_sub_norm_le (1 : ℂ) z; rw [norm_one] at htri
    rw [norm_div, norm_sub_rev, div_lt_one (by linarith)]; linarith
  let d₂ : ℕ → ℂ := ordinaryHypergeometricCoefficient a (c - b) c
  let F : ℕ × ℕ → ℂ := fun p ↦ ((-1 : ℂ) ^ p.1 * d₂ p.1) *
    ((ascPochhammer ℂ p.2).eval (a + p.1) / (p.2 ! : ℂ)) * z ^ (p.1 + p.2)
  have hc_fin : ∀ j : Fin 1, ∀ n : ℕ, (![c] j) + (n : ℂ) ≠ 0 :=
    fun j n ↦ by fin_cases j; exact hc n
  have h1_fin : ∀ j : Fin 1, ∀ n : ℕ, (![(1 : ℂ)] j) + (n : ℂ) ≠ 0 := fun j n h ↦ by
    have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0; simp only [Matrix.cons_val_zero] at h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨C₁, _, hC₁_g⟩ := ascPochhammer_ratio_bound_two_pow (c₁ := c - b) (c₂ := 1) hc_fin
  obtain ⟨C₂, _, hC₂_g⟩ := ascPochhammer_ratio_bound_two_pow (c₁ := a) (c₂ := 1) h1_fin
  have hC₁ : ∀ k : ℕ, ‖(ascPochhammer ℂ k).eval (c - b) / (ascPochhammer ℂ k).eval c‖ ≤
      C₁ * (2 : ℝ) ^ k := fun k ↦ by
    rw [show (ascPochhammer ℂ k).eval (c - b) / (ascPochhammer ℂ k).eval c =
        generalizedCoeff ![c - b, (1 : ℂ)] ![c] 1 k by
      rw [generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ascPochhammer_eval_one, one_pow,
        mul_one]; field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]]; exact hC₁_g k
  have hC₂ : ∀ n : ℕ, ‖(ascPochhammer ℂ n).eval a / (n ! : ℂ)‖ ≤ C₂ * (2 : ℝ) ^ n := fun n ↦ by
    rw [show (ascPochhammer ℂ n).eval a / (n ! : ℂ) =
        generalizedCoeff ![a, (1 : ℂ)] ![1] 1 n by
      rw [generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ascPochhammer_eval_one, one_pow,
        mul_one]; field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]]; exact hC₂_g n
  have hF_norm_sum : Summable (fun p : ℕ × ℕ ↦ ‖F p‖) := by
    have hgeom := summable_geometric_of_lt_one (by positivity : 0 ≤ 8 * ‖z‖) (by linarith)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨k, j⟩ ↦ ?_)
      ((hgeom.mul_of_nonneg hgeom (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left
        (C₁ * C₂))
    have hF_eq : F (k, j) = (-1 : ℂ) ^ k * ((k + j).choose k : ℂ) *
        ((ascPochhammer ℂ (k + j)).eval a / ((k + j)! : ℂ)) *
        ((ascPochhammer ℂ k).eval (c - b) / (ascPochhammer ℂ k).eval c) * z ^ (k + j) := by
      dsimp only [F, d₂, ordinaryHypergeometricCoefficient]
      rw [ascPochhammer_eval_add_nat k j a, show (-1 : ℂ) ^ k * ((k ! : ℂ)⁻¹ *
            (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval (c - b) *
            ((ascPochhammer ℂ k).eval c)⁻¹) * ((ascPochhammer ℂ j).eval (a + k) / (j ! : ℂ)) *
            z ^ (k + j) = (-1 : ℂ) ^ k * ((k ! : ℂ) * (j ! : ℂ))⁻¹ *
            ((ascPochhammer ℂ k).eval a * (ascPochhammer ℂ j).eval (a + k)) *
            ((ascPochhammer ℂ k).eval (c - b) / (ascPochhammer ℂ k).eval c) * z ^ (k + j) by ring,
        choose_inv_factorial_eq k j]; ring
    have hch_le : ((k + j).choose k : ℝ) ≤ (2 : ℝ) ^ (k + j) := by
      have h1 := Finset.single_le_sum (f := fun i ↦ (k + j).choose i) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right k j)))
      rw [Nat.sum_range_choose] at h1; exact_mod_cast h1
    rw [hF_eq]; simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast]
    have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + j) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_add_right k j)
    have hpow8 : ∀ n : ℕ, (8 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n * (2 : ℝ) ^ n := fun n ↦ by
      rw [show (8 : ℝ) = 2 * 2 * 2 by norm_num, mul_pow, mul_pow]
    calc _ ≤ (2 : ℝ) ^ (k + j) * (C₂ * (2 : ℝ) ^ (k + j)) * (C₁ * (2 : ℝ) ^ k) *
            ‖z‖ ^ (k + j) := by
          gcongr
          · exact hC₂ (k + j)
          · exact hC₁ k
      _ ≤ (2 : ℝ) ^ (k + j) * (C₂ * (2 : ℝ) ^ (k + j)) * (C₁ * (2 : ℝ) ^ (k + j)) *
            ‖z‖ ^ (k + j) := by gcongr
      _ = (C₁ * C₂) * ((8 * ‖z‖) ^ k * (8 * ‖z‖) ^ j) := by
          rw [mul_pow, mul_pow, hpow8 k, hpow8 j, pow_add, pow_add]; ring
  have hF_sum : Summable F := hF_norm_sum.of_norm
  have hrow : ∀ k : ℕ, HasSum (fun j : ℕ ↦ F (k, j))
      ((1 - z) ^ (-a) * (d₂ k * (z / (z - 1)) ^ k)) := fun k ↦ by
    have hpow_rel : (-1 : ℂ) ^ k * z ^ k * (1 - z) ^ (-(a + (k : ℂ))) =
        (1 - z) ^ (-a) * (z / (z - 1)) ^ k := by
      have hz_sub : z / (z - 1) = (-1 : ℂ) * z * (1 - z)⁻¹ := by
        field_simp [hz_sub_ne, h1z_ne]; ring
      rw [hz_sub, mul_pow, mul_pow, ← Complex.cpow_natCast (1 - z)⁻¹ k,
        Complex.inv_cpow _ _ (Complex.slitPlane_arg_ne_pi h1z_slit), ← Complex.cpow_neg,
        show -(a + (k : ℂ)) = -a + -(k : ℂ) by ring, Complex.cpow_add _ _ h1z_ne]; ring
    rw [show (1 - z) ^ (-a) * (d₂ k * (z / (z - 1)) ^ k) =
        ((-1 : ℂ) ^ k * d₂ k * z ^ k) * (1 - z) ^ (-(a + (k : ℂ))) by
      linear_combination d₂ k * (-hpow_rel)]
    refine ((hasSum_one_sub_cpow_neg_aux (a + k) hz1).mul_left
      ((-1 : ℂ) ^ k * d₂ k * z ^ k)).congr_fun fun j ↦ ?_
    dsimp only [F]; rw [pow_add]; ring
  have hcol_tsum : (∑' p : ℕ × ℕ, F p) = ∑' k : ℕ, ∑' j : ℕ, F (k, j) := by
    have hS := (Equiv.sigmaEquivProd ℕ ℕ).summable_iff.mpr hF_sum
    rw [← (Equiv.sigmaEquivProd ℕ ℕ).tsum_eq F]; exact hS.tsum_sigma' fun k ↦ (hrow k).summable
  have hdiag : (∑' p : ℕ × ℕ, F p) = ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), F (k, n - k) := by
    have hS_ant := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hF_sum
    rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq F,
      show (∑' c : (n : ℕ) × Finset.antidiagonal n,
          F (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd c)) =
          ∑' n : ℕ, ∑' c : Finset.antidiagonal n, F c.val from
        hS_ant.tsum_sigma' fun n ↦ (hasSum_fintype _).summable]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_fintype, Finset.sum_coe_sort,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k j ↦ F (k, j)) n]
  have hanti : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), F (k, n - k) =
      ordinaryHypergeometricCoefficient a b c n * z ^ n := fun n ↦ by
    have hterm : ∀ k ∈ Finset.range (n + 1), F (k, n - k) =
        ((ascPochhammer ℂ n).eval a / (n ! : ℂ) * z ^ n) *
          (ordinaryHypergeometricCoefficient (-(n : ℂ)) (c - b) c k * (1 : ℂ) ^ k) := fun k hk ↦ by
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hpoch_a : (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ (n - k)).eval (a + k) =
          (ascPochhammer ℂ n).eval a := by
        rw [← ascPochhammer_eval_add_nat, Nat.add_sub_cancel' hkn]
      have hneg_n : (k ! : ℂ)⁻¹ * (ascPochhammer ℂ k).eval (-(n : ℂ)) =
          (n.choose k : ℂ) * (-1 : ℂ) ^ k := by
        rw [ascPochhammer_eval_neg_eq_descPochhammer ℂ (n : ℂ) k,
          descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
        push_cast; field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]
      have hch := choose_inv_factorial_eq k (n - k); rw [Nat.add_sub_cancel' hkn] at hch
      dsimp only [F, d₂, ordinaryHypergeometricCoefficient]
      rw [Nat.add_sub_cancel' hkn, one_pow, mul_one]
      calc _ = (-1 : ℂ) ^ k * (((k ! : ℂ) * ((n - k)! : ℂ))⁻¹ *
              ((ascPochhammer ℂ k).eval a * (ascPochhammer ℂ (n - k)).eval (a + k))) *
              (ascPochhammer ℂ k).eval (c - b) * ((ascPochhammer ℂ k).eval c)⁻¹ * z ^ n := by ring
        _ = _ := by rw [hch, hpoch_a, hneg_n]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hchu := ordinaryHypergeometric_neg_natCast_one (𝕂 := ℂ) n (c - b) fun k _ ↦ hc k
    rw [show c - (c - b) = b by ring] at hchu
    have hsum_chu : (∑ k ∈ Finset.range (n + 1),
        ordinaryHypergeometricCoefficient (-(n : ℂ)) (c - b) c k * (1 : ℂ) ^ k) =
        (ascPochhammer ℂ n).eval b / (ascPochhammer ℂ n).eval c := by
      rw [← hchu, ordinaryHypergeometric, ordinaryHypergeometric_sum_eq,
        tsum_eq_sum (s := Finset.range (n + 1))]
      · exact Finset.sum_congr rfl fun k _ ↦ by simp [ordinaryHypergeometricCoefficient]
      · intro m hm; exact by
          simp [ascPochhammer_eval_neg_natCast_of_lt
            (Nat.lt_of_not_ge fun hle ↦ hm (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))]
    rw [hsum_chu, ordinaryHypergeometricCoefficient]; ring
  have hcol_rhs : (∑' k : ℕ, ∑' j : ℕ, F (k, j)) =
      (1 - z) ^ (-a) * ordinaryHypergeometric a (c - b) c (z / (z - 1)) := by
    rw [show (fun k : ℕ ↦ ∑' j : ℕ, F (k, j)) = fun k ↦ (1 - z) ^ (-a) * (d₂ k * (z / (z - 1)) ^ k)
        from funext fun k ↦ (hrow k).tsum_eq,
      tsum_mul_left, (hasSum_ordinaryHypergeometric a (c - b) c hz'_norm).tsum_eq]
  rw [← hcol_rhs, ← hcol_tsum, hdiag]; simp_rw [hanti]
  rw [(hasSum_ordinaryHypergeometric a b c hz1).tsum_eq]

/-- **Pfaff's linear transformation** on `Hypergeometric.cutPlane`: for `c + n ≠ 0` (`∀ n : ℕ`)
and `z ∈ cutPlane`,
`generalizedSlit ![a, b] ![c] z = (1 - z) ^ (-a) * generalizedSlit ![a, c - b] ![c] (z / (z - 1))`.
-/
theorem generalizedSlit_pfaff (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c + (n : ℂ) ≠ 0)
    {z : ℂ} (hz : z ∈ cutPlane) :
    generalizedSlit ![a, b] ![c] z =
      (1 - z) ^ (-a) * generalizedSlit ![a, c - b] ![c] (z / (z - 1)) := by
  have hb : ∀ j : Fin 1, ∀ n : ℕ, (![c] j) + (n : ℂ) ≠ 0 := fun j n ↦ by fin_cases j; exact hc n
  let g : ℂ → ℂ := fun w ↦ (1 - w) ^ (-a) * generalizedSlit ![a, c - b] ![c] (w / (w - 1))
  have hg_ana : AnalyticOnNhd ℂ g cutPlane := fun w hw ↦
    ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const
      (mem_cutPlane_iff_one_sub_mem_slitPlane.mp hw)).mul
      (AnalyticAt.comp (g := generalizedSlit ![a, c - b] ![c]) (f := fun u ↦ u / (u - 1))
        (analyticOnNhd_generalizedSlit ![a, c - b] hb (w / (w - 1)) (div_sub_one_mem_cutPlane hw))
        (analyticAt_id.div (analyticAt_id.sub analyticAt_const)
          (sub_ne_zero.mpr fun h ↦ by simp [h] at hw)))
  have heq_ball : Set.EqOn g (generalized ![a, b] ![c]) (Metric.ball 0 (1 / 9)) := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hw'_norm : ‖w / (w - 1)‖ < 1 := by
      have htri := norm_sub_norm_le (1 : ℂ) w; rw [norm_one] at htri
      rw [norm_div, norm_sub_rev, div_lt_one (by linarith)]; linarith
    dsimp only [g]
    rw [generalizedSlit_two_one_eq_ordinaryHypergeometric a (c - b) hc hw'_norm,
      ← ordinaryHypergeometric_pfaff_small a b hc hw, generalized_two_one_eq_ordinaryHypergeometric]
  exact (eqOn_generalizedSlit_of_analyticOnNhd hb hg_ana (by norm_num) (by norm_num)
    heq_ball hz).symm

/-- When `a i₀ = -(n : ℂ)` and `b j + k ≠ 0` (`∀ j k`), `generalizedSlit a b z` agrees with
`Hypergeometric.terminatingGeneralized n a b z` on all of `Hypergeometric.cutPlane`. -/
theorem generalizedSlit_terminating {q n : ℕ} {a : Fin (q + 1) → ℂ} {b : Fin q → ℂ}
    {i₀ : Fin (q + 1)} (ha : a i₀ = -(n : ℂ))
    (hb : ∀ j : Fin q, ∀ k : ℕ, b j + (k : ℂ) ≠ 0) {z : ℂ} (hz : z ∈ cutPlane) :
    generalizedSlit a b z = terminatingGeneralized n a b z := by
  have hf_ana : AnalyticOnNhd ℂ (terminatingGeneralized n a b) cutPlane := fun w _ ↦ by
    have hfun : terminatingGeneralized n a b =
        fun u ↦ ∑ k ∈ Finset.range (n + 1), generalizedCoeff a b 1 k * u ^ k := by
      ext u; rw [terminatingGeneralized_def]
      exact Finset.sum_congr rfl fun k _ ↦ generalizedCoeff_eq_mul_pow a b u k
    rw [hfun]; exact Finset.analyticAt_fun_sum (Finset.range (n + 1)) fun k _ ↦
      analyticAt_const.mul (analyticAt_id.pow k)
  exact (eqOn_generalizedSlit_of_analyticOnNhd hb hf_ana zero_lt_one le_rfl
    (fun w _ ↦ terminatingGeneralized_eq_generalized b w ha) hz).symm

/-- Invariance of `Hypergeometric.generalizedSlit` on `cutPlane` under permuting upper
parameters. -/
theorem generalizedSlit_comp_perm_upper {q : ℕ} (a : Fin (q + 1) → ℂ) {b : Fin q → ℂ}
    (hb : ∀ j : Fin q, ∀ n : ℕ, b j + (n : ℂ) ≠ 0) (σ : Equiv.Perm (Fin (q + 1)))
    {z : ℂ} (hz : z ∈ cutPlane) : generalizedSlit (a ∘ σ) b z = generalizedSlit a b z := by
  have heq : Set.EqOn (generalizedSlit (a ∘ σ) b) (generalized a b) (Metric.ball 0 1) := by
    intro w hw; rw [Metric.mem_ball, dist_zero_right] at hw
    rw [generalizedSlit_eq_generalized (a ∘ σ) hb hw, generalized_def, generalized_def]
    exact tsum_congr fun k ↦ generalizedCoeff_comp_perm_upper a b w k σ
  exact eqOn_generalizedSlit_of_analyticOnNhd hb (analyticOnNhd_generalizedSlit (a ∘ σ) hb)
    zero_lt_one le_rfl heq hz

/-- Invariance of `Hypergeometric.generalizedSlit` on `cutPlane` under permuting lower
parameters. -/
theorem generalizedSlit_comp_perm_lower {q : ℕ} (a : Fin (q + 1) → ℂ) {b : Fin q → ℂ}
    (hb : ∀ j : Fin q, ∀ n : ℕ, b j + (n : ℂ) ≠ 0) (τ : Equiv.Perm (Fin q))
    {z : ℂ} (hz : z ∈ cutPlane) : generalizedSlit a (b ∘ τ) z = generalizedSlit a b z := by
  have hb' : ∀ j : Fin q, ∀ n : ℕ, (b ∘ τ) j + (n : ℂ) ≠ 0 := fun j n ↦ hb (τ j) n
  have heq : Set.EqOn (generalizedSlit a (b ∘ τ)) (generalized a b) (Metric.ball 0 1) := by
    intro w hw; rw [Metric.mem_ball, dist_zero_right] at hw
    rw [generalizedSlit_eq_generalized a hb' hw, generalized_def, generalized_def]
    exact tsum_congr fun k ↦ generalizedCoeff_comp_perm_lower a b w k τ
  exact eqOn_generalizedSlit_of_analyticOnNhd hb (analyticOnNhd_generalizedSlit a hb')
    zero_lt_one le_rfl heq hz

end Transformations

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness outside the unit disk:
`generalizedSlit ![1, 2] ![2] (-3) = (1 / 4 : ℂ)`. -/
theorem generalizedSlit_one_two_two_neg_three :
    generalizedSlit ![(1 : ℂ), 2] ![2] (-3) = (1 / 4 : ℂ) := by
  have hb : ∀ j : Fin 1, ∀ n : ℕ, (![(2 : ℂ)] j) + (n : ℂ) ≠ 0 := fun j n h ↦ by
    have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0; simp only [Matrix.cons_val_zero] at h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.re_ofNat, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hf_ana : AnalyticOnNhd ℂ (fun z : ℂ ↦ (1 - z)⁻¹) cutPlane := fun z hz ↦
    (analyticAt_const.sub analyticAt_id).inv
      (Complex.slitPlane_ne_zero (mem_cutPlane_iff_one_sub_mem_slitPlane.mp hz))
  have heq_ball : Set.EqOn (fun z : ℂ ↦ (1 - z)⁻¹) (generalized ![(1 : ℂ), 2] ![2])
      (Metric.ball 0 1) := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hz; rw [generalized_def]
    refine (hasSum_geometric_of_norm_lt_one hz).unique ((summable_generalizedCoeff_of_norm_lt_one
      (le_refl 2) ![(1 : ℂ), 2] hb hz).hasSum.congr_fun fun k ↦ ?_)
    have h2 : (ascPochhammer ℂ k).eval (2 : ℂ) ≠ 0 :=
      ascPochhammer_eval_ne_zero (fun n ↦ by simpa using hb 0 n) k
    rw [generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ascPochhammer_eval_one]
    field_simp [h2, Nat.cast_ne_zero.mpr k.factorial_ne_zero]
  have hval := eqOn_generalizedSlit_of_analyticOnNhd hb hf_ana zero_lt_one le_rfl heq_ball
    (by simp; norm_num : (-3 : ℂ) ∈ cutPlane)
  rw [← hval]; norm_num

/-- Sharpness witness for the branch cut `[1, ∞)`: `1 ∉ Hypergeometric.cutPlane`. -/
theorem one_notMem_cutPlane : (1 : ℂ) ∉ cutPlane := by simp

/-- Positive witness for `Hypergeometric.cutPlane`: `-1 ∈ Hypergeometric.cutPlane`. -/
theorem neg_one_mem_cutPlane : (-1 : ℂ) ∈ cutPlane := by simp

end Witnesses

end Hypergeometric

end
