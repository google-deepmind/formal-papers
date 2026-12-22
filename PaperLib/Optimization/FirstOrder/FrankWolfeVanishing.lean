/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ConditionalGradient
public import PaperLib.Optimization.Minimax.DanskinEnvelope
public import PaperLib.Optimization.Minimax.SionMinimax
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Convex.Extrema

/-!
# Vanishing-Stepsize Frank–Wolfe Convergence and Minimax Saddle-Point Lifting

Theory of conditional-gradient (Frank–Wolfe) optimization under diminishing, non-summable step-size
schedules (`β k → 0`, `¬ Summable β`, Xu 2017 Theorem 3.3), canonical `O(1 / k)` rate
specializations, and minimax saddle-point lifting when the inner minimization admits a unique
continuous minimizer selection:

1. **Diminishing-divergent recurrence convergence**: `tendsto_zero_of_subseq_damped_recurrence`
   and non-summability/vanishing of `TauCeti.frankWolfeStepSize`.
2. **Smoothness bridge**: domain-restricted `HasFDerivWithinAt` + `LipschitzOnWith L df C` on
   convex `C` in a real normed space implies the two-sided quadratic sandwich, convex upper /
   concave lower quadratic bounds, and Jaggi curvature (`TauCeti.HasJaggiCurvatureOn`) on
   bounded `C`.
3. **Vanishing-stepsize Frank–Wolfe & `O(1 / k)` specialization**: primal value convergence and
   cluster-point optimality (`MapClusterPt`) for convex minimization and concave maximization,
   plus `O(1 / k)` rate bridges via `TauCeti.sub_le_of_isFrankWolfeSeqOn`.
4. **Minimax saddle-point lifting**: lifting outer maximizers and maximizing sequences `(y k)` along
   cluster points of `(xBest (y k), y k)` to saddle points of `J` on `X ×ˢ Y`, together with
   concavity, Sion minimax, strong-convexity stability, and Danskin envelope bridges.
5. **Non-vacuity and sharpness witnesses (`ℝ`)**: positive convergence for `(x - 1 / 2) ^ 2` with
   `β k = 1 / (k + 1)`, negative sharpness witness for summable `β k = 1 / 4 ^ (k + 1)` on `x ^ 2`,
   and a noncompact-`X`, compact-`Y` quadratic minimax lifting witness.

## Main declarations

* `Optimization.tendsto_zero_of_subseq_damped_recurrence`,
  `Optimization.tendsto_frankWolfeStepSize_zero`, `Optimization.not_summable_frankWolfeStepSize`
* `Optimization.integral_fderivWithin_sub_eq`, `Optimization.abs_sub_sub_fderivWithin_le`,
  `Optimization.apply_le_add_fderivWithin_add_half_norm_sq`,
  `Optimization.add_fderivWithin_sub_half_norm_sq_le`,
  `Optimization.hasJaggiCurvatureOn_of_lipschitzOnWith`,
  `Optimization.hasJaggiCurvatureOn_neg_of_lipschitzOnWith`,
  `Optimization.concave_jaggi_quad_lower_bound_of_lipschitzOnWith`
* `Optimization.frankWolfe_mem_of_convex`,
  `Optimization.tendsto_and_isMinOn_of_frankWolfe_vanishing`,
  `Optimization.exists_mapClusterPt_isMinOn_of_frankWolfe_vanishing`,
  `Optimization.tendsto_of_unique_isMinOn_frankWolfe_vanishing`,
  `Optimization.tendsto_and_isMinOn_of_smooth_convex_frankWolfe_vanishing`,
  `Optimization.tendsto_and_isMaxOn_of_frankWolfe_vanishing`,
  `Optimization.tendsto_and_isMaxOn_of_smooth_concave_frankWolfe_vanishing`,
  `Optimization.isFrankWolfeSeqOn_of_isMinOn`, `Optimization.isFrankWolfeSeqOn_neg_of_isMaxOn`,
  `Optimization.sub_sInf_le_of_isFrankWolfeSeqOn`,
  `Optimization.sub_sInf_le_of_smooth_convex_frankWolfeStepSize`,
  `Optimization.sSup_sub_le_of_isFrankWolfeSeqOn_neg`,
  `Optimization.sSup_sub_le_of_smooth_concave_frankWolfeStepSize`
* `Optimization.uniqueInnerMin`, `Optimization.uniqueInnerMin_def`,
  `Optimization.uniqueInnerMin_mem_of_exists`, `Optimization.isMinOn_uniqueInnerMin_of_exists`,
  `Optimization.eq_uniqueInnerMin_of_isMinOn`, `Optimization.sInf_image_eq_apply_uniqueInnerMin`,
  `Optimization.isSaddlePointOn_of_isMaxOn_sInf`,
  `Optimization.isSaddlePointOn_uniqueInnerMin_of_isMaxOn`,
  `Optimization.tendsto_apply_sInf_of_tendsto_sSup`,
  `Optimization.isSaddlePointOn_of_mapClusterPt_sInf`,
  `Optimization.exists_mapClusterPt_isSaddlePointOn_of_tendsto_sSup`,
  `Optimization.isSaddlePointOn_uniqueInnerMin_of_mapClusterPt`,
  `Optimization.concaveOn_sInf_partialMin`,
  `Optimization.maximinValue_eq_minimaxValue_of_isMinOn_saddle`,
  `Optimization.existsUnique_isMinOn_of_strongConvexOn`,
  `Optimization.norm_sub_le_of_isMinOn_strongConvexOn_grad`,
  `Optimization.continuousOn_argmin_of_strongConvexOn`,
  `Optimization.continuousAt_argmin_of_strongConvexOn`,
  `Optimization.hasFDerivAt_sInf_of_isMinOn`,
  `Optimization.minimax_frankWolfe_vanishing_lifting`,
  `Optimization.minimax_frankWolfe_rate_lifting`
* `Optimization.frankWolfe_vanishing_positive_witness`,
  `Optimization.frankWolfe_summable_sharpness_witness`,
  `Optimization.minimax_lifting_quadratic_witness`

## References

* Alain Schöbi, Nicolas Lanzetti, Florian Dörfler, Raffaello D'Andrea, Antonio Terpin,
  *Distributionally Robust Linear Quadratic Gaussian Regulator with Stationary Distributions*,
  arXiv:2410.22826 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators InnerProductSpace NNReal Pointwise

namespace Optimization

/-! ### Private helpers -/

private lemma neBot_inf_comap_of_mapClusterPt {ι α : Type*} [TopologicalSpace α]
    {l : Filter ι} {u : ι → α} {a : α} (h : MapClusterPt a l u) :
    (l ⊓ Filter.comap u (𝓝 a)).NeBot := by
  refine Filter.inf_neBot_iff.2 fun {U} hU {V} hV ↦ ?_
  obtain ⟨W, hW, hWV⟩ := Filter.mem_comap.1 hV
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hdisj : U ⊆ u ⁻¹' Wᶜ := fun x hx hux ↦ by
    have hmem : x ∈ U ∩ V := ⟨hx, hWV hux⟩
    rwa [hemp] at hmem
  have hne : (𝓝 a ⊓ Filter.map u l).NeBot := h
  exact Filter.empty_notMem (𝓝 a ⊓ Filter.map u l) (by
    simpa [Set.inter_compl_self] using
      Filter.inter_mem_inf hW (Filter.mem_map.2 (Filter.mem_of_superset hU hdisj)))

private lemma supporting_of_convexOn_hasFDerivWithinAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {f : E → ℝ} {df : E → E →L[ℝ] ℝ}
    (hf : ConvexOn ℝ C f) (hdf : ∀ x ∈ C, HasFDerivWithinAt f (df x) C x)
    {u w : E} (hu : u ∈ C) (hw : w ∈ C) :
    f u + df u (w - u) ≤ f w :=
  ConvexOn.add_le_of_isLocalMinOn_sub hf hu (hdf u hu)
    (IsMinOn.isLocalMinOn (isMinOn_iff.2 fun _ _ ↦ by simp)) w hw

private lemma supporting_of_concaveOn_hasFDerivWithinAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {F : E → ℝ} {dF : E → E →L[ℝ] ℝ}
    (hF : ConcaveOn ℝ C F) (hdF : ∀ x ∈ C, HasFDerivWithinAt F (dF x) C x)
    {u w : E} (hu : u ∈ C) (hw : w ∈ C) :
    F w ≤ F u + dF u (w - u) := by
  have hloc : IsLocalMinOn (fun z ↦ (-F) z - (-F) z) C u :=
    IsMinOn.isLocalMinOn (isMinOn_iff.2 fun _ _ ↦ by simp)
  have hneg_deriv : HasFDerivWithinAt (-F) (-dF u) C u := (hdF u hu).neg
  have hsupp := ConvexOn.add_le_of_isLocalMinOn_sub hF.neg hu hneg_deriv hloc w hw
  simp only [Pi.neg_apply, neg_apply] at hsupp
  linarith

private lemma bddBelow_image_of_supporting_isBounded
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {f : E → ℝ} {df : E → E →L[ℝ] ℝ}
    (hbdd : Bornology.IsBounded C) {y₀ : E} (hy₀ : y₀ ∈ C)
    (hsupp : ∀ u ∈ C, ∀ w ∈ C, f u + df u (w - u) ≤ f w) :
    BddBelow (f '' C) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall y₀
  refine ⟨f y₀ - ‖df y₀‖ * max R 0, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  have hdist : ‖w - y₀‖ ≤ max R 0 := by
    have hd : dist w y₀ ≤ R := Metric.mem_closedBall.1 (hR hw)
    rw [dist_eq_norm] at hd
    exact hd.trans (le_max_left R 0)
  have hlin : -df y₀ (w - y₀) ≤ ‖df y₀‖ * max R 0 :=
    ((neg_le_abs (df y₀ (w - y₀))).trans (by
      simpa [Real.norm_eq_abs] using (df y₀).le_opNorm (w - y₀))).trans
      (mul_le_mul_of_nonneg_left hdist (norm_nonneg _))
  linarith [hsupp y₀ hy₀ w hw]

private lemma image_neg_eq {α : Type*} (s : Set α) (F : α → ℝ) :
    (-F) '' s = -(F '' s) := by
  ext r
  simp only [Set.mem_image, Pi.neg_apply, Set.mem_neg]
  exact ⟨fun ⟨x, hx, hxr⟩ ↦ ⟨x, hx, neg_eq_iff_eq_neg.1 hxr⟩,
    fun ⟨x, hx, hxr⟩ ↦ ⟨x, hx, by linarith⟩⟩

/-! ### 1. Diminishing-divergent recurrence convergence -/

section DampedRecurrence

/-- **Diminishing-divergent damped recurrence convergence (Xu 2017).**
If `0 ≤ h k`, `h (k + 1) ≤ (1 - β k) * h k + M * β k ^ 2` (`0 ≤ M`), `0 ≤ β k ≤ 1`,
`Tendsto β atTop (𝓝 0)`, and `¬ Summable β`, then `Tendsto h atTop (𝓝 0)`. -/
theorem tendsto_zero_of_subseq_damped_recurrence
    {h β : ℕ → ℝ} {M : ℝ}
    (hh_nn : ∀ k, 0 ≤ h k) (hM : 0 ≤ M)
    (hrec : ∀ k, h (k + 1) ≤ (1 - β k) * h k + M * β k ^ 2)
    (hβ_nn : ∀ k, 0 ≤ β k) (hβ_le : ∀ k, β k ≤ 1)
    (hβ_tend : Tendsto β atTop (𝓝 0)) (hβ_nsum : ¬ Summable β) :
    Tendsto h atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hMβ_nn : ∀ k, 0 ≤ M * β k := fun k ↦ mul_nonneg hM (hβ_nn k)
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.1
    (by simpa only [mul_zero] using hβ_tend.const_mul M) (δ / 2) (half_pos hδ)
  have hMβ_le : ∀ k ≥ K₀, M * β k ≤ δ / 2 := fun k hk ↦ by
    have hlt := hK₀ k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hMβ_nn k)] at hlt
    exact hlt.le
  have h_inv : ∀ k₀ ≥ K₀, h k₀ ≤ δ → ∀ n : ℕ, h (k₀ + n) ≤ δ := fun k₀ hk₀ hk₀_le n ↦ by
    induction n with
    | zero => simpa using hk₀_le
    | succ m ihm =>
      have hstep := hrec (k₀ + m)
      have h1mβ : 0 ≤ 1 - β (k₀ + m) := sub_nonneg.2 (hβ_le (k₀ + m))
      have hβm := hβ_nn (k₀ + m)
      have hsq_le : M * β (k₀ + m) ^ 2 ≤ β (k₀ + m) * δ := by
        calc
          M * β (k₀ + m) ^ 2 = β (k₀ + m) * (M * β (k₀ + m)) := by ring
          _ ≤ β (k₀ + m) * (δ / 2) :=
            mul_le_mul_of_nonneg_left (hMβ_le _ (Nat.le_add_right_of_le hk₀)) hβm
          _ ≤ β (k₀ + m) * δ := mul_le_mul_of_nonneg_left (by linarith) hβm
      rw [← add_assoc]
      linarith [mul_le_mul_of_nonneg_left ihm h1mβ]
  have hex_le : ∃ k₀ ≥ K₀, h k₀ ≤ δ := by
    by_contra! hgt
    have hdec : ∀ j : ℕ, (δ / 2) * β (K₀ + j) ≤ h (K₀ + j) - h (K₀ + j + 1) := fun j ↦ by
      have hk_ge : K₀ ≤ K₀ + j := Nat.le_add_right K₀ j
      have hstep := hrec (K₀ + j)
      have hmul₁ : β (K₀ + j) * δ ≤ β (K₀ + j) * h (K₀ + j) :=
        mul_le_mul_of_nonneg_left (hgt (K₀ + j) hk_ge).le (hβ_nn (K₀ + j))
      have hmul₂ : M * β (K₀ + j) ^ 2 ≤ β (K₀ + j) * (δ / 2) := by
        rw [show M * β (K₀ + j) ^ 2 = β (K₀ + j) * (M * β (K₀ + j)) by ring]
        exact mul_le_mul_of_nonneg_left (hMβ_le (K₀ + j) hk_ge) (hβ_nn (K₀ + j))
      linarith
    have hsum_le : ∀ n : ℕ, ∑ j ∈ Finset.range n, β (j + K₀) ≤ h K₀ / (δ / 2) := fun n ↦ by
      rw [le_div_iff₀' (half_pos hδ), Finset.mul_sum]
      calc
        ∑ j ∈ Finset.range n, (δ / 2) * β (j + K₀) ≤
            ∑ j ∈ Finset.range n, (h (K₀ + j) - h (K₀ + j + 1)) :=
          Finset.sum_le_sum fun j _ ↦ by rw [add_comm j K₀]; exact hdec j
        _ = h (K₀ + 0) - h (K₀ + n) := Finset.sum_range_sub' (fun m ↦ h (K₀ + m)) n
        _ ≤ h K₀ := by simp only [add_zero]; linarith [hh_nn (K₀ + n)]
    exact hβ_nsum ((summable_nat_add_iff K₀).1
      (summable_of_sum_range_le (fun j ↦ hβ_nn (j + K₀)) hsum_le))
  obtain ⟨k₀, hk₀_ge, hk₀_le⟩ := hex_le
  refine ⟨k₀, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hh_nn (k₀ + m))]
  exact (h_inv k₀ hk₀_ge hk₀_le m).trans_lt (half_lt_self hε)

/-- The canonical Frank–Wolfe open-loop step sizes `2 / (k + 2)` converge to `0`. -/
theorem tendsto_frankWolfeStepSize_zero : Tendsto TauCeti.frankWolfeStepSize atTop (𝓝 0) := by
  have heq : TauCeti.frankWolfeStepSize = fun k : ℕ ↦ (2 : ℝ) / ((k : ℝ) + 2) :=
    funext TauCeti.frankWolfeStepSize_def
  rw [heq]
  exact tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- The canonical Frank–Wolfe open-loop step sizes `2 / (k + 2)` are not summable. -/
theorem not_summable_frankWolfeStepSize : ¬ Summable TauCeti.frankWolfeStepSize := by
  intro hsum
  have hle : ∀ k : ℕ, ((k + 2 : ℕ) : ℝ)⁻¹ ≤ TauCeti.frankWolfeStepSize k := fun k ↦ by
    rw [TauCeti.frankWolfeStepSize_def]
    push_cast
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 2).1
    (Summable.of_nonneg_of_le (fun k ↦ by positivity) hle hsum))

end DampedRecurrence

/-! ### 2. Normed smoothness bridge (`LipschitzOnWith` to quadratic bound and Jaggi curvature) -/

section SmoothnessBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Exact segment-integration identity** on convex `C` under `HasFDerivWithinAt` and
`LipschitzOnWith L df C`. -/
theorem integral_fderivWithin_sub_eq {C : Set E} {f : E → ℝ} {df : E → E →L[ℝ] ℝ} {L : ℝ≥0}
    (hC : Convex ℝ C) (hdf : ∀ z ∈ C, HasFDerivWithinAt f (df z) C z)
    (hlip : LipschitzOnWith L df C) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    (∫ t in (0 : ℝ)..1, (df (x + t • (y - x)) (y - x) - df x (y - x))) =
      f y - f x - df x (y - x) := by
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hγ_maps : MapsTo γ (Icc (0 : ℝ) 1) C := fun t ht ↦ hC.add_smul_sub_mem hx hy ht
  have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  have hφ_within : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (f ∘ γ) (df (γ t) (y - x)) (Icc 0 1) t := fun t ht ↦ by
    have hline : HasDerivAt γ (y - x) t := by
      simpa only [γ, id_eq, one_smul] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    exact (hdf (γ t) (hγ_maps ht)).comp_hasDerivWithinAt t hline.hasDerivWithinAt hγ_maps
  have hcont_df : ContinuousOn (fun t : ℝ ↦ df (γ t) (y - x)) (Icc 0 1) :=
    ((ContinuousLinearMap.apply ℝ ℝ (y - x)).continuous.continuousOn.comp
      (hlip.continuousOn.comp hγ_cont hγ_maps) (mapsTo_univ _ _))
  have hint : IntervalIntegrable (fun t : ℝ ↦ df (γ t) (y - x)) volume 0 1 :=
    hcont_df.intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (fun t ht ↦ (hφ_within t ht).continuousWithinAt)
    (fun t ht ↦ (hφ_within t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) hint
  have h1 : (f ∘ γ) 1 - (f ∘ γ) 0 = f y - f x := by simp [γ]
  have hsub := intervalIntegral.integral_sub hint (intervalIntegrable_const (c := df x (y - x)))
  rw [hftc, h1, intervalIntegral.integral_const, sub_zero, one_smul] at hsub
  exact hsub

/-- **Two-sided quadratic smoothness sandwich** on a convex set `C`:
`|f y - f x - df x (y - x)| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2`. -/
theorem abs_sub_sub_fderivWithin_le {C : Set E} {f : E → ℝ} {df : E → E →L[ℝ] ℝ} {L : ℝ≥0}
    (hC : Convex ℝ C) (hdf : ∀ z ∈ C, HasFDerivWithinAt f (df z) C z)
    (hlip : LipschitzOnWith L df C) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    |f y - f x - df x (y - x)| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2 := by
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hγ_maps : MapsTo γ (Icc (0 : ℝ) 1) C := fun t ht ↦ hC.add_smul_sub_mem hx hy ht
  have hint_maj : IntervalIntegrable (fun t : ℝ ↦ (L : ℝ) * ‖y - x‖ ^ 2 * t) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖df (γ t) (y - x) - df x (y - x)‖ ≤ (L : ℝ) * ‖y - x‖ ^ 2 * t := fun t ht ↦ by
    rw [Real.norm_eq_abs, show df (γ t) (y - x) - df x (y - x) = (df (γ t) - df x) (y - x) by rfl]
    have hop : |(df (γ t) - df x) (y - x)| ≤ ‖df (γ t) - df x‖ * ‖y - x‖ := by
      simpa [Real.norm_eq_abs] using (df (γ t) - df x).le_opNorm (y - x)
    have hdl : ‖df (γ t) - df x‖ ≤ (L : ℝ) * ‖γ t - x‖ := by
      simpa only [dist_eq_norm] using
        (lipschitzOnWith_iff_dist_le_mul.1 hlip) (γ t) (hγ_maps ht) x hx
    have hγsub : ‖γ t - x‖ = t * ‖y - x‖ := by simp [γ, norm_smul, Real.norm_of_nonneg ht.1]
    rw [hγsub] at hdl
    exact hop.trans ((mul_le_mul_of_nonneg_right hdl (norm_nonneg (y - x))).trans_eq (by ring))
  have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall fun t ht ↦ hpt t (Ioc_subset_Icc_self ht)) hint_maj
  rw [integral_fderivWithin_sub_eq hC hdf hlip hx hy, Real.norm_eq_abs] at hnorm_int
  refine hnorm_int.trans_eq ?_
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

/-- **Quadratic upper bound** from domain-restricted `L`-Lipschitz Fréchet derivative on convex `C`:
`f y ≤ f x + df x (y - x) + (L : ℝ) / 2 * ‖y - x‖ ^ 2`. -/
theorem apply_le_add_fderivWithin_add_half_norm_sq
    {C : Set E} {f : E → ℝ} {df : E → E →L[ℝ] ℝ} {L : ℝ≥0}
    (hC : Convex ℝ C) (hdf : ∀ z ∈ C, HasFDerivWithinAt f (df z) C z)
    (hlip : LipschitzOnWith L df C) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    f y ≤ f x + df x (y - x) + (L : ℝ) / 2 * ‖y - x‖ ^ 2 := by
  linarith [(abs_le.1 (abs_sub_sub_fderivWithin_le hC hdf hlip hx hy)).2]

/-- **Concave-maximization mirror inequality**:
`F x + dF x (y - x) - (L : ℝ) / 2 * ‖y - x‖ ^ 2 ≤ F y`. -/
theorem add_fderivWithin_sub_half_norm_sq_le
    {C : Set E} {F : E → ℝ} {dF : E → E →L[ℝ] ℝ} {L : ℝ≥0}
    (hC : Convex ℝ C) (hdF : ∀ z ∈ C, HasFDerivWithinAt F (dF z) C z)
    (hlip : LipschitzOnWith L dF C) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    F x + dF x (y - x) - (L : ℝ) / 2 * ‖y - x‖ ^ 2 ≤ F y := by
  linarith [(abs_le.1 (abs_sub_sub_fderivWithin_le hC hdF hlip hx hy)).1]

/-- **Jaggi curvature from `LipschitzOnWith` gradient** on a bounded convex set `C`. -/
theorem hasJaggiCurvatureOn_of_lipschitzOnWith
    {C : Set E} {f : E → ℝ} {df : E → E →L[ℝ] ℝ} {L : ℝ≥0}
    (hC : Convex ℝ C) (hbdd : Bornology.IsBounded C)
    (hdf : ∀ z ∈ C, HasFDerivWithinAt f (df z) C z) (hlip : LipschitzOnWith L df C) :
    TauCeti.HasJaggiCurvatureOn C ((L : ℝ) * Metric.diam C ^ 2) f (fun x ↦ (df x).toLinearMap) :=
  TauCeti.hasJaggiCurvatureOn_of_isBounded_quad_upper_bound hC hbdd L.coe_nonneg
    fun _ hx _ hy ↦ apply_le_add_fderivWithin_add_half_norm_sq hC hdf hlip hx hy

/-- **Concave Jaggi curvature from `LipschitzOnWith` gradient** on a bounded convex set `C`,
expressed for `(-F, -dF)`. -/
theorem hasJaggiCurvatureOn_neg_of_lipschitzOnWith
    {C : Set E} {F : E → ℝ} {dF : E → E →L[ℝ] ℝ} {L : ℝ≥0}
    (hC : Convex ℝ C) (hbdd : Bornology.IsBounded C)
    (hdF : ∀ z ∈ C, HasFDerivWithinAt F (dF z) C z) (hlip : LipschitzOnWith L dF C) :
    TauCeti.HasJaggiCurvatureOn C ((L : ℝ) * Metric.diam C ^ 2)
      (-F) (fun x ↦ -(dF x).toLinearMap) := by
  have hlip_neg : LipschitzOnWith L (fun x ↦ -dF x) C :=
    lipschitzOnWith_iff_dist_le_mul.2 fun x hx y hy ↦ by
      simpa only [dist_neg_neg] using (lipschitzOnWith_iff_dist_le_mul.1 hlip) x hx y hy
  have hcurv := hasJaggiCurvatureOn_of_lipschitzOnWith (f := -F) (df := fun x ↦ -dF x)
    hC hbdd (fun z hz ↦ (hdF z hz).neg) hlip_neg
  rwa [show (fun x ↦ (-dF x).toLinearMap) = fun x ↦ -(dF x).toLinearMap from
    funext fun x ↦ LinearMap.ext fun _ ↦ rfl] at hcurv

/-- **Explicit concave Jaggi curvature inequality** on a bounded convex set `C`:
`F x + η * dF x (s - x) - ((L : ℝ) * Metric.diam C ^ 2) / 2 * η ^ 2 ≤ F (x + η • (s - x))`. -/
theorem concave_jaggi_quad_lower_bound_of_lipschitzOnWith
    {C : Set E} {F : E → ℝ} {dF : E → E →L[ℝ] ℝ} {L : ℝ≥0}
    (hC : Convex ℝ C) (hbdd : Bornology.IsBounded C)
    (hdF : ∀ z ∈ C, HasFDerivWithinAt F (dF z) C z) (hlip : LipschitzOnWith L dF C)
    {x s : E} (hx : x ∈ C) (hs : s ∈ C) {η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) :
    F x + η * dF x (s - x) - ((L : ℝ) * Metric.diam C ^ 2) / 2 * η ^ 2 ≤ F (x + η • (s - x)) := by
  have hpt := (TauCeti.hasJaggiCurvatureOn_iff.1
    (hasJaggiCurvatureOn_neg_of_lipschitzOnWith hC hbdd hdF hlip)).2 x hx s hs η hη
  simp only [Pi.neg_apply, LinearMap.neg_apply, ContinuousLinearMap.coe_coe] at hpt
  linarith

end SmoothnessBridge

/-! ### 3. Vanishing-stepsize Frank–Wolfe convergence (Xu 2017 Theorem 3.3) and `O(1 / k)` rates -/

section FrankWolfeVanishing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Feasibility of Frank–Wolfe iterates in convex `C` when `y 0 ∈ C`, `s k ∈ C`, and
`β k ∈ [0, 1]`. -/
theorem frankWolfe_mem_of_convex {C : Set E} (hC : Convex ℝ C) {y s : ℕ → E} {β : ℕ → ℝ}
    (hy₀ : y 0 ∈ C) (hs : ∀ k, s k ∈ C)
    (hstep : ∀ k, y (k + 1) = (1 - β k) • y k + β k • s k)
    (hβ_nn : ∀ k, 0 ≤ β k) (hβ_le : ∀ k, β k ≤ 1) (k : ℕ) :
    y k ∈ C := by
  induction k with
  | zero => exact hy₀
  | succ m ihm =>
    rw [hstep m]
    exact hC ihm (hs m) (sub_nonneg.2 (hβ_le m)) (hβ_nn m) (sub_add_cancel 1 (β m))

/-- **Vanishing-stepsize Frank–Wolfe convergence for convex minimization (Xu 2017 Theorem 3.3).**
On compact convex `C ⊆ E`, if `(f, df)` has Jaggi curvature `Ccurv` and supporting inequality
`f u + df u (w - u) ≤ f w`, and `y` uses `β k ∈ [0, 1]` with `β k → 0` and `¬ Summable β`, then
`f (y k) → sInf (f '' C)` and every `MapClusterPt yStar atTop y` satisfies
`yStar ∈ C ∧ IsMinOn f C yStar`. -/
theorem tendsto_and_isMinOn_of_frankWolfe_vanishing
    {C : Set E} {Ccurv : ℝ} {f : E → ℝ} {df : E → E →L[ℝ] ℝ} {y s : ℕ → E} {β : ℕ → ℝ}
    (hC_conv : Convex ℝ C) (hC_comp : IsCompact C)
    (hcurv : TauCeti.HasJaggiCurvatureOn C Ccurv f (fun x ↦ (df x).toLinearMap))
    (hsupp : ∀ u ∈ C, ∀ w ∈ C, f u + df u (w - u) ≤ f w)
    (hy₀ : y 0 ∈ C) (hs : ∀ k, s k ∈ C)
    (hstep : ∀ k, y (k + 1) = (1 - β k) • y k + β k • s k)
    (hmin : ∀ k, IsMinOn (fun z ↦ df (y k) (z - y k)) C (s k))
    (hβ_nn : ∀ k, 0 ≤ β k) (hβ_le : ∀ k, β k ≤ 1)
    (hβ_tend : Tendsto β atTop (𝓝 0)) (hβ_nsum : ¬ Summable β) :
    Tendsto (fun k ↦ f (y k)) atTop (𝓝 (sInf (f '' C))) ∧
      ∀ yStar, MapClusterPt yStar atTop y → yStar ∈ C ∧ IsMinOn f C yStar := by
  have hyC : ∀ k, y k ∈ C := frankWolfe_mem_of_convex hC_conv hy₀ hs hstep hβ_nn hβ_le
  have hne : C.Nonempty := ⟨y 0, hy₀⟩
  have hbdd : BddBelow (f '' C) :=
    bddBelow_image_of_supporting_isBounded hC_comp.isBounded hy₀ hsupp
  set fStar : ℝ := sInf (f '' C)
  have hfStar_le : ∀ z ∈ C, fStar ≤ f z := fun z hz ↦ csInf_le hbdd ⟨z, hz, rfl⟩
  have hh_nn : ∀ k, 0 ≤ f (y k) - fStar := fun k ↦ sub_nonneg.2 (hfStar_le (y k) (hyC k))
  have hrec : ∀ k, f (y (k + 1)) - fStar ≤
      (1 - β k) * (f (y k) - fStar) + (Ccurv / 2) * β k ^ 2 := fun k ↦ by
    have hpt : (1 - β k) • y k + β k • s k = y k + β k • (s k - y k) := by module
    have hjaggi := (TauCeti.hasJaggiCurvatureOn_iff.1 hcurv).2
      (y k) (hyC k) (s k) (hs k) (β k) ⟨hβ_nn k, hβ_le k⟩
    rw [← hpt, ← hstep k] at hjaggi
    have hfz : ∀ z ∈ C, f (y (k + 1)) ≤ (1 - β k) * f (y k) + β k * f z + Ccurv / 2 * β k ^ 2 :=
      fun z hz ↦ by
        have hlin : df (y k) (s k - y k) ≤ f z - f (y k) := by
          have h1 : df (y k) (s k - y k) ≤ df (y k) (z - y k) := hmin k hz
          have h2 : f (y k) + df (y k) (z - y k) ≤ f z := hsupp (y k) (hyC k) z hz
          linarith
        have hmul := mul_le_mul_of_nonneg_left hlin (hβ_nn k)
        simp only [ContinuousLinearMap.coe_coe] at hjaggi
        linarith
    rcases (hβ_nn k).eq_or_lt with h0 | hpos
    · have hself := hfz (y k) (hyC k)
      rw [← h0] at hself ⊢
      linarith
    · have hinf : (f (y (k + 1)) - (1 - β k) * f (y k) - Ccurv / 2 * β k ^ 2) / β k ≤ fStar := by
        refine le_csInf (hne.image f) ?_
        rintro _ ⟨z, hz, rfl⟩
        exact (div_le_iff₀ hpos).2 (by linarith [hfz z hz])
      linarith [(div_le_iff₀ hpos).1 hinf]
  have hf_tend : Tendsto (fun k ↦ f (y k)) atTop (𝓝 fStar) := by
    have hgap := tendsto_zero_of_subseq_damped_recurrence hh_nn
      (div_nonneg (TauCeti.hasJaggiCurvatureOn_iff.1 hcurv).1 zero_le_two)
      hrec hβ_nn hβ_le hβ_tend hβ_nsum
    simpa only [sub_add_cancel, zero_add] using hgap.add_const fStar
  refine ⟨hf_tend, fun yStar hcl ↦ ?_⟩
  have hyStarC : yStar ∈ C := hC_comp.isClosed.mem_of_mapClusterPt hcl (Eventually.of_forall hyC)
  refine ⟨hyStarC, isMinOn_iff.2 fun z hz ↦ ?_⟩
  let 𝓖 : Filter ℕ := atTop ⊓ Filter.comap y (𝓝 yStar)
  have hG_ne : 𝓖.NeBot := neBot_inf_comap_of_mapClusterPt hcl
  have hy_lim : Tendsto y 𝓖 (𝓝 yStar) := Filter.tendsto_comap.mono_left inf_le_right
  have hdf_lim : Tendsto (fun k ↦ f yStar + df yStar (y k - yStar)) 𝓖 (𝓝 (f yStar)) := by
    have hzero : Tendsto (fun k ↦ df yStar (y k - yStar)) 𝓖 (𝓝 0) := by
      simpa only [Function.comp_def, sub_self, map_zero] using
        (df yStar).continuous.continuousAt.tendsto.comp
          (hy_lim.sub (tendsto_const_nhds (x := yStar)))
    simpa only [add_zero] using tendsto_const_nhds.add hzero
  have hyStar_le : f yStar ≤ fStar := le_of_tendsto_of_tendsto hdf_lim
    (hf_tend.mono_left inf_le_left)
    (Eventually.of_forall fun k ↦ hsupp yStar hyStarC (y k) (hyC k))
  exact hyStar_le.trans (hfStar_le z hz)

/-- Existence of an optimal cluster point for a vanishing-stepsize Frank–Wolfe trajectory on a
compact convex set. -/
theorem exists_mapClusterPt_isMinOn_of_frankWolfe_vanishing
    {C : Set E} {Ccurv : ℝ} {f : E → ℝ} {df : E → E →L[ℝ] ℝ} {y s : ℕ → E} {β : ℕ → ℝ}
    (hC_conv : Convex ℝ C) (hC_comp : IsCompact C)
    (hcurv : TauCeti.HasJaggiCurvatureOn C Ccurv f (fun x ↦ (df x).toLinearMap))
    (hsupp : ∀ u ∈ C, ∀ w ∈ C, f u + df u (w - u) ≤ f w)
    (hy₀ : y 0 ∈ C) (hs : ∀ k, s k ∈ C)
    (hstep : ∀ k, y (k + 1) = (1 - β k) • y k + β k • s k)
    (hmin : ∀ k, IsMinOn (fun z ↦ df (y k) (z - y k)) C (s k))
    (hβ_nn : ∀ k, 0 ≤ β k) (hβ_le : ∀ k, β k ≤ 1)
    (hβ_tend : Tendsto β atTop (𝓝 0)) (hβ_nsum : ¬ Summable β) :
    ∃ yStar ∈ C, MapClusterPt yStar atTop y ∧ IsMinOn f C yStar := by
  have hyC := frankWolfe_mem_of_convex hC_conv hy₀ hs hstep hβ_nn hβ_le
  obtain ⟨yStar, hyStarC, hcl⟩ :=
    hC_comp.exists_mapClusterPt (f := atTop) (tendsto_principal.2 (Eventually.of_forall hyC))
  exact ⟨yStar, hyStarC, hcl, (tendsto_and_isMinOn_of_frankWolfe_vanishing hC_conv hC_comp hcurv
    hsupp hy₀ hs hstep hmin hβ_nn hβ_le hβ_tend hβ_nsum).2 yStar hcl |>.2⟩

/-- Full iterate convergence `Tendsto y atTop (𝓝 xStar)` when `xStar ∈ C` is the unique minimizer
of `f` on `C`. -/
theorem tendsto_of_unique_isMinOn_frankWolfe_vanishing
    {C : Set E} {Ccurv : ℝ} {f : E → ℝ} {df : E → E →L[ℝ] ℝ} {y s : ℕ → E} {β : ℕ → ℝ}
    {xStar : E}
    (hC_conv : Convex ℝ C) (hC_comp : IsCompact C)
    (hcurv : TauCeti.HasJaggiCurvatureOn C Ccurv f (fun x ↦ (df x).toLinearMap))
    (hsupp : ∀ u ∈ C, ∀ w ∈ C, f u + df u (w - u) ≤ f w)
    (huniq : ∀ u ∈ C, IsMinOn f C u → u = xStar)
    (hy₀ : y 0 ∈ C) (hs : ∀ k, s k ∈ C)
    (hstep : ∀ k, y (k + 1) = (1 - β k) • y k + β k • s k)
    (hmin : ∀ k, IsMinOn (fun z ↦ df (y k) (z - y k)) C (s k))
    (hβ_nn : ∀ k, 0 ≤ β k) (hβ_le : ∀ k, β k ≤ 1)
    (hβ_tend : Tendsto β atTop (𝓝 0)) (hβ_nsum : ¬ Summable β) :
    Tendsto y atTop (𝓝 xStar) :=
  hC_comp.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall (frankWolfe_mem_of_convex hC_conv hy₀ hs hstep hβ_nn hβ_le))
    fun z hz hclz ↦ huniq z hz ((tendsto_and_isMinOn_of_frankWolfe_vanishing hC_conv hC_comp hcurv
      hsupp hy₀ hs hstep hmin hβ_nn hβ_le hβ_tend hβ_nsum).2 z hclz).2

/-- **Smooth convex vanishing-stepsize Frank–Wolfe convergence (Xu 2017 Theorem 3.3).** -/
theorem tendsto_and_isMinOn_of_smooth_convex_frankWolfe_vanishing
    {C : Set E} {f : E → ℝ} {df : E → E →L[ℝ] ℝ} {L : ℝ≥0} {y s : ℕ → E} {β : ℕ → ℝ}
    (hC_comp : IsCompact C) (hf : ConvexOn ℝ C f)
    (hdf : ∀ x ∈ C, HasFDerivWithinAt f (df x) C x) (hlip : LipschitzOnWith L df C)
    (hy₀ : y 0 ∈ C) (hs : ∀ k, s k ∈ C)
    (hstep : ∀ k, y (k + 1) = (1 - β k) • y k + β k • s k)
    (hmin : ∀ k, IsMinOn (fun z ↦ df (y k) (z - y k)) C (s k))
    (hβ_nn : ∀ k, 0 ≤ β k) (hβ_le : ∀ k, β k ≤ 1)
    (hβ_tend : Tendsto β atTop (𝓝 0)) (hβ_nsum : ¬ Summable β) :
    Tendsto (fun k ↦ f (y k)) atTop (𝓝 (sInf (f '' C))) ∧
      ∀ yStar, MapClusterPt yStar atTop y → yStar ∈ C ∧ IsMinOn f C yStar :=
  tendsto_and_isMinOn_of_frankWolfe_vanishing hf.1 hC_comp
    (hasJaggiCurvatureOn_of_lipschitzOnWith hf.1 hC_comp.isBounded hdf hlip)
    (fun _ hu _ hw ↦ supporting_of_convexOn_hasFDerivWithinAt hf hdf hu hw)
    hy₀ hs hstep hmin hβ_nn hβ_le hβ_tend hβ_nsum

/-- **Vanishing-stepsize Frank–Wolfe convergence for concave maximization (Xu 2017).** -/
theorem tendsto_and_isMaxOn_of_frankWolfe_vanishing
    {C : Set E} {Ccurv : ℝ} {F : E → ℝ} {dF : E → E →L[ℝ] ℝ} {y s : ℕ → E} {β : ℕ → ℝ}
    (hC_conv : Convex ℝ C) (hC_comp : IsCompact C)
    (hcurv : TauCeti.HasJaggiCurvatureOn C Ccurv (-F) (fun x ↦ -(dF x).toLinearMap))
    (hsupp : ∀ u ∈ C, ∀ w ∈ C, F w ≤ F u + dF u (w - u))
    (hy₀ : y 0 ∈ C) (hs : ∀ k, s k ∈ C)
    (hstep : ∀ k, y (k + 1) = (1 - β k) • y k + β k • s k)
    (hmax : ∀ k, IsMaxOn (fun z ↦ dF (y k) (z - y k)) C (s k))
    (hβ_nn : ∀ k, 0 ≤ β k) (hβ_le : ∀ k, β k ≤ 1)
    (hβ_tend : Tendsto β atTop (𝓝 0)) (hβ_nsum : ¬ Summable β) :
    Tendsto (fun k ↦ F (y k)) atTop (𝓝 (sSup (F '' C))) ∧
      ∀ yStar, MapClusterPt yStar atTop y → yStar ∈ C ∧ IsMaxOn F C yStar := by
  have hcurv' : TauCeti.HasJaggiCurvatureOn C Ccurv (-F) (fun x ↦ (-dF x).toLinearMap) := by
    rwa [show (fun x ↦ (-dF x).toLinearMap) = fun x ↦ -(dF x).toLinearMap from
      funext fun x ↦ LinearMap.ext fun _ ↦ rfl]
  have hsupp' : ∀ u ∈ C, ∀ w ∈ C, (-F) u + (-dF u) (w - u) ≤ (-F) w := fun u hu w hw ↦ by
    simp only [Pi.neg_apply, neg_apply]; linarith [hsupp u hu w hw]
  have hmin' : ∀ k, IsMinOn (fun z ↦ (-dF (y k)) (z - y k)) C (s k) := fun k z hz ↦ by
    simp only [neg_apply, neg_le_neg_iff]; exact hmax k hz
  obtain ⟨htend, hclus⟩ := tendsto_and_isMinOn_of_frankWolfe_vanishing
    hC_conv hC_comp hcurv' hsupp' hy₀ hs hstep hmin' hβ_nn hβ_le hβ_tend hβ_nsum
  rw [image_neg_eq, Real.sInf_neg] at htend
  refine ⟨by simpa only [Pi.neg_apply, neg_neg] using htend.neg, fun yStar hcl ↦ ?_⟩
  obtain ⟨hyStarC, hmin_neg⟩ := hclus yStar hcl
  exact ⟨hyStarC, fun z hz ↦ neg_le_neg_iff.1 (hmin_neg hz)⟩

/-- **Smooth concave vanishing-stepsize Frank–Wolfe convergence (Xu 2017 Theorem 3.3).** -/
theorem tendsto_and_isMaxOn_of_smooth_concave_frankWolfe_vanishing
    {C : Set E} {F : E → ℝ} {dF : E → E →L[ℝ] ℝ} {L : ℝ≥0} {y s : ℕ → E} {β : ℕ → ℝ}
    (hC_comp : IsCompact C) (hF : ConcaveOn ℝ C F)
    (hdF : ∀ x ∈ C, HasFDerivWithinAt F (dF x) C x) (hlip : LipschitzOnWith L dF C)
    (hy₀ : y 0 ∈ C) (hs : ∀ k, s k ∈ C)
    (hstep : ∀ k, y (k + 1) = (1 - β k) • y k + β k • s k)
    (hmax : ∀ k, IsMaxOn (fun z ↦ dF (y k) (z - y k)) C (s k))
    (hβ_nn : ∀ k, 0 ≤ β k) (hβ_le : ∀ k, β k ≤ 1)
    (hβ_tend : Tendsto β atTop (𝓝 0)) (hβ_nsum : ¬ Summable β) :
    Tendsto (fun k ↦ F (y k)) atTop (𝓝 (sSup (F '' C))) ∧
      ∀ yStar, MapClusterPt yStar atTop y → yStar ∈ C ∧ IsMaxOn F C yStar :=
  tendsto_and_isMaxOn_of_frankWolfe_vanishing hF.1 hC_comp
    (hasJaggiCurvatureOn_neg_of_lipschitzOnWith hF.1 hC_comp.isBounded hdF hlip)
    (fun _ hu _ hw ↦ supporting_of_concaveOn_hasFDerivWithinAt hF hdF hu hw)
    hy₀ hs hstep hmax hβ_nn hβ_le hβ_tend hβ_nsum

/-! ### `O(1 / k)` rate specializations for `TauCeti.frankWolfeStepSize` -/

/-- Exact Frank–Wolfe trajectory with `TauCeti.frankWolfeStepSize` satisfies
`TauCeti.IsFrankWolfeSeqOn C Ccurv 0`. -/
theorem isFrankWolfeSeqOn_of_isMinOn
    {C : Set E} (hC_conv : Convex ℝ C) (Ccurv : ℝ) {df : E → E →L[ℝ] ℝ} {y s : ℕ → E}
    (hy₀ : y 0 ∈ C) (hs : ∀ k, s k ∈ C)
    (hstep : ∀ k, y (k + 1) = (1 - TauCeti.frankWolfeStepSize k) • y k +
      TauCeti.frankWolfeStepSize k • s k)
    (hmin : ∀ k, IsMinOn (fun z ↦ df (y k) (z - y k)) C (s k)) :
    TauCeti.IsFrankWolfeSeqOn C Ccurv 0 (fun x ↦ (df x).toLinearMap) y := by
  have hyC := frankWolfe_mem_of_convex hC_conv hy₀ hs hstep
    TauCeti.frankWolfeStepSize_nonneg TauCeti.frankWolfeStepSize_le_one
  refine (TauCeti.isFrankWolfeSeqOn_iff).2 ⟨hyC, fun k ↦ ⟨s k, hs k, hstep k, fun z hz ↦ ?_⟩⟩
  simp only [ContinuousLinearMap.coe_coe, mul_zero, zero_mul, add_zero]
  exact hmin k hz

/-- Concave-maximization Frank–Wolfe trajectory with `TauCeti.frankWolfeStepSize` satisfies
`TauCeti.IsFrankWolfeSeqOn C Ccurv 0` for `-dF`. -/
theorem isFrankWolfeSeqOn_neg_of_isMaxOn
    {C : Set E} (hC_conv : Convex ℝ C) (Ccurv : ℝ) {dF : E → E →L[ℝ] ℝ} {y s : ℕ → E}
    (hy₀ : y 0 ∈ C) (hs : ∀ k, s k ∈ C)
    (hstep : ∀ k, y (k + 1) = (1 - TauCeti.frankWolfeStepSize k) • y k +
      TauCeti.frankWolfeStepSize k • s k)
    (hmax : ∀ k, IsMaxOn (fun z ↦ dF (y k) (z - y k)) C (s k)) :
    TauCeti.IsFrankWolfeSeqOn C Ccurv 0 (fun x ↦ -(dF x).toLinearMap) y := by
  have hyC := frankWolfe_mem_of_convex hC_conv hy₀ hs hstep
    TauCeti.frankWolfeStepSize_nonneg TauCeti.frankWolfeStepSize_le_one
  refine (TauCeti.isFrankWolfeSeqOn_iff).2 ⟨hyC, fun k ↦ ⟨s k, hs k, hstep k, fun z hz ↦ ?_⟩⟩
  simp only [LinearMap.neg_apply, ContinuousLinearMap.coe_coe, mul_zero, zero_mul, add_zero,
    neg_le_neg_iff]
  exact hmax k hz

/-- **`O(1 / k)` rate and convergence for convex Frank–Wolfe with `TauCeti.frankWolfeStepSize`.** -/
theorem sub_sInf_le_of_isFrankWolfeSeqOn
    {C : Set E} {Ccurv : ℝ} {f : E → ℝ} {df : E → E →L[ℝ] ℝ} {y : ℕ → E}
    (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C) (hC_comp : IsCompact C)
    (hcurv : TauCeti.HasJaggiCurvatureOn C Ccurv f (fun x ↦ (df x).toLinearMap))
    (hsupp : ∀ u ∈ C, ∀ w ∈ C, f u + df u (w - u) ≤ f w)
    (hseq : TauCeti.IsFrankWolfeSeqOn C Ccurv 0 (fun x ↦ (df x).toLinearMap) y) :
    (∀ k : ℕ, 1 ≤ k → f (y k) - sInf (f '' C) ≤ 2 * Ccurv / ((k : ℝ) + 2)) ∧
      Tendsto (fun k ↦ f (y k)) atTop (𝓝 (sInf (f '' C))) ∧
      ∀ yStar, MapClusterPt yStar atTop y → yStar ∈ C ∧ IsMinOn f C yStar := by
  classical
  have hrate : ∀ k : ℕ, 1 ≤ k → f (y k) - sInf (f '' C) ≤ 2 * Ccurv / ((k : ℝ) + 2) := fun k hk ↦ by
    have hle : f (y k) - 2 * Ccurv / ((k : ℝ) + 2) ≤ sInf (f '' C) := by
      refine le_csInf (hC_ne.image f) ?_
      rintro _ ⟨z, hz, rfl⟩
      have hj := TauCeti.sub_le_of_isFrankWolfeSeqOn le_rfl hcurv hsupp hseq hz hk
      simp only [add_zero, mul_one] at hj
      linarith
    linarith
  have hsteps := fun k ↦ ((TauCeti.isFrankWolfeSeqOn_iff).1 hseq).2 k
  choose s hs hstep horacle using hsteps
  have hmin : ∀ k, IsMinOn (fun z ↦ df (y k) (z - y k)) C (s k) := fun k z hz ↦ by
    have hor := horacle k z hz
    simp only [ContinuousLinearMap.coe_coe, mul_zero, zero_mul, add_zero] at hor
    exact hor
  obtain ⟨htend, hclus⟩ := tendsto_and_isMinOn_of_frankWolfe_vanishing hC_conv hC_comp hcurv hsupp
    (hseq.mem 0) hs hstep hmin TauCeti.frankWolfeStepSize_nonneg
    TauCeti.frankWolfeStepSize_le_one tendsto_frankWolfeStepSize_zero
    not_summable_frankWolfeStepSize
  exact ⟨hrate, htend, hclus⟩

/-- **`O(1 / k)` rate specialization for smooth convex minimization with
`TauCeti.frankWolfeStepSize`.** -/
theorem sub_sInf_le_of_smooth_convex_frankWolfeStepSize
    {C : Set E} {f : E → ℝ} {df : E → E →L[ℝ] ℝ} {L : ℝ≥0} {y s : ℕ → E}
    (hC_comp : IsCompact C) (hf : ConvexOn ℝ C f)
    (hdf : ∀ x ∈ C, HasFDerivWithinAt f (df x) C x) (hlip : LipschitzOnWith L df C)
    (hy₀ : y 0 ∈ C) (hs : ∀ k, s k ∈ C)
    (hstep : ∀ k, y (k + 1) = (1 - TauCeti.frankWolfeStepSize k) • y k +
      TauCeti.frankWolfeStepSize k • s k)
    (hmin : ∀ k, IsMinOn (fun z ↦ df (y k) (z - y k)) C (s k)) :
    (∀ k : ℕ, 1 ≤ k →
      f (y k) - sInf (f '' C) ≤ 2 * ((L : ℝ) * Metric.diam C ^ 2) / ((k : ℝ) + 2)) ∧
      Tendsto (fun k ↦ f (y k)) atTop (𝓝 (sInf (f '' C))) ∧
      ∀ yStar, MapClusterPt yStar atTop y → yStar ∈ C ∧ IsMinOn f C yStar :=
  sub_sInf_le_of_isFrankWolfeSeqOn ⟨y 0, hy₀⟩ hf.1 hC_comp
    (hasJaggiCurvatureOn_of_lipschitzOnWith hf.1 hC_comp.isBounded hdf hlip)
    (fun _ hu _ hw ↦ supporting_of_convexOn_hasFDerivWithinAt hf hdf hu hw)
    (isFrankWolfeSeqOn_of_isMinOn hf.1 _ hy₀ hs hstep hmin)

/-- **`O(1 / k)` rate and convergence for concave Frank–Wolfe maximization with
`TauCeti.frankWolfeStepSize`.** -/
theorem sSup_sub_le_of_isFrankWolfeSeqOn_neg
    {C : Set E} {Ccurv : ℝ} {F : E → ℝ} {dF : E → E →L[ℝ] ℝ} {y : ℕ → E}
    (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C) (hC_comp : IsCompact C)
    (hcurv : TauCeti.HasJaggiCurvatureOn C Ccurv (-F) (fun x ↦ -(dF x).toLinearMap))
    (hsupp : ∀ u ∈ C, ∀ w ∈ C, F w ≤ F u + dF u (w - u))
    (hseq : TauCeti.IsFrankWolfeSeqOn C Ccurv 0 (fun x ↦ -(dF x).toLinearMap) y) :
    (∀ k : ℕ, 1 ≤ k → sSup (F '' C) - F (y k) ≤ 2 * Ccurv / ((k : ℝ) + 2)) ∧
      Tendsto (fun k ↦ F (y k)) atTop (𝓝 (sSup (F '' C))) ∧
      ∀ yStar, MapClusterPt yStar atTop y → yStar ∈ C ∧ IsMaxOn F C yStar := by
  have hcurv' : TauCeti.HasJaggiCurvatureOn C Ccurv (-F) (fun x ↦ (-dF x).toLinearMap) := by
    rwa [show (fun x ↦ (-dF x).toLinearMap) = fun x ↦ -(dF x).toLinearMap from
      funext fun x ↦ LinearMap.ext fun _ ↦ rfl]
  have hseq' : TauCeti.IsFrankWolfeSeqOn C Ccurv 0 (fun x ↦ (-dF x).toLinearMap) y := by
    rwa [show (fun x ↦ (-dF x).toLinearMap) = fun x ↦ -(dF x).toLinearMap from
      funext fun x ↦ LinearMap.ext fun _ ↦ rfl]
  have hsupp' : ∀ u ∈ C, ∀ w ∈ C, (-F) u + (-dF u) (w - u) ≤ (-F) w := fun u hu w hw ↦ by
    simp only [Pi.neg_apply, neg_apply]; linarith [hsupp u hu w hw]
  obtain ⟨hrate, htend, hclus⟩ := sub_sInf_le_of_isFrankWolfeSeqOn
    hC_ne hC_conv hC_comp hcurv' hsupp' hseq'
  rw [image_neg_eq, Real.sInf_neg] at hrate htend
  refine ⟨fun k hk ↦ by simpa only [Pi.neg_apply, neg_sub_neg] using hrate k hk,
    by simpa only [Pi.neg_apply, neg_neg] using htend.neg, fun yStar hcl ↦ ?_⟩
  obtain ⟨hyStarC, hmin_neg⟩ := hclus yStar hcl
  exact ⟨hyStarC, fun z hz ↦ neg_le_neg_iff.1 (hmin_neg hz)⟩

/-- **`O(1 / k)` rate specialization for smooth concave maximization with
`TauCeti.frankWolfeStepSize`.** -/
theorem sSup_sub_le_of_smooth_concave_frankWolfeStepSize
    {C : Set E} {F : E → ℝ} {dF : E → E →L[ℝ] ℝ} {L : ℝ≥0} {y s : ℕ → E}
    (hC_comp : IsCompact C) (hF : ConcaveOn ℝ C F)
    (hdF : ∀ x ∈ C, HasFDerivWithinAt F (dF x) C x) (hlip : LipschitzOnWith L dF C)
    (hy₀ : y 0 ∈ C) (hs : ∀ k, s k ∈ C)
    (hstep : ∀ k, y (k + 1) = (1 - TauCeti.frankWolfeStepSize k) • y k +
      TauCeti.frankWolfeStepSize k • s k)
    (hmax : ∀ k, IsMaxOn (fun z ↦ dF (y k) (z - y k)) C (s k)) :
    (∀ k : ℕ, 1 ≤ k →
      sSup (F '' C) - F (y k) ≤ 2 * ((L : ℝ) * Metric.diam C ^ 2) / ((k : ℝ) + 2)) ∧
      Tendsto (fun k ↦ F (y k)) atTop (𝓝 (sSup (F '' C))) ∧
      ∀ yStar, MapClusterPt yStar atTop y → yStar ∈ C ∧ IsMaxOn F C yStar :=
  sSup_sub_le_of_isFrankWolfeSeqOn_neg ⟨y 0, hy₀⟩ hF.1 hC_comp
    (hasJaggiCurvatureOn_neg_of_lipschitzOnWith hF.1 hC_comp.isBounded hdF hlip)
    (fun _ hu _ hw ↦ supporting_of_concaveOn_hasFDerivWithinAt hF hdF hu hw)
    (isFrankWolfeSeqOn_neg_of_isMaxOn hF.1 _ hy₀ hs hstep hmax)

end FrankWolfeVanishing

/-! ### 4. Minimax saddle-point lifting for unique continuous inner minimizer -/

section MinimaxLifting

/-- Canonical inner minimizer selector choosing an `x ∈ X` minimizing `u ↦ J u y` over `X`
whenever one exists (and defaulting to `hX.some` otherwise). -/
noncomputable def uniqueInnerMin {E₁ E₂ : Type*} (X : Set E₁) (hX : X.Nonempty)
    (J : E₁ → E₂ → ℝ) (y : E₂) : E₁ :=
  @dite E₁ (∃ x ∈ X, IsMinOn (fun u ↦ J u y) X x) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ hX.some)

/-- Defining formula for `Optimization.uniqueInnerMin`. -/
theorem uniqueInnerMin_def {E₁ E₂ : Type*} (X : Set E₁) (hX : X.Nonempty)
    (J : E₁ → E₂ → ℝ) (y : E₂) :
    uniqueInnerMin X hX J y =
      @dite E₁ (∃ x ∈ X, IsMinOn (fun u ↦ J u y) X x) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ hX.some) := rfl

/-- Feasibility `uniqueInnerMin X hX J y ∈ X` whenever an inner minimizer exists. -/
theorem uniqueInnerMin_mem_of_exists {E₁ E₂ : Type*} {X : Set E₁} (hX : X.Nonempty)
    {J : E₁ → E₂ → ℝ} {y : E₂} (hex : ∃ x ∈ X, IsMinOn (fun u ↦ J u y) X x) :
    uniqueInnerMin X hX J y ∈ X := by
  rw [uniqueInnerMin_def, dite_eq_left hex]
  exact hex.choose_spec.1

/-- Optimality `IsMinOn (fun u ↦ J u y) X (uniqueInnerMin X hX J y)` when a minimizer exists. -/
theorem isMinOn_uniqueInnerMin_of_exists {E₁ E₂ : Type*} {X : Set E₁} (hX : X.Nonempty)
    {J : E₁ → E₂ → ℝ} {y : E₂} (hex : ∃ x ∈ X, IsMinOn (fun u ↦ J u y) X x) :
    IsMinOn (fun u ↦ J u y) X (uniqueInnerMin X hX J y) := by
  rw [uniqueInnerMin_def, dite_eq_left hex]
  exact hex.choose_spec.2

/-- Uniqueness characterization for `uniqueInnerMin` under `∃! x, x ∈ X ∧ IsMinOn ...`. -/
theorem eq_uniqueInnerMin_of_isMinOn {E₁ E₂ : Type*} {X : Set E₁} (hX : X.Nonempty)
    {J : E₁ → E₂ → ℝ} {y : E₂} (huniq : ∃! x, x ∈ X ∧ IsMinOn (fun u ↦ J u y) X x)
    {x : E₁} (hx : x ∈ X) (hmin : IsMinOn (fun u ↦ J u y) X x) :
    x = uniqueInnerMin X hX J y :=
  have hex : ∃ u ∈ X, IsMinOn (fun z ↦ J z y) X u := ⟨x, hx, hmin⟩
  huniq.unique ⟨hx, hmin⟩
    ⟨uniqueInnerMin_mem_of_exists hX hex, isMinOn_uniqueInnerMin_of_exists hX hex⟩

/-- Outer envelope value identity `sInf ((fun x ↦ J x y) '' X) = J (uniqueInnerMin X hX J y) y`. -/
theorem sInf_image_eq_apply_uniqueInnerMin {E₁ E₂ : Type*} {X : Set E₁} (hX : X.Nonempty)
    {J : E₁ → E₂ → ℝ} {y : E₂} (hex : ∃ x ∈ X, IsMinOn (fun u ↦ J u y) X x) :
    sInf ((fun x ↦ J x y) '' X) = J (uniqueInnerMin X hX J y) y :=
  IsLeast.csInf_eq ⟨⟨uniqueInnerMin X hX J y, uniqueInnerMin_mem_of_exists hX hex, rfl⟩, by
    rintro _ ⟨x, hx, rfl⟩; exact isMinOn_uniqueInnerMin_of_exists hX hex hx⟩

/-- **Saddle-point lifting from outer envelope maximizer.**
If `(x̃, ỹ) ∈ X ×ˢ Y` is a saddle point of `J`, `y* ∈ Y` maximizes
`y ↦ sInf ((fun x ↦ J x y) '' X)` over `Y`, and `xBest y*` is the unique minimizer of
`u ↦ J u y*` on `X`, then `IsSaddlePointOn X Y J (xBest y*) y*` and `xBest y* = x̃`. -/
theorem isSaddlePointOn_of_isMaxOn_sInf {E₁ E₂ : Type*}
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ} {xBest : E₂ → E₁}
    {yStar : E₂} {xTilde : E₁} {yTilde : E₂}
    (hyStar : yStar ∈ Y)
    (hmax : IsMaxOn (fun y ↦ sInf ((fun x ↦ J x y) '' X)) Y yStar)
    (hxTilde : xTilde ∈ X) (hyTilde : yTilde ∈ Y)
    (hsaddle : IsSaddlePointOn X Y J xTilde yTilde)
    (hxBest_mem : xBest yStar ∈ X)
    (hxBest_min : IsMinOn (fun u ↦ J u yStar) X (xBest yStar))
    (huniq : ∀ u ∈ X, IsMinOn (fun z ↦ J z yStar) X u → u = xBest yStar) :
    IsSaddlePointOn X Y J (xBest yStar) yStar ∧ xBest yStar = xTilde := by
  have hF_tilde : sInf ((fun x ↦ J x yTilde) '' X) = J xTilde yTilde :=
    IsLeast.csInf_eq
      ⟨⟨xTilde, hxTilde, rfl⟩, by rintro _ ⟨u, hu, rfl⟩; exact hsaddle u hu yTilde hyTilde⟩
  have hF_star : sInf ((fun x ↦ J x yStar) '' X) = J (xBest yStar) yStar :=
    IsLeast.csInf_eq ⟨⟨xBest yStar, hxBest_mem, rfl⟩, by rintro _ ⟨u, hu, rfl⟩; exact hxBest_min hu⟩
  have h1 : J xTilde yTilde ≤ J (xBest yStar) yStar := by
    rw [← hF_tilde, ← hF_star]; exact hmax hyTilde
  have h2 : J (xBest yStar) yStar ≤ J xTilde yStar := hxBest_min hxTilde
  have h3 : J xTilde yStar ≤ J xTilde yTilde := hsaddle xTilde hxTilde yStar hyStar
  have heq_val : J xTilde yStar = J (xBest yStar) yStar := le_antisymm (h3.trans h1) h2
  have heq_saddle : J (xBest yStar) yStar = J xTilde yTilde := le_antisymm (h2.trans h3) h1
  have hxb_eq : xBest yStar = xTilde :=
    (huniq xTilde hxTilde (isMinOn_iff.2 fun u hu ↦ by rw [heq_val]; exact hxBest_min hu)).symm
  refine ⟨fun x hx y hy ↦ ?_, hxb_eq⟩
  calc
    J (xBest yStar) y = J xTilde y := by rw [hxb_eq]
    _ ≤ J xTilde yTilde := hsaddle xTilde hxTilde y hy
    _ = J (xBest yStar) yStar := heq_saddle.symm
    _ ≤ J x yStar := hxBest_min hx

/-- `uniqueInnerMin` specialization of `isSaddlePointOn_of_isMaxOn_sInf`. -/
theorem isSaddlePointOn_uniqueInnerMin_of_isMaxOn {E₁ E₂ : Type*}
    {X : Set E₁} (hX : X.Nonempty) {Y : Set E₂} {J : E₁ → E₂ → ℝ}
    {yStar : E₂} {xTilde : E₁} {yTilde : E₂}
    (hyStar : yStar ∈ Y)
    (hmax : IsMaxOn (fun y ↦ sInf ((fun x ↦ J x y) '' X)) Y yStar)
    (hxTilde : xTilde ∈ X) (hyTilde : yTilde ∈ Y)
    (hsaddle : IsSaddlePointOn X Y J xTilde yTilde)
    (huniq : ∃! x, x ∈ X ∧ IsMinOn (fun u ↦ J u yStar) X x) :
    IsSaddlePointOn X Y J (uniqueInnerMin X hX J yStar) yStar :=
  (isSaddlePointOn_of_isMaxOn_sInf hyStar hmax hxTilde hyTilde hsaddle
    (uniqueInnerMin_mem_of_exists hX huniq.exists)
    (isMinOn_uniqueInnerMin_of_exists hX huniq.exists)
    (fun _ hu hmin ↦ eq_uniqueInnerMin_of_isMinOn hX huniq hu hmin)).1

/-- Convergence of the outer envelope along `y k ∈ Y` transfers to `J (xBest (y k)) (y k)`. -/
theorem tendsto_apply_sInf_of_tendsto_sSup {E₁ E₂ : Type*}
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ} {xBest : E₂ → E₁} {y : ℕ → E₂} {v : ℝ}
    (hxBest : ∀ z ∈ Y, xBest z ∈ X ∧ IsMinOn (fun u ↦ J u z) X (xBest z))
    (hy_mem : ∀ k, y k ∈ Y)
    (hy_lim : Tendsto (fun k ↦ sInf ((fun x ↦ J x (y k)) '' X)) atTop (𝓝 v)) :
    Tendsto (fun k ↦ J (xBest (y k)) (y k)) atTop (𝓝 v) :=
  hy_lim.congr fun k ↦ by
    obtain ⟨hm, hmin⟩ := hxBest (y k) (hy_mem k)
    exact IsLeast.csInf_eq ⟨⟨xBest (y k), hm, rfl⟩, by rintro _ ⟨u, hu, rfl⟩; exact hmin hu⟩

section TopologicalLifting

variable {E₁ E₂ : Type*} [TopologicalSpace E₁] [T2Space E₁] [TopologicalSpace E₂] [T2Space E₂]

/-- **Accumulation-point saddle-point lifting.**
Every cluster point `(x*, y*)` of `fun k ↦ (xBest (y k), y k)` for an outer-envelope maximizing
sequence `y k ∈ Y` belongs to `X ×ˢ Y`, satisfies `x* = xBest y*`, is a saddle point of `J` on
`X ×ˢ Y`, and attains `J x* y* = J x̃ ỹ`. -/
theorem isSaddlePointOn_of_mapClusterPt_sInf
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ} {xBest : E₂ → E₁}
    {xTilde : E₁} {yTilde : E₂} {y : ℕ → E₂} {xStar : E₁} {yStar : E₂}
    (hY_comp : IsCompact Y)
    (hJ_cont : ContinuousOn (Function.uncurry J) (X ×ˢ Y))
    (hxBest : ∀ z ∈ Y, (xBest z ∈ X ∧ IsMinOn (fun u ↦ J u z) X (xBest z)) ∧
      ∀ u ∈ X, IsMinOn (fun w ↦ J w z) X u → u = xBest z)
    (hxBest_cont : ContinuousOn xBest Y)
    (hxTilde : xTilde ∈ X) (hyTilde : yTilde ∈ Y)
    (hsaddle : IsSaddlePointOn X Y J xTilde yTilde)
    (hy_mem : ∀ k, y k ∈ Y)
    (hy_lim : Tendsto (fun k ↦ sInf ((fun x ↦ J x (y k)) '' X)) atTop
      (𝓝 (sSup ((fun z ↦ sInf ((fun x ↦ J x z) '' X)) '' Y))))
    (hcl : MapClusterPt (xStar, yStar) atTop (fun k ↦ (xBest (y k), y k))) :
    xStar ∈ X ∧ yStar ∈ Y ∧ xStar = xBest yStar ∧
      IsSaddlePointOn X Y J xStar yStar ∧ J xStar yStar = J xTilde yTilde := by
  let F : E₂ → ℝ := fun z ↦ sInf ((fun x ↦ J x z) '' X)
  have hyStar_mem : yStar ∈ Y := hY_comp.isClosed.mem_of_mapClusterPt
    (by simpa [Function.comp_def] using hcl.continuousAt_comp continuous_snd.continuousAt)
    (Eventually.of_forall hy_mem)
  let 𝓖 : Filter ℕ := atTop ⊓ Filter.comap (fun k ↦ (xBest (y k), y k)) (𝓝 (xStar, yStar))
  have hG_ne : 𝓖.NeBot := neBot_inf_comap_of_mapClusterPt hcl
  have hpair_lim : Tendsto (fun k ↦ (xBest (y k), y k)) 𝓖 (𝓝 (xStar, yStar)) :=
    Filter.tendsto_comap.mono_left inf_le_right
  have hy_within : Tendsto y 𝓖 (𝓝[Y] yStar) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      y (continuous_snd.continuousAt.tendsto.comp hpair_lim) (Eventually.of_forall hy_mem)
  have hxStar_eq : xStar = xBest yStar := tendsto_nhds_unique
    (continuous_fst.continuousAt.tendsto.comp hpair_lim)
    ((hxBest_cont yStar hyStar_mem).tendsto.comp hy_within)
  have hxStar_mem : xStar ∈ X := hxStar_eq ▸ (hxBest yStar hyStar_mem).1.1
  have hF_eq : ∀ z ∈ Y, F z = J (xBest z) z := fun z hz ↦ by
    obtain ⟨⟨hm, hmin⟩, -⟩ := hxBest z hz
    exact IsLeast.csInf_eq ⟨⟨xBest z, hm, rfl⟩, by rintro _ ⟨u, hu, rfl⟩; exact hmin hu⟩
  have hF_cont : ContinuousOn F Y :=
    (hJ_cont.comp (hxBest_cont.prodMk continuousOn_id) fun z hz ↦
      ⟨(hxBest z hz).1.1, hz⟩).congr fun z hz ↦ hF_eq z hz
  have hFyStar_eq : F yStar = sSup (F '' Y) := tendsto_nhds_unique
    ((hF_cont yStar hyStar_mem).tendsto.comp hy_within) (hy_lim.mono_left inf_le_left)
  have hmax : IsMaxOn F Y yStar := fun z hz ↦ by
    rw [hFyStar_eq]
    exact le_csSup (hY_comp.image_of_continuousOn hF_cont).bddAbove ⟨z, hz, rfl⟩
  have hsad' : IsSaddlePointOn X Y J xStar yStar := hxStar_eq ▸
    (isSaddlePointOn_of_isMaxOn_sInf hyStar_mem hmax hxTilde hyTilde hsaddle
      (hxBest yStar hyStar_mem).1.1 (hxBest yStar hyStar_mem).1.2 (hxBest yStar hyStar_mem).2).1
  exact ⟨hxStar_mem, hyStar_mem, hxStar_eq, hsad',
    GameTheory.isSaddlePointOn_value_eq hxStar_mem hyStar_mem hxTilde hyTilde hsad' hsaddle⟩

/-- Existence of a saddle-point accumulation point under `isSaddlePointOn_of_mapClusterPt_sInf`. -/
theorem exists_mapClusterPt_isSaddlePointOn_of_tendsto_sSup
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ} {xBest : E₂ → E₁}
    {xTilde : E₁} {yTilde : E₂} {y : ℕ → E₂}
    (hY_comp : IsCompact Y)
    (hJ_cont : ContinuousOn (Function.uncurry J) (X ×ˢ Y))
    (hxBest : ∀ z ∈ Y, (xBest z ∈ X ∧ IsMinOn (fun u ↦ J u z) X (xBest z)) ∧
      ∀ u ∈ X, IsMinOn (fun w ↦ J w z) X u → u = xBest z)
    (hxBest_cont : ContinuousOn xBest Y)
    (hxTilde : xTilde ∈ X) (hyTilde : yTilde ∈ Y)
    (hsaddle : IsSaddlePointOn X Y J xTilde yTilde)
    (hy_mem : ∀ k, y k ∈ Y)
    (hy_lim : Tendsto (fun k ↦ sInf ((fun x ↦ J x (y k)) '' X)) atTop
      (𝓝 (sSup ((fun z ↦ sInf ((fun x ↦ J x z) '' X)) '' Y)))) :
    ∃ xStar ∈ X, ∃ yStar ∈ Y,
      MapClusterPt (xStar, yStar) atTop (fun k ↦ (xBest (y k), y k)) ∧
        IsSaddlePointOn X Y J xStar yStar ∧ J xStar yStar = J xTilde yTilde := by
  have hK_comp : IsCompact ((fun z ↦ (xBest z, z)) '' Y) :=
    hY_comp.image_of_continuousOn (hxBest_cont.prodMk continuousOn_id)
  obtain ⟨⟨xStar, yStar⟩, _, hcl⟩ := hK_comp.exists_mapClusterPt (f := atTop)
    (tendsto_principal.2 (Eventually.of_forall fun k ↦ ⟨y k, hy_mem k, rfl⟩))
  have hres := isSaddlePointOn_of_mapClusterPt_sInf hY_comp hJ_cont hxBest hxBest_cont
    hxTilde hyTilde hsaddle hy_mem hy_lim hcl
  exact ⟨xStar, hres.1, yStar, hres.2.1, hcl, hres.2.2.2.1, hres.2.2.2.2⟩

/-- `uniqueInnerMin` accumulation-point saddle-point lifting theorem. -/
theorem isSaddlePointOn_uniqueInnerMin_of_mapClusterPt
    {X : Set E₁} (hX : X.Nonempty) {Y : Set E₂} {J : E₁ → E₂ → ℝ}
    {xTilde : E₁} {yTilde : E₂} {y : ℕ → E₂} {xStar : E₁} {yStar : E₂}
    (hY_comp : IsCompact Y)
    (hJ_cont : ContinuousOn (Function.uncurry J) (X ×ˢ Y))
    (huniq : ∀ z ∈ Y, ∃! x, x ∈ X ∧ IsMinOn (fun u ↦ J u z) X x)
    (hxBest_cont : ContinuousOn (uniqueInnerMin X hX J) Y)
    (hxTilde : xTilde ∈ X) (hyTilde : yTilde ∈ Y)
    (hsaddle : IsSaddlePointOn X Y J xTilde yTilde)
    (hy_mem : ∀ k, y k ∈ Y)
    (hy_lim : Tendsto (fun k ↦ sInf ((fun x ↦ J x (y k)) '' X)) atTop
      (𝓝 (sSup ((fun z ↦ sInf ((fun x ↦ J x z) '' X)) '' Y))))
    (hcl : MapClusterPt (xStar, yStar) atTop (fun k ↦ (uniqueInnerMin X hX J (y k), y k))) :
    xStar ∈ X ∧ yStar ∈ Y ∧ xStar = uniqueInnerMin X hX J yStar ∧
      IsSaddlePointOn X Y J xStar yStar ∧ J xStar yStar = J xTilde yTilde :=
  isSaddlePointOn_of_mapClusterPt_sInf hY_comp hJ_cont
    (fun z hz ↦ ⟨⟨uniqueInnerMin_mem_of_exists hX (huniq z hz).exists,
      isMinOn_uniqueInnerMin_of_exists hX (huniq z hz).exists⟩,
      fun _ hu hmin ↦ eq_uniqueInnerMin_of_isMinOn hX (huniq z hz) hu hmin⟩)
    hxBest_cont hxTilde hyTilde hsaddle hy_mem hy_lim hcl

end TopologicalLifting

/-! ### Concavity, Sion minimax, strong convexity, and Danskin envelope bridges -/

section MinimaxBridges

/-- **Partial-minimization concavity (`sInf` form)** for concave-in-`y` kernels with inner
attainment. -/
theorem concaveOn_sInf_partialMin {E₁ E₂ : Type*} [AddCommMonoid E₂] [Module ℝ E₂]
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ}
    (hY_conv : Convex ℝ Y) (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (J x))
    (hmin : ∀ y ∈ Y, ∃ x ∈ X, IsMinOn (fun u ↦ J u y) X x) :
    ConcaveOn ℝ Y (fun y ↦ sInf ((fun x ↦ J x y) '' X)) := by
  refine ⟨hY_conv, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  obtain ⟨x, hx, hxmin⟩ := hmin (a • y₁ + b • y₂) (hY_conv hy₁ hy₂ ha hb hab)
  have hF_eq : sInf ((fun u ↦ J u (a • y₁ + b • y₂)) '' X) = J x (a • y₁ + b • y₂) :=
    IsLeast.csInf_eq
      ⟨⟨x, hx, rfl⟩, by rintro _ ⟨u, hu, rfl⟩; exact hxmin hu⟩
  obtain ⟨x₁, _, hx₁min⟩ := hmin y₁ hy₁
  obtain ⟨x₂, _, hx₂min⟩ := hmin y₂ hy₂
  have hbdd₁ : BddBelow ((fun u ↦ J u y₁) '' X) :=
    ⟨J x₁ y₁, by rintro _ ⟨u, hu, rfl⟩; exact hx₁min hu⟩
  have hbdd₂ : BddBelow ((fun u ↦ J u y₂) '' X) :=
    ⟨J x₂ y₂, by rintro _ ⟨u, hu, rfl⟩; exact hx₂min hu⟩
  have hle₁ : sInf ((fun u ↦ J u y₁) '' X) ≤ J x y₁ := csInf_le hbdd₁ ⟨x, hx, rfl⟩
  have hle₂ : sInf ((fun u ↦ J u y₂) '' X) ≤ J x y₂ := csInf_le hbdd₂ ⟨x, hx, rfl⟩
  have hc := (hconc x hx).2 hy₁ hy₂ ha hb hab
  simp only [smul_eq_mul] at hc ⊢
  rw [hF_eq]
  nlinarith

/-- **Sion minimax and saddle-value identity**: under noncompact-`X`, compact-`Y` convex–concave
hypotheses with inner attainment and a saddle point `(x̃, ỹ) ∈ X ×ˢ Y`, the outer envelope
supremum equals `GameTheory.maximinValue X Y J`, `GameTheory.minimaxValue X Y J`, and `J x̃ ỹ`. -/
theorem maximinValue_eq_minimaxValue_of_isMinOn_saddle
    {E₁ E₂ : Type*}
    [TopologicalSpace E₁] [AddCommGroup E₁] [Module ℝ E₁]
    [IsTopologicalAddGroup E₁] [ContinuousSMul ℝ E₁]
    [TopologicalSpace E₂] [AddCommGroup E₂] [Module ℝ E₂]
    [IsTopologicalAddGroup E₂] [ContinuousSMul ℝ E₂]
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ} {xTilde : E₁} {yTilde : E₂}
    (hX_ne : X.Nonempty) (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hcont_x : ∀ y ∈ Y, ContinuousOn (fun x ↦ J x y) X)
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ J x y))
    (hcont_y : ∀ x ∈ X, ContinuousOn (fun y ↦ J x y) Y)
    (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ J x y))
    (hmin : ∀ y ∈ Y, ∃ x ∈ X, IsMinOn (fun u ↦ J u y) X x)
    (hxTilde : xTilde ∈ X) (hyTilde : yTilde ∈ Y)
    (hsaddle : IsSaddlePointOn X Y J xTilde yTilde) :
    sSup ((fun y ↦ sInf ((fun x ↦ J x y) '' X)) '' Y) = J xTilde yTilde ∧
      GameTheory.maximinValue X Y J = J xTilde yTilde ∧
      GameTheory.minimaxValue X Y J = J xTilde yTilde := by
  have hbdd_below : ∀ y ∈ Y, BddBelow ((fun x ↦ J x y) '' X) := fun y hy ↦ by
    obtain ⟨x, _, hxmin⟩ := hmin y hy
    exact ⟨J x y, by rintro _ ⟨u, hu, rfl⟩; exact hxmin hu⟩
  have hmaximin := GameTheory.maximinValue_eq_of_isSaddlePointOn hxTilde hyTilde hsaddle hbdd_below
  have hsion := maximinValue_eq_minimaxValue_of_convexOn_concaveOn
    hX_ne hY_ne hY_comp hbdd_below hcont_x hconv hcont_y hconc
  rw [← GameTheory.maximinValue_def]
  exact ⟨hmaximin, hmaximin, hsion.symm.trans hmaximin⟩

/-- **Unique minimizer existence for continuous strongly convex functions** on nonempty closed
convex subsets of complete real normed spaces. -/
theorem existsUnique_isMinOn_of_strongConvexOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {X : Set E} {μ : ℝ} {f : E → ℝ}
    (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hcont : ContinuousOn f X)
    (hf : StrongConvexOn X μ f) (hμ : 0 < μ) :
    ∃! u, u ∈ X ∧ IsMinOn f X u := by
  obtain ⟨u, ⟨huX, humax⟩, huniq⟩ := existsUnique_isMaxOn_of_strongConcaveOn hX_ne hX_closed
    hcont.neg hf.neg hμ
  exact ⟨u, ⟨huX, fun z hz ↦ neg_le_neg_iff.1 (humax hz)⟩,
    fun v ⟨hvX, hvmin⟩ ↦ huniq v ⟨hvX, fun z hz ↦ neg_le_neg (hvmin hz)⟩⟩

/-- **Pairwise minimizer stability** for `μ`-strongly convex functions (`0 < μ`), mirrored from
`Optimization.norm_sub_le_of_isMaxOn_strongConcaveOn`. -/
theorem norm_sub_le_of_isMinOn_strongConvexOn_grad
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} {μ : ℝ} {f₁ f₂ : E → ℝ} {u₁ u₂ g₁u₁ g₁u₂ g₂u₂ : E}
    (hμ : 0 < μ) (hf₁ : StrongConvexOn X μ f₁)
    (hu₁ : u₁ ∈ X) (hu₂ : u₂ ∈ X)
    (hmin₁ : IsMinOn f₁ X u₁) (hmin₂ : IsMinOn f₂ X u₂)
    (hd₁ : HasFDerivAt f₁ (innerSL ℝ g₁u₁) u₁) (hd₂ : HasFDerivAt f₁ (innerSL ℝ g₁u₂) u₂)
    (hd₂' : HasFDerivAt f₂ (innerSL ℝ g₂u₂) u₂) :
    ‖u₁ - u₂‖ ≤ ‖g₁u₂ - g₂u₂‖ / μ := by
  have h1 := norm_sub_le_of_isMaxOn_strongConcaveOn hμ
    (f₁ := fun z ↦ -f₁ z) (f₂ := fun z ↦ -f₂ z)
    (g₁u₁ := -g₁u₁) (g₁u₂ := -g₁u₂) (g₂u₂ := -g₂u₂)
    hf₁.neg hu₁ hu₂
    (fun z hz ↦ neg_le_neg_iff.2 (hmin₁ hz)) (fun z hz ↦ neg_le_neg_iff.2 (hmin₂ hz))
    (hd₁.neg.congr_fderiv (map_neg (innerSL ℝ) g₁u₁).symm)
    (hd₂.neg.congr_fderiv (map_neg (innerSL ℝ) g₁u₂).symm)
    (hd₂'.neg.congr_fderiv (map_neg (innerSL ℝ) g₂u₂).symm)
  simpa only [neg_sub_neg, norm_sub_rev] using h1

/-- **Continuity on `Y` of the argmin selection** for a family of `μ`-strongly convex objectives
(`0 < μ`) on `X`. -/
theorem continuousOn_argmin_of_strongConvexOn
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [TopologicalSpace E₂]
    {X : Set E₁} {Y : Set E₂} {φ : E₂ → E₁ → ℝ} {gx : E₂ → E₁ → E₁} {u : E₂ → E₁} {μ : ℝ}
    (hμ : 0 < μ) (hu_min : ∀ y ∈ Y, u y ∈ X ∧ IsMinOn (φ y) X (u y))
    (hconv : ∀ y ∈ Y, StrongConvexOn X μ (φ y))
    (hdx : ∀ y ∈ Y, HasFDerivAt (φ y) (innerSL ℝ (gx y (u y))) (u y))
    (hdx_cross : ∀ y ∈ Y, ∀ y₀ ∈ Y, HasFDerivAt (φ y) (innerSL ℝ (gx y (u y₀))) (u y₀))
    (hgx_cont : ∀ y₀ ∈ Y, ContinuousWithinAt (fun y ↦ gx y (u y₀)) Y y₀) :
    ContinuousOn u Y := by
  intro y₀ hy₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ᶠ y in 𝓝[Y] y₀, ‖u y - u y₀‖ ≤ ‖gx y (u y₀) - gx y₀ (u y₀)‖ / μ := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact norm_sub_le_of_isMinOn_strongConvexOn_grad hμ (hconv y hy) (hu_min y hy).1
      (hu_min y₀ hy₀).1
      (hu_min y hy).2 (hu_min y₀ hy₀).2 (hdx y hy) (hdx_cross y hy y₀ hy₀) (hdx y₀ hy₀)
  have hrhs : Tendsto (fun y ↦ ‖gx y (u y₀) - gx y₀ (u y₀)‖ / μ) (𝓝[Y] y₀) (𝓝 0) := by
    have hsub : Tendsto (fun y ↦ gx y (u y₀) - gx y₀ (u y₀)) (𝓝[Y] y₀) (𝓝 0) := by
      simpa only [sub_self] using
        (hgx_cont y₀ hy₀).tendsto.sub (tendsto_const_nhds (x := gx y₀ (u y₀)))
    simpa only [norm_zero, zero_div] using hsub.norm.div_const μ
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hrhs

/-- **Local continuity (`ContinuousAt`) of the argmin selection** for `μ`-strongly convex
objectives (`0 < μ`). -/
theorem continuousAt_argmin_of_strongConvexOn
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [TopologicalSpace E₂]
    {X : Set E₁} {φ : E₂ → E₁ → ℝ} {gx : E₂ → E₁ → E₁} {u : E₂ → E₁} {y₀ : E₂} {μ : ℝ}
    (hμ : 0 < μ) (hu_min : ∀ᶠ y in 𝓝 y₀, u y ∈ X ∧ IsMinOn (φ y) X (u y))
    (hconv : ∀ᶠ y in 𝓝 y₀, StrongConvexOn X μ (φ y))
    (hdx : ∀ᶠ y in 𝓝 y₀,
      HasFDerivAt (φ y) (innerSL ℝ (gx y (u y))) (u y) ∧
      HasFDerivAt (φ y) (innerSL ℝ (gx y (u y₀))) (u y₀))
    (hgx_cont : ContinuousAt (fun y ↦ gx y (u y₀)) y₀) :
    ContinuousAt u y₀ := by
  refine continuousAt_argmax_of_strongConcaveOn (φ := fun y x ↦ -φ y x) (gy := fun y x ↦ -gx y x)
    hμ (hu_min.mono fun _ hy ↦ ⟨hy.1, fun _ hz ↦ neg_le_neg_iff.2 (hy.2 hz)⟩)
    (hconv.mono fun _ hy ↦ hy.neg) ?_ hgx_cont.neg
  refine hdx.mono fun y hy ↦ ⟨?_, ?_⟩
  · exact hy.1.neg.congr_fderiv (map_neg (innerSL ℝ) (gx y (u y))).symm
  · exact hy.2.neg.congr_fderiv (map_neg (innerSL ℝ) (gx y (u y₀))).symm

/-- **Danskin envelope differentiability for parametric inner minimization (`sInf` form)**,
reusing `Optimization.hasFDerivAt_sSup_of_isMaxOn`. -/
theorem hasFDerivAt_sInf_of_isMinOn
    {E₁ E₂ : Type*} [TopologicalSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {X : Set E₁} {J : E₁ → E₂ → ℝ} {dy : E₂ → E₁ → (E₂ →L[ℝ] ℝ)}
    {xBest : E₂ → E₁} {y₀ : E₂}
    (hxBest_min : ∀ᶠ y in 𝓝 y₀, xBest y ∈ X ∧ IsMinOn (fun u ↦ J u y) X (xBest y))
    (hxBest_cont : ContinuousAt xBest y₀)
    (hJ : ∀ᶠ p in 𝓝 (y₀, xBest y₀), HasFDerivAt (fun y ↦ J p.2 y) (dy p.1 p.2) p.1)
    (hdy_cont : ContinuousAt (fun p : E₂ × E₁ ↦ dy p.1 p.2) (y₀, xBest y₀)) :
    HasFDerivAt (fun y ↦ sInf ((fun x ↦ J x y) '' X)) (dy y₀ (xBest y₀)) y₀ := by
  have hsup := hasFDerivAt_sSup_of_isMaxOn (C := X) (φ := fun y x ↦ -J x y)
    (dx := fun y x ↦ -dy y x) (u := xBest) (x₀ := y₀)
    (hxBest_min.mono fun _ hy ↦ ⟨hy.1, fun _ hz ↦ neg_le_neg_iff.2 (hy.2 hz)⟩)
    hxBest_cont (hJ.mono fun _ hp ↦ hp.neg) hdy_cont.neg
  have hfun : ∀ y : E₂, -sSup ((fun x ↦ -J x y) '' X) = sInf ((fun x ↦ J x y) '' X) := fun y ↦ by
    have himg : (fun x ↦ -J x y) '' X = -((fun x ↦ J x y) '' X) := image_neg_eq X (fun x ↦ J x y)
    rw [himg, Real.sSup_neg, neg_neg]
  simpa only [neg_neg] using hsup.neg.congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ (hfun y).symm)

/-- **End-to-end minimax vanishing-stepsize Frank–Wolfe saddle-point lifting.** -/
theorem minimax_frankWolfe_vanishing_lifting
    {E₁ E₂ : Type*} [TopologicalSpace E₁] [T2Space E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ} {xBest : E₂ → E₁}
    {dF : E₂ → E₂ →L[ℝ] ℝ} {L : ℝ≥0} {y s : ℕ → E₂} {β : ℕ → ℝ}
    {xTilde : E₁} {yTilde : E₂}
    (hY_conv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (hJ_cont : ContinuousOn (Function.uncurry J) (X ×ˢ Y))
    (hJ_conc : ∀ x ∈ X, ConcaveOn ℝ Y (fun z ↦ J x z))
    (hxBest : ∀ z ∈ Y, (xBest z ∈ X ∧ IsMinOn (fun u ↦ J u z) X (xBest z)) ∧
      ∀ u ∈ X, IsMinOn (fun w ↦ J w z) X u → u = xBest z)
    (hxBest_cont : ContinuousOn xBest Y)
    (hdF : ∀ z ∈ Y, HasFDerivWithinAt (fun w ↦ sInf ((fun x ↦ J x w) '' X)) (dF z) Y z)
    (hlip : LipschitzOnWith L dF Y)
    (hxTilde : xTilde ∈ X) (hyTilde : yTilde ∈ Y)
    (hsaddle : IsSaddlePointOn X Y J xTilde yTilde)
    (hy₀ : y 0 ∈ Y) (hs : ∀ k, s k ∈ Y)
    (hstep : ∀ k, y (k + 1) = (1 - β k) • y k + β k • s k)
    (hmax : ∀ k, IsMaxOn (fun z ↦ dF (y k) (z - y k)) Y (s k))
    (hβ_nn : ∀ k, 0 ≤ β k) (hβ_le : ∀ k, β k ≤ 1)
    (hβ_tend : Tendsto β atTop (𝓝 0)) (hβ_nsum : ¬ Summable β) :
    Tendsto (fun k ↦ J (xBest (y k)) (y k)) atTop
        (𝓝 (sSup ((fun z ↦ sInf ((fun x ↦ J x z) '' X)) '' Y))) ∧
      (∃ xStar ∈ X, ∃ yStar ∈ Y,
        MapClusterPt (xStar, yStar) atTop (fun k ↦ (xBest (y k), y k)) ∧
          IsSaddlePointOn X Y J xStar yStar ∧ J xStar yStar = J xTilde yTilde) ∧
      (∀ xStar yStar, MapClusterPt (xStar, yStar) atTop (fun k ↦ (xBest (y k), y k)) →
        xStar ∈ X ∧ yStar ∈ Y ∧ xStar = xBest yStar ∧
          IsSaddlePointOn X Y J xStar yStar ∧ J xStar yStar = J xTilde yTilde) := by
  have hy_mem := frankWolfe_mem_of_convex hY_conv hy₀ hs hstep hβ_nn hβ_le
  have hF_conc := concaveOn_sInf_partialMin hY_conv hJ_conc fun z hz ↦ ⟨xBest z, (hxBest z hz).1⟩
  have hfw := (tendsto_and_isMaxOn_of_smooth_concave_frankWolfe_vanishing hY_comp hF_conc hdF hlip
    hy₀ hs hstep hmax hβ_nn hβ_le hβ_tend hβ_nsum).1
  refine ⟨tendsto_apply_sInf_of_tendsto_sSup (fun z hz ↦ (hxBest z hz).1) hy_mem hfw,
    exists_mapClusterPt_isSaddlePointOn_of_tendsto_sSup hY_comp hJ_cont hxBest hxBest_cont
      hxTilde hyTilde hsaddle hy_mem hfw,
    fun xStar yStar hcl ↦ isSaddlePointOn_of_mapClusterPt_sInf hY_comp hJ_cont hxBest hxBest_cont
      hxTilde hyTilde hsaddle hy_mem hfw hcl⟩

/-- **`O(1 / k)` rate specialization of minimax Frank–Wolfe lifting.** -/
theorem minimax_frankWolfe_rate_lifting
    {E₁ E₂ : Type*} [TopologicalSpace E₁] [T2Space E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ} {xBest : E₂ → E₁}
    {dF : E₂ → E₂ →L[ℝ] ℝ} {L : ℝ≥0} {y s : ℕ → E₂}
    {xTilde : E₁} {yTilde : E₂}
    (hY_conv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (hJ_cont : ContinuousOn (Function.uncurry J) (X ×ˢ Y))
    (hJ_conc : ∀ x ∈ X, ConcaveOn ℝ Y (fun z ↦ J x z))
    (hxBest : ∀ z ∈ Y, (xBest z ∈ X ∧ IsMinOn (fun u ↦ J u z) X (xBest z)) ∧
      ∀ u ∈ X, IsMinOn (fun w ↦ J w z) X u → u = xBest z)
    (hxBest_cont : ContinuousOn xBest Y)
    (hdF : ∀ z ∈ Y, HasFDerivWithinAt (fun w ↦ sInf ((fun x ↦ J x w) '' X)) (dF z) Y z)
    (hlip : LipschitzOnWith L dF Y)
    (hxTilde : xTilde ∈ X) (hyTilde : yTilde ∈ Y)
    (hsaddle : IsSaddlePointOn X Y J xTilde yTilde)
    (hy₀ : y 0 ∈ Y) (hs : ∀ k, s k ∈ Y)
    (hstep : ∀ k, y (k + 1) = (1 - TauCeti.frankWolfeStepSize k) • y k +
      TauCeti.frankWolfeStepSize k • s k)
    (hmax : ∀ k, IsMaxOn (fun z ↦ dF (y k) (z - y k)) Y (s k)) :
    (∀ k : ℕ, 1 ≤ k →
      sSup ((fun z ↦ sInf ((fun x ↦ J x z) '' X)) '' Y) - J (xBest (y k)) (y k) ≤
        2 * ((L : ℝ) * Metric.diam Y ^ 2) / ((k : ℝ) + 2)) ∧
      Tendsto (fun k ↦ J (xBest (y k)) (y k)) atTop
        (𝓝 (sSup ((fun z ↦ sInf ((fun x ↦ J x z) '' X)) '' Y))) ∧
      (∀ xStar yStar, MapClusterPt (xStar, yStar) atTop (fun k ↦ (xBest (y k), y k)) →
        xStar ∈ X ∧ yStar ∈ Y ∧ xStar = xBest yStar ∧
          IsSaddlePointOn X Y J xStar yStar ∧ J xStar yStar = J xTilde yTilde) := by
  have hy_mem := frankWolfe_mem_of_convex hY_conv hy₀ hs hstep
    TauCeti.frankWolfeStepSize_nonneg TauCeti.frankWolfeStepSize_le_one
  have hF_conc := concaveOn_sInf_partialMin hY_conv hJ_conc fun z hz ↦ ⟨xBest z, (hxBest z hz).1⟩
  obtain ⟨hrate, hfw, -⟩ :=
    sSup_sub_le_of_smooth_concave_frankWolfeStepSize hY_comp hF_conc hdF hlip hy₀ hs hstep hmax
  refine ⟨fun k hk ↦ ?_,
    tendsto_apply_sInf_of_tendsto_sSup (fun z hz ↦ (hxBest z hz).1) hy_mem hfw,
    fun xStar yStar hcl ↦ isSaddlePointOn_of_mapClusterPt_sInf hY_comp hJ_cont hxBest hxBest_cont
      hxTilde hyTilde hsaddle hy_mem hfw hcl⟩
  obtain ⟨hm, hmin⟩ := (hxBest (y k) (hy_mem k)).1
  have hleast : IsLeast ((fun x ↦ J x (y k)) '' X) (J (xBest (y k)) (y k)) :=
    ⟨⟨xBest (y k), hm, rfl⟩, by rintro _ ⟨u, hu, rfl⟩; exact hmin hu⟩
  rw [← hleast.csInf_eq]; exact hrate k hk

end MinimaxBridges

end MinimaxLifting

/-! ### 5. Non-vacuity and sharpness witnesses (`ℝ`) -/

section Witnesses

private lemma hasFDerivWithinAt_sq_sub (c x : ℝ) (C : Set ℝ) :
    HasFDerivWithinAt (fun u : ℝ ↦ (u - c) ^ 2)
      ((2 * (x - c)) • ContinuousLinearMap.id ℝ ℝ) C x := by
  have hd : HasDerivAt (fun u : ℝ ↦ (u - c) ^ 2) (2 * (x - c)) x := by
    convert ((hasDerivAt_id' x).sub_const c).fun_pow 2 using 1
    ring
  exact (hd.hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul, mul_comm])).hasFDerivWithinAt

private lemma convexOn_Icc_sq_sub (c : ℝ) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ (x - c) ^ 2) := by
  refine ⟨convex_Icc 0 1, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hid : a * u + b * v - c = a * (u - c) + b * (v - c) := by
    calc a * u + b * v - c = a * u + b * v - (a + b) * c := by rw [hab, one_mul]
      _ = a * (u - c) + b * (v - c) := by ring
  rw [hid]
  nlinarith [sq_nonneg ((u - c) - (v - c)), mul_nonneg ha hb]

private lemma lipschitzOnWith_two_smul_sub (c : ℝ) (C : Set ℝ) :
    LipschitzOnWith 2 (fun x : ℝ ↦ (2 * (x - c)) • ContinuousLinearMap.id ℝ ℝ) C := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro u _ v _
  have hsub : (2 * (u - c)) • ContinuousLinearMap.id ℝ ℝ -
      (2 * (v - c)) • ContinuousLinearMap.id ℝ ℝ =
      (2 * (u - v)) • ContinuousLinearMap.id ℝ ℝ :=
    ContinuousLinearMap.ext fun w ↦ by simp [smul_eq_mul]; ring
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
  calc
    2 * |u - v| * ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ 2 * |u - v| * 1 :=
      mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by positivity)
    _ = ((2 : ℝ≥0) : ℝ) * ‖u - v‖ := by simp [Real.norm_eq_abs]

private lemma not_summable_reciprocal_succ :
    ¬ Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) := by
  intro hsum
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1
    (hsum.congr fun k ↦ by simp [one_div]))

/-- **Positive non-vacuity witness (`ℝ`).**
Minimizing `(x - 1 / 2) ^ 2` on `[0, 1]` from `y 0 = 0` with `β k = 1 / (k + 1)` converges to `0`
and `y k → 1 / 2`. -/
theorem frankWolfe_vanishing_positive_witness :
    let C : Set ℝ := Set.Icc 0 1
    let f : ℝ → ℝ := fun x ↦ (x - 1 / 2) ^ 2
    let df : ℝ → ℝ →L[ℝ] ℝ := fun x ↦ (2 * (x - 1 / 2)) • ContinuousLinearMap.id ℝ ℝ
    let β : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let sFun : ℝ → ℝ := fun u ↦ if 1 / 2 ≤ u then 0 else 1
    let y : ℕ → ℝ := Nat.rec 0 fun k yk ↦ (1 - β k) * yk + β k * sFun yk
    let s : ℕ → ℝ := fun k ↦ sFun (y k)
    ConvexOn ℝ C f ∧ (∀ x ∈ C, HasFDerivWithinAt f (df x) C x) ∧
      LipschitzOnWith 2 df C ∧ (∀ k, 0 ≤ β k ∧ β k ≤ 1) ∧
      Tendsto β atTop (𝓝 0) ∧ ¬ Summable β ∧
      (∀ k, y k ∈ C) ∧ (∀ k, s k ∈ C) ∧
      (∀ k, IsMinOn (fun z ↦ df (y k) (z - y k)) C (s k)) ∧
      sInf (f '' C) = 0 ∧
      Tendsto (fun k ↦ f (y k)) atTop (𝓝 0) ∧
      Tendsto y atTop (𝓝 (1 / 2)) := by
  intro C f df β sFun y s
  have hf_conv : ConvexOn ℝ C f := convexOn_Icc_sq_sub (1 / 2)
  have hderiv : ∀ x ∈ C, HasFDerivWithinAt f (df x) C x :=
    fun x _ ↦ hasFDerivWithinAt_sq_sub (1 / 2) x C
  have hlip : LipschitzOnWith 2 df C := lipschitzOnWith_two_smul_sub (1 / 2) C
  have hβ_bounds : ∀ k, 0 ≤ β k ∧ β k ≤ 1 := fun k ↦
    ⟨by positivity,
      (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])⟩
  have hβ_tend : Tendsto β atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hβ_nsum : ¬ Summable β := not_summable_reciprocal_succ
  have hy₀ : y 0 ∈ C := ⟨le_rfl, zero_le_one⟩
  have hs_mem : ∀ k, s k ∈ C := fun k ↦ by
    dsimp only [s, sFun]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  have hy_mem := frankWolfe_mem_of_convex (convex_Icc 0 1) hy₀ hs_mem (fun _ ↦ rfl)
    (fun k ↦ (hβ_bounds k).1) (fun k ↦ (hβ_bounds k).2)
  have hmin : ∀ k, IsMinOn (fun z ↦ df (y k) (z - y k)) C (s k) := fun k z hz ↦ by
    change df (y k) (s k - y k) ≤ df (y k) (z - y k)
    dsimp only [s, sFun, df]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    split_ifs with hge
    · nlinarith [hz.1]
    · have hlt := not_le.1 hge; nlinarith [hz.2]
  have hsInf_eq : sInf (f '' C) = 0 := IsLeast.csInf_eq
    ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num [f]⟩,
      by rintro _ ⟨x, _, rfl⟩; exact sq_nonneg _⟩
  obtain ⟨hf_tend, hclus⟩ := tendsto_and_isMinOn_of_smooth_convex_frankWolfe_vanishing
    isCompact_Icc hf_conv hderiv hlip hy₀ hs_mem (fun _ ↦ rfl) hmin
    (fun k ↦ (hβ_bounds k).1) (fun k ↦ (hβ_bounds k).2) hβ_tend hβ_nsum
  rw [hsInf_eq] at hf_tend
  have hy_tend : Tendsto y atTop (𝓝 (1 / 2)) := by
    refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hy_mem) ?_
    intro z _ hclz
    have hz_min : IsMinOn f C z := (hclus z hclz).2
    have h12 : (1 / 2 : ℝ) ∈ C := ⟨by norm_num, by norm_num⟩
    have hle := hz_min h12
    change (z - 1 / 2) ^ 2 ≤ (1 / 2 - 1 / 2) ^ 2 at hle
    have hsq : (z - 1 / 2) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    linarith [sq_eq_zero_iff.1 hsq]
  exact ⟨hf_conv, hderiv, hlip, hβ_bounds, hβ_tend, hβ_nsum, hy_mem, hs_mem, hmin,
    hsInf_eq, hf_tend, hy_tend⟩

/-- **Negative sharpness witness (`ℝ`) showing `¬ Summable β` is essential.**
With `β k = 1 / 4 ^ (k + 1)` (`Summable β`) on `f x = x ^ 2` over `[0, 1]` from `x 0 = 1`,
iterates stay `≥ 2 / 3` (`f (x k) ≥ 4 / 9 > 0`). -/
theorem frankWolfe_summable_sharpness_witness :
    let C : Set ℝ := Set.Icc 0 1
    let f : ℝ → ℝ := fun x ↦ x ^ 2
    let df : ℝ → ℝ →L[ℝ] ℝ := fun x ↦ (2 * x) • ContinuousLinearMap.id ℝ ℝ
    let β : ℕ → ℝ := fun k ↦ 1 / (4 : ℝ) ^ (k + 1)
    let x : ℕ → ℝ := Nat.rec 1 fun k xk ↦ (1 - β k) * xk + β k * 0
    ConvexOn ℝ C f ∧ (∀ z ∈ C, HasFDerivWithinAt f (df z) C z) ∧
      LipschitzOnWith 2 df C ∧ (∀ k, 0 ≤ β k ∧ β k ≤ 1) ∧
      Tendsto β atTop (𝓝 0) ∧ Summable β ∧
      (∀ k, x k ∈ C) ∧ (∀ _ : ℕ, (0 : ℝ) ∈ C) ∧
      (∀ k, IsMinOn (fun z ↦ df (x k) (z - x k)) C 0) ∧
      (∀ k, 2 / 3 ≤ x k) ∧ (∀ k, 4 / 9 ≤ f (x k)) ∧
      sInf (f '' C) = 0 ∧ ¬ Tendsto (fun k ↦ f (x k)) atTop (𝓝 (sInf (f '' C))) := by
  intro C f df β x
  have hf_conv : ConvexOn ℝ C f := by
    simpa only [f, sub_zero] using convexOn_Icc_sq_sub 0
  have hderiv : ∀ z ∈ C, HasFDerivWithinAt f (df z) C z := fun z _ ↦ by
    simpa only [f, df, sub_zero] using hasFDerivWithinAt_sq_sub 0 z C
  have hlip : LipschitzOnWith 2 df C := by
    simpa only [df, sub_zero] using lipschitzOnWith_two_smul_sub 0 C
  have hβ_bounds : ∀ k, 0 ≤ β k ∧ β k ≤ 1 := fun k ↦
    ⟨by positivity, (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))⟩
  have hβ_eq : β = fun k ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := funext fun k ↦ by
    simp [β, pow_succ', one_div, mul_comm]
  have hβ_tend : Tendsto β atTop (𝓝 0) := by
    rw [hβ_eq]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ))
      (by norm_num) (by norm_num)).const_mul (1 / 4 : ℝ)
  have hβ_sum : Summable β := by
    rw [hβ_eq]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have h0_mem : ∀ _ : ℕ, (0 : ℝ) ∈ C := fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hx_mem := frankWolfe_mem_of_convex (y := x) (convex_Icc 0 1) ⟨zero_le_one, le_rfl⟩ h0_mem
    (fun _ ↦ rfl) (fun k ↦ (hβ_bounds k).1) (fun k ↦ (hβ_bounds k).2)
  have hsum_bound : ∀ k : ℕ, ∑ j ∈ Finset.range k, β j ≤ 1 / 3 := fun k ↦ by
    have heq : ∑ j ∈ Finset.range k, β j = (1 / 4 : ℝ) * ∑ j ∈ Finset.range k, (1 / 4 : ℝ) ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hβ_eq]
    rw [heq, geom_sum_eq (by norm_num)]
    have hsimp : (1 / 4 : ℝ) * (((1 / 4 : ℝ) ^ k - 1) / (1 / 4 - 1)) =
        (1 - (1 / 4 : ℝ) ^ k) / 3 := by ring
    rw [hsimp]
    linarith [(by positivity : 0 ≤ (1 / 4 : ℝ) ^ k)]
  have hx_prod : ∀ k : ℕ, 1 - ∑ j ∈ Finset.range k, β j ≤ x k := fun k ↦ by
    induction k with
    | zero => simp [x]
    | succ m ihm =>
      have hx_next : x (m + 1) = (1 - β m) * x m := by simp [x]
      have hS_nn : 0 ≤ ∑ j ∈ Finset.range m, β j :=
        Finset.sum_nonneg fun j _ ↦ (hβ_bounds j).1
      rw [hx_next, Finset.sum_range_succ]
      calc
        1 - (∑ j ∈ Finset.range m, β j + β m)
            ≤ 1 - (∑ j ∈ Finset.range m, β j + β m) + β m * ∑ j ∈ Finset.range m, β j := by
          linarith [mul_nonneg (hβ_bounds m).1 hS_nn]
        _ = (1 - β m) * (1 - ∑ j ∈ Finset.range m, β j) := by ring
        _ ≤ (1 - β m) * x m := mul_le_mul_of_nonneg_left ihm (sub_nonneg.2 (hβ_bounds m).2)
  have hx_ge : ∀ k, 2 / 3 ≤ x k := fun k ↦ by linarith [hx_prod k, hsum_bound k]
  have hf_ge : ∀ k, 4 / 9 ≤ f (x k) := fun k ↦ by dsimp only [f]; nlinarith [hx_ge k]
  have hmin : ∀ k, IsMinOn (fun z ↦ df (x k) (z - x k)) C 0 := fun k z hz ↦ by
    change df (x k) (0 - x k) ≤ df (x k) (z - x k)
    dsimp only [df]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    nlinarith [hx_ge k, hz.1]
  have hsInf_eq : sInf (f '' C) = 0 := IsLeast.csInf_eq
    ⟨⟨0, ⟨le_rfl, zero_le_one⟩, by norm_num [f]⟩,
      by rintro _ ⟨u, _, rfl⟩; exact sq_nonneg u⟩
  have hnot_tend : ¬ Tendsto (fun k ↦ f (x k)) atTop (𝓝 (sInf (f '' C))) := fun ht ↦ by
    rw [hsInf_eq] at ht
    have hle : (4 / 9 : ℝ) ≤ 0 := ge_of_tendsto ht (Eventually.of_forall hf_ge)
    norm_num at hle
  exact ⟨hf_conv, hderiv, hlip, hβ_bounds, hβ_tend, hβ_sum, hx_mem, h0_mem, hmin,
    hx_ge, hf_ge, hsInf_eq, hnot_tend⟩

/-- **Minimax saddle-point lifting non-vacuity witness.**
On `X = Set.univ : Set ℝ`, `Y = [-1, 1]`, `J x y = x ^ 2 / 2 - x * y`, `xBest y = y`, saddle
point `(0, 0)`, vanishing-stepsize Frank–Wolfe on `Y` lifts to `J (xBest (y k)) (y k) → 0` and
`(xBest (y k), y k) → (0, 0)`. -/
theorem minimax_lifting_quadratic_witness :
    let X : Set ℝ := Set.univ
    let Y : Set ℝ := Set.Icc (-1) 1
    let J : ℝ → ℝ → ℝ := fun x y ↦ x ^ 2 / 2 - x * y
    let xBest : ℝ → ℝ := id
    let β : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let sFun : ℝ → ℝ := fun y ↦ if y ≤ 0 then 1 else -1
    let y : ℕ → ℝ := Nat.rec 1 fun k yk ↦ (1 - β k) * yk + β k * sFun yk
    (∀ z ∈ Y, xBest z ∈ X ∧ IsMinOn (fun u ↦ J u z) X (xBest z)) ∧
      (∀ z ∈ Y, ∀ u ∈ X, IsMinOn (fun w ↦ J w z) X u → u = xBest z) ∧
      IsSaddlePointOn X Y J 0 0 ∧
      Tendsto (fun k ↦ J (xBest (y k)) (y k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (xBest (y k), y k)) atTop (𝓝 ((0 : ℝ), (0 : ℝ))) := by
  intro X Y J xBest β sFun y
  let dF : ℝ → ℝ →L[ℝ] ℝ := fun y ↦ (-y) • ContinuousLinearMap.id ℝ ℝ
  have hY_conv : Convex ℝ Y := convex_Icc (-1) 1
  have hJ_cont : ContinuousOn (Function.uncurry J) (X ×ˢ Y) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.1 ^ 2 / 2 - p.1 * p.2).continuousOn
  have hJ_conc : ∀ x ∈ X, ConcaveOn ℝ Y (fun z ↦ J x z) := fun x _ ↦
    ⟨hY_conv, fun u _ v _ a b _ _ hab ↦ by
      simp only [J, smul_eq_mul]
      linarith [show a * (x ^ 2 / 2) + b * (x ^ 2 / 2) = x ^ 2 / 2 by rw [← add_mul, hab, one_mul]]⟩
  have hxBest : ∀ z ∈ Y, (xBest z ∈ X ∧ IsMinOn (fun u ↦ J u z) X (xBest z)) ∧
      ∀ u ∈ X, IsMinOn (fun w ↦ J w z) X u → u = xBest z := fun z _ ↦ by
    refine ⟨⟨Set.mem_univ _, fun u _ ↦ ?_⟩, fun u _ hu ↦ ?_⟩
    · change J (xBest z) z ≤ J u z
      simp only [J, xBest, id_eq]
      linarith [sq_nonneg (u - z),
        show (u - z) ^ 2 / 2 = (u ^ 2 / 2 - u * z) - (z ^ 2 / 2 - z * z) by ring]
    · have hle : J u z ≤ J z z := hu (Set.mem_univ z)
      simp only [J, xBest, id_eq] at hle ⊢
      have hsq : (u - z) ^ 2 ≤ 0 := by
        linarith [show (u - z) ^ 2 / 2 = (u ^ 2 / 2 - u * z) - (z ^ 2 / 2 - z * z) by ring]
      exact sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _)))
  have hF_eq : ∀ z : ℝ, sInf ((fun x ↦ J x z) '' X) = -z ^ 2 / 2 := fun z ↦ IsLeast.csInf_eq
    ⟨⟨z, Set.mem_univ _, by simp [J]; ring⟩, by
      rintro _ ⟨u, _, rfl⟩
      simp only [J]
      linarith [sq_nonneg (u - z),
        show (u - z) ^ 2 / 2 = (u ^ 2 / 2 - u * z) - (-z ^ 2 / 2) by ring]⟩
  have hdF : ∀ z ∈ Y, HasFDerivWithinAt (fun w ↦ sInf ((fun x ↦ J x w) '' X)) (dF z) Y z := by
    intro z _
    rw [show (fun w ↦ sInf ((fun x ↦ J x w) '' X)) = fun w : ℝ ↦ -w ^ 2 / 2 from funext hF_eq]
    have hd : HasDerivAt (fun w : ℝ ↦ -w ^ 2 / 2) (-z) z := by
      have hp : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * z) z := by
        convert (hasDerivAt_id' z).fun_pow 2 using 1; ring
      convert (hp.neg).div_const 2 using 1
      ring
    exact (hd.hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by simp [dF, smul_eq_mul, mul_comm])).hasFDerivWithinAt
  have hlip : LipschitzOnWith 1 dF Y := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro u _ v _
    have hsub : dF u - dF v = (v - u) • ContinuousLinearMap.id ℝ ℝ :=
      ContinuousLinearMap.ext fun w ↦ by simp [dF, smul_eq_mul]; ring
    rw [hsub, norm_smul, Real.norm_eq_abs]
    calc
      |v - u| * ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ |v - u| * 1 :=
        mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)
      _ = ((1 : ℝ≥0) : ℝ) * ‖u - v‖ := by simp [Real.norm_eq_abs, abs_sub_comm]
  have hsaddle : IsSaddlePointOn X Y J 0 0 := fun u _ v _ ↦ by
    simp only [J, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul,
      mul_zero, sub_self, sub_zero]
    exact div_nonneg (sq_nonneg u) zero_le_two
  have hβ_bounds : ∀ k, 0 ≤ β k ∧ β k ≤ 1 := fun k ↦
    ⟨by positivity,
      (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])⟩
  have hy₀ : y 0 ∈ Y := by simp only [y, Y, mem_Icc]; norm_num
  have hs_mem : ∀ k, sFun (y k) ∈ Y := fun k ↦ by
    dsimp only [sFun]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  have hmax : ∀ k, IsMaxOn (fun z ↦ dF (y k) (z - y k)) Y (sFun (y k)) := fun k z hz ↦ by
    change dF (y k) (z - y k) ≤ dF (y k) (sFun (y k) - y k)
    dsimp only [sFun, dF]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    split_ifs with hle
    · nlinarith [hz.2]
    · have hgt := not_le.1 hle; nlinarith [hz.1]
  have hlift := minimax_frankWolfe_vanishing_lifting hY_conv isCompact_Icc hJ_cont hJ_conc hxBest
    continuous_id.continuousOn hdF hlip (Set.mem_univ 0) ⟨by norm_num, by norm_num⟩ hsaddle
    hy₀ hs_mem (fun _ ↦ rfl) hmax (fun k ↦ (hβ_bounds k).1) (fun k ↦ (hβ_bounds k).2)
    tendsto_one_div_add_atTop_nhds_zero_nat not_summable_reciprocal_succ
  have hsSup_eq : sSup ((fun z ↦ sInf ((fun x ↦ J x z) '' X)) '' Y) = 0 := IsGreatest.csSup_eq
    ⟨⟨0, ⟨by norm_num, by norm_num⟩, by dsimp only; rw [hF_eq]; norm_num⟩,
      by rintro _ ⟨z, _, rfl⟩; dsimp only; rw [hF_eq]; nlinarith [sq_nonneg z]⟩
  have hy_mem := frankWolfe_mem_of_convex hY_conv hy₀ hs_mem (fun _ ↦ rfl)
    (fun k ↦ (hβ_bounds k).1) (fun k ↦ (hβ_bounds k).2)
  have htend_pair : Tendsto (fun k ↦ (xBest (y k), y k)) atTop (𝓝 ((0 : ℝ), (0 : ℝ))) := by
    refine (isCompact_Icc.prod isCompact_Icc).tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun k ↦ ⟨hy_mem k, hy_mem k⟩) ?_
    rintro ⟨xStar, yStar⟩ _ hcl
    obtain ⟨_, _, hx_eq, _, hval⟩ := hlift.2.2 xStar yStar hcl
    have h0 : xStar ^ 2 / 2 - xStar * yStar = 0 := by
      dsimp only [J] at hval; linarith
    have hx0 : xStar = yStar := hx_eq
    have hy0 : yStar = 0 := sq_eq_zero_iff.1 (by rw [hx0] at h0; linarith)
    rw [Prod.mk_inj]; exact ⟨hx0.trans hy0, hy0⟩
  exact ⟨fun z hz ↦ (hxBest z hz).1, fun z hz ↦ (hxBest z hz).2, hsaddle,
    by simpa only [hsSup_eq] using hlift.1, htend_pair⟩

end Witnesses

end Optimization

end
