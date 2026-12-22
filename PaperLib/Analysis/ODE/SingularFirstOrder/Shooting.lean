/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.SingularFirstOrder.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Backward Shooting for Singular First-Order ODEs

Existence and uniqueness of backward-continued negative solutions for the singular first-order ODE
$$z'(\varphi) = h(\varphi) - c - \frac{q(\varphi)}{z(\varphi)}, \qquad z(\varphi) < 0, \qquad
  \varphi \in (\sigma_1, \sigma_2),$$
starting from `z σ₂ = -ε < 0` and passing to the limit `ε ↓ 0` to obtain the canonical
right-zero solution `ζ_c` satisfying `ζ_c σ₂ = 0`:

1. **Backward continuation from `z σ₂ = -ε < 0`**:
   `ODE.exists_negSol_right_neg` and `ODE.existsUnique_negSol_right_neg` construct the unique
   negative solution on `[σ₁, σ₂]` via clamped Picard–Lindelöf continuation on interior intervals
   `[a, σ₂] ⊂ (σ₁, σ₂]`, a priori barrier confinement in `[-M, -δ]`, gluing along `a_n ↓ σ₁`, and
   uniform Lipschitz extension of `z²` to `σ₁`.
2. **Right-zero shooting solution `ζ_c`**:
   `ODE.exists_isSingularFirstOrderNegSol_right_zero` and
   `ODE.existsUnique_isSingularFirstOrderNegSol_right_zero` pass to the monotone increasing limit
   `ε_n = 1 / (n + 1) ↓ 0` using `ODE.continuousOn_and_sq_integral_of_monotone_negSol`,
   `ODE.neg_on_Ioo_of_sq_div_two_integral_eq`, and `ODE.tendstoUniformlyOn_Icc_of_monotone_negSol`.
3. **Concrete shooting benchmarks and sharpness counterexamples**:
   explicit `-1` right-negative solution witness (`ODE.isSingularFirstOrderNegSol_const_neg_one`),
   right-zero identification (`ODE.eqOn_poly_of_right_zero`), and `q = 0` nonexistence sharpness
   counterexamples (`ODE.not_exists_negSol_right_neg_of_q_zero`,
   `ODE.not_exists_isSingularFirstOrderNegSol_right_zero_of_q_zero`).

## Main declarations

* `ODE.exists_negSol_right_neg`, `ODE.existsUnique_negSol_right_neg`.
* `ODE.exists_isSingularFirstOrderNegSol_right_zero`,
  `ODE.existsUnique_isSingularFirstOrderNegSol_right_zero`.
* `ODE.isSingularFirstOrderNegSol_const_neg_one`, `ODE.eqOn_poly_of_right_zero`,
  `ODE.not_exists_negSol_right_neg_of_q_zero`,
  `ODE.not_exists_isSingularFirstOrderNegSol_right_zero_of_q_zero`.

## References

* Diego Berti, Andrea Corli, Luisa Malaguti, *Diffusion-convection reaction equations with
  sign-changing diffusivity and bistable reaction term*, arXiv:2107.10530 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Metric Real Set
open scoped NNReal Topology

namespace ODE

/-! ## 1. Backward Continuation from `z σ₂ = -ε < 0` -/

section BackwardShooting

private lemma exists_hc_q_bounds {h q : ℝ → ℝ} {σ₁ σ₂ c : ℝ}
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂)) :
    ∃ H Q : ℝ, 0 ≤ H ∧ 0 ≤ Q ∧ (∀ φ ∈ Icc σ₁ σ₂, |h φ - c| ≤ H) ∧
      (∀ φ ∈ Icc σ₁ σ₂, |q φ| ≤ Q) := by
  obtain ⟨H₀, hH₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  obtain ⟨Q₀, hQ₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  refine ⟨max H₀ 0 + |c|, max Q₀ 0, by positivity, le_max_right _ _, fun φ hφ ↦ ?_,
    fun φ hφ ↦ (by simpa [Real.norm_eq_abs] using hQ₀ φ hφ : |q φ| ≤ Q₀).trans (le_max_left _ _)⟩
  have h1 := (by simpa [Real.norm_eq_abs] using hH₀ φ hφ : |h φ| ≤ H₀).trans (le_max_left H₀ 0)
  exact (abs_sub _ _).trans (add_le_add h1 le_rfl)

/-- Clamped Picard–Lindelöf backward continuation on `[a, σ₂]` for `a ∈ (σ₁, σ₂)`. -/
private lemma exists_negSol_subinterval_right_neg {q h : ℝ → ℝ} {σ₁ σ₂ c ε a H Q : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hε : 0 < ε) (ha : a ∈ Ioo σ₁ σ₂)
    (hH_nn : 0 ≤ H) (hH : ∀ φ ∈ Icc σ₁ σ₂, |h φ - c| ≤ H)
    (hQ_nn : 0 ≤ Q) (hQ : ∀ φ ∈ Icc σ₁ σ₂, |q φ| ≤ Q) :
    ∃ z : ℝ → ℝ, IsSingularFirstOrderNegSol q h a σ₂ c z ∧ z σ₂ = -ε ∧
      ∀ φ ∈ Icc a σ₂, -(ε + 1) - (H + Q + 1) * (σ₂ - φ) ≤ z φ := by
  let M : ℝ := ε + 1 + (H + Q + 1) * (σ₂ - σ₁)
  have hM_gt : ε + 1 ≤ M := by dsimp [M]; nlinarith [hH_nn, hQ_nn, hσ.le]
  let φ₁ : ℝ := max a (σ₂ - ε / (2 * (H + 1)))
  have hφ₁_a : a ≤ φ₁ := le_max_left _ _
  have hφ₁_lt : φ₁ < σ₂ := max_lt ha.2 (by linarith [div_pos hε (by positivity : 0 < 2 * (H + 1))])
  have hIcc_aφ₁ : Icc a φ₁ ⊆ Ioo σ₁ σ₂ := fun _ ht ↦ ⟨ha.1.trans_le ht.1, ht.2.trans_lt hφ₁_lt⟩
  obtain ⟨tm, htm_mem, htm_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨a, left_mem_Icc.mpr hφ₁_a⟩ (hq.mono (hIcc_aφ₁.trans Ioo_subset_Icc_self))
  let q_min : ℝ := q tm
  have hq_min_pos : 0 < q_min := hq_pos tm (hIcc_aφ₁ htm_mem)
  let δ : ℝ := min 1 (min (ε / 2) (q_min / (H + 1)))
  have hδ_pos : 0 < δ :=
    lt_min zero_lt_one (lt_min (half_pos hε) (div_pos hq_min_pos (by linarith)))
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_le_half : δ ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_q : δ ≤ q_min / (H + 1) := (min_le_right _ _).trans (min_le_right _ _)
  let clamp : ℝ → ℝ := fun u ↦ max (-M) (min (-δ) u)
  have hclamp_lip : LipschitzWith 1 clamp := (LipschitzWith.id.const_min (-δ)).const_max (-M)
  have hclamp_le : ∀ u, clamp u ≤ -δ := fun u ↦ max_le (by linarith) (min_le_left _ _)
  have hclamp_of_mem : ∀ {u}, -M ≤ u → u ≤ -δ → clamp u = u := fun {u} h1 h2 ↦ by
    dsimp [clamp]; rw [min_eq_right h2, max_eq_right h1]
  have hclamp_of_le_neg_one : ∀ {u}, u ≤ -1 → clamp u ≤ -1 := fun {u} hu ↦ by
    dsimp [clamp]; rw [min_eq_right (hu.trans (by linarith))]; exact max_le (by linarith) hu
  have hclamp_of_ge_neg_δ : ∀ {u}, -δ ≤ u → clamp u = -δ := fun {u} hu ↦ by
    dsimp [clamp]; rw [min_eq_left hu, max_eq_right (by linarith)]
  let F : ℝ → ℝ → ℝ := fun φ u ↦ h φ - c - q φ / clamp u
  let K_val : ℝ := Q / δ ^ 2
  let L_val : ℝ := H + Q / δ
  let A_val : ℝ := L_val * (σ₂ - a)
  have hK_nn : 0 ≤ K_val := div_nonneg hQ_nn (sq_nonneg _)
  have hL_nn : 0 ≤ L_val := add_nonneg hH_nn (div_nonneg hQ_nn hδ_pos.le)
  have hA_nn : 0 ≤ A_val := mul_nonneg hL_nn (sub_nonneg.mpr ha.2.le)
  let K : ℝ≥0 := ⟨K_val, hK_nn⟩
  let L : ℝ≥0 := ⟨L_val, hL_nn⟩
  let A : ℝ≥0 := ⟨A_val, hA_nn⟩
  have hIcc_aσ₂ : Icc a σ₂ ⊆ Icc σ₁ σ₂ := Icc_subset_Icc_left ha.1.le
  let t₀ : Icc a σ₂ := ⟨σ₂, ha.2.le, le_rfl⟩
  have hpl : IsPicardLindelof F t₀ (-ε) A 0 L K :=
    { lipschitzOnWith := fun φ hφ ↦ LipschitzOnWith.of_dist_le_mul fun u₁ _ u₂ _ ↦ by
        have hφ' := hIcc_aσ₂ hφ
        rw [Real.dist_eq, Real.dist_eq]
        have heq : F φ u₁ - F φ u₂ = q φ * (clamp u₁ - clamp u₂) / (clamp u₁ * clamp u₂) := by
          have hc1 : clamp u₁ ≠ 0 := ((hclamp_le u₁).trans_lt (neg_lt_zero.mpr hδ_pos)).ne
          have hc2 : clamp u₂ ≠ 0 := ((hclamp_le u₂).trans_lt (neg_lt_zero.mpr hδ_pos)).ne
          dsimp [F]; field_simp [hc1, hc2]; ring
        have hmul_ge : δ ^ 2 ≤ clamp u₁ * clamp u₂ := by
          have h1 : δ ≤ -clamp u₁ := by linarith [hclamp_le u₁]
          have h2 : δ ≤ -clamp u₂ := by linarith [hclamp_le u₂]
          nlinarith [hδ_pos.le]
        have hlip_c : |clamp u₁ - clamp u₂| ≤ |u₁ - u₂| := by
          simpa [Real.dist_eq] using hclamp_lip.dist_le_mul u₁ u₂
        rw [heq, abs_div, abs_mul, abs_of_pos (lt_of_lt_of_le (pow_pos hδ_pos 2) hmul_ge)]
        calc |q φ| * |clamp u₁ - clamp u₂| / (clamp u₁ * clamp u₂)
          _ ≤ Q * |u₁ - u₂| / δ ^ 2 := div_le_div₀ (mul_nonneg hQ_nn (abs_nonneg (u₁ - u₂)))
              (mul_le_mul (hQ φ hφ') hlip_c (abs_nonneg _) hQ_nn) (pow_pos hδ_pos 2) hmul_ge
          _ = (K : ℝ) * |u₁ - u₂| := by change Q * |u₁ - u₂| / δ ^ 2 = (Q / δ ^ 2) * |u₁ - u₂|; ring
      continuousOn := fun u _ ↦
        ((hh.mono hIcc_aσ₂).sub continuousOn_const).sub ((hq.mono hIcc_aσ₂).div_const _)
      norm_le := fun φ hφ u _ ↦ by
        have hφ' := hIcc_aσ₂ hφ
        have hδ_le_c : δ ≤ |clamp u| := by
          rw [abs_of_neg ((hclamp_le u).trans_lt (neg_lt_zero.mpr hδ_pos))]; linarith [hclamp_le u]
        rw [Real.norm_eq_abs]
        calc |h φ - c - q φ / clamp u| ≤ |h φ - c| + |q φ / clamp u| := abs_sub _ _
          _ ≤ H + Q / δ := add_le_add (hH φ hφ')
              (by rw [abs_div]; exact div_le_div₀ hQ_nn (hQ φ hφ') hδ_pos hδ_le_c)
          _ = (L : ℝ) := rfl
      mul_max_le := by
        change L_val * max (σ₂ - σ₂) (σ₂ - a) ≤ A_val - 0
        rw [sub_self, max_eq_right (sub_nonneg.mpr ha.2.le), sub_zero] }
  obtain ⟨α, hα⟩ := FunSpace.exists_isFixedPt_next hpl (mem_closedBall_self le_rfl)
  let z : ℝ → ℝ := α.compProj
  have hz_cont : Continuous z := α.continuous_compProj
  have hz_right : z σ₂ = -ε := by
    change α.compProj t₀.val = -ε
    rw [FunSpace.compProj_val, ← hα, FunSpace.next_apply₀]
  have hz_deriv_oo : ∀ φ ∈ Ioo a σ₂, HasDerivAt z (F φ (z φ)) φ := fun φ hφ ↦ by
    have hd : HasDerivWithinAt z (F φ (z φ)) (Icc a σ₂) φ :=
      (ODE.hasDerivWithinAt_picard_Icc t₀.property hpl.continuousOn_uncurry
        hz_cont.continuousOn (fun _ _ ↦ α.compProj_mem_closedBall hpl.mul_max_le) (-ε)
        (Ioo_subset_Icc_self hφ)).congr_of_mem (fun t' ht' ↦ by
          dsimp only [z]
          nth_rw 1 [← hα]
          rw [FunSpace.compProj_of_mem ht', FunSpace.next_apply])
        (Ioo_subset_Icc_self hφ)
    exact hd.hasDerivAt (Icc_mem_nhds hφ.1 hφ.2)
  have hq_nonneg : ∀ φ ∈ Icc σ₁ σ₂, 0 ≤ q φ := fun φ hφ ↦ by
    have hcl : φ ∈ closure (Ioo σ₁ σ₂) := by rwa [closure_Ioo hσ.ne]
    have hne : (𝓝[Ioo σ₁ σ₂] φ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    exact ge_of_tendsto ((hq φ hφ).mono_left (nhdsWithin_mono φ Ioo_subset_Icc_self))
      (eventually_mem_nhdsWithin.mono fun t (ht : t ∈ Ioo σ₁ σ₂) ↦ (hq_pos t ht).le)
  -- 1. Lower bound `y_low φ ≤ z φ` on `[a, σ₂]`.
  let y_low : ℝ → ℝ := fun φ ↦ -(ε + 1) - (H + Q + 1) * (σ₂ - φ)
  have hy_low_cont : Continuous y_low :=
    continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_id))
  have hy_low_deriv : ∀ φ, HasDerivAt y_low (H + Q + 1) φ := fun φ ↦
    ((hasDerivAt_const φ (-(ε + 1))).sub
      (((hasDerivAt_const φ σ₂).sub (hasDerivAt_id' φ)).const_mul (H + Q + 1))).congr_deriv
      (by ring)
  have hz_ge_low : ∀ φ ∈ Icc a σ₂, y_low φ ≤ z φ := fun φ hφ ↦ by
    rcases eq_or_lt_of_le hφ.2 with rfl | hφ_lt
    · simp [y_low, hz_right]
    by_contra hnot; push Not at hnot
    have hpos := pos_of_left_pos_of_deriv_nonneg hφ_lt
      ((hy_low_cont.continuousOn.sub hz_cont.continuousOn).mono (subset_univ _))
      (fun t ht ↦ (hy_low_deriv t).sub (hz_deriv_oo t ⟨hφ.1.trans_lt ht.1, ht.2⟩))
      (fun t ht hdt ↦ by
        have ht_cc := hIcc_aσ₂ ⟨hφ.1.trans ht.1.le, ht.2.le⟩
        have hprod_nn : 0 ≤ (H + Q + 1) * (σ₂ - t) :=
          mul_nonneg (by linarith) (sub_nonneg.mpr ht.2.le)
        have hy_le : y_low t ≤ -1 := by dsimp [y_low]; linarith
        have hcl_le : clamp (z t) ≤ -1 := hclamp_of_le_neg_one ((sub_pos.mp hdt).le.trans hy_le)
        have hq_div : |q t / clamp (z t)| ≤ Q := by
          rw [abs_div, abs_of_neg (hcl_le.trans_lt (by norm_num))]
          exact (div_le_self (abs_nonneg (q t)) (by linarith)).trans (hQ t ht_cc)
        have hF_le : F t (z t) ≤ H + Q :=
          (le_abs_self _).trans ((abs_sub _ _).trans (add_le_add (hH t ht_cc) hq_div))
        linarith) (sub_pos.mpr hnot)
    dsimp only [Pi.sub_apply, y_low] at hpos
    rw [hz_right, sub_self, mul_zero, sub_zero] at hpos
    linarith
  have hz_ge_negM : ∀ φ ∈ Icc a σ₂, -M ≤ z φ := fun φ hφ ↦ by
    have h1 := hz_ge_low φ hφ
    have h2 : -M ≤ y_low φ := by
      dsimp [M, y_low]; have : σ₂ - φ ≤ σ₂ - σ₁ := by linarith [(hIcc_aσ₂ hφ).1]
      nlinarith [hH_nn, hQ_nn]
    exact h2.trans h1
  -- 2. Upper bound `z φ ≤ -δ` on `[φ₁, σ₂]`.
  let y_top : ℝ → ℝ := fun φ ↦ -ε + (H + 1) * (σ₂ - φ)
  have hy_top_cont : Continuous y_top :=
    continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id))
  have hy_top_deriv : ∀ φ, HasDerivAt y_top (-(H + 1)) φ := fun φ ↦
    ((hasDerivAt_const φ (-ε)).add
      (((hasDerivAt_const φ σ₂).sub (hasDerivAt_id' φ)).const_mul (H + 1))).congr_deriv (by ring)
  have hdiff_mono : MonotoneOn (fun φ ↦ z φ - y_top φ) (Icc a σ₂) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ F t (z t) - -(H + 1))
      (convex_Icc a σ₂) ((hz_cont.continuousOn.sub hy_top_cont.continuousOn).mono (subset_univ _))
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact ((hz_deriv_oo t ht).sub (hy_top_deriv t)).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have ht_cc := hIcc_aσ₂ (Ioo_subset_Icc_self ht)
        have hq_div_nn : 0 ≤ -(q t / clamp (z t)) :=
          neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos (hq_nonneg t ht_cc)
            ((hclamp_le (z t)).trans (neg_nonpos.mpr hδ_pos.le)))
        have hhc : -H ≤ h t - c := (abs_le.mp (hH t ht_cc)).1
        dsimp [F]; linarith)
  have hz_le_top : ∀ φ ∈ Icc φ₁ σ₂, z φ ≤ -δ := fun φ hφ ↦ by
    have h1 := hdiff_mono ⟨hφ₁_a.trans hφ.1, hφ.2⟩ (right_mem_Icc.mpr ha.2.le) hφ.2
    dsimp only at h1
    rw [hz_right, show y_top σ₂ = -ε by simp [y_top], sub_self] at h1
    have hle : σ₂ - φ ≤ ε / (2 * (H + 1)) := by
      have := le_max_right a (σ₂ - ε / (2 * (H + 1)))
      dsimp [φ₁] at hφ; linarith [hφ.1]
    have hsimp : (H + 1) * (ε / (2 * (H + 1))) = ε / 2 := by field_simp [(by linarith : H + 1 ≠ 0)]
    have hmul : (H + 1) * (σ₂ - φ) ≤ ε / 2 :=
      hsimp ▸ mul_le_mul_of_nonneg_left hle (by linarith)
    dsimp [y_top] at h1; linarith
  -- 3. Upper bound `z φ ≤ -δ` on `[a, φ₁]`.
  have hz_le_negδ : ∀ φ ∈ Icc a σ₂, z φ ≤ -δ := fun φ hφ ↦ by
    rcases le_or_gt φ₁ φ with hge | hlt
    · exact hz_le_top φ ⟨hge, hφ.2⟩
    by_contra hnot; push Not at hnot
    have hpos := pos_of_left_pos_of_deriv_nonneg hlt
      ((hz_cont.continuousOn.sub continuousOn_const).mono (subset_univ _))
      (fun t ht ↦ (hz_deriv_oo t ⟨hφ.1.trans_lt ht.1, lt_trans ht.2 hφ₁_lt⟩).sub_const (-δ))
      (fun t ht hdt ↦ by
        have ht_aφ₁ : t ∈ Icc a φ₁ := ⟨hφ.1.trans ht.1.le, ht.2.le⟩
        have hcl : clamp (z t) = -δ := hclamp_of_ge_neg_δ (sub_pos.mp hdt).le
        have hfrac : H + 1 ≤ q t / δ := by
          rw [le_div_iff₀ hδ_pos]
          calc (H + 1) * δ ≤ (H + 1) * (q_min / (H + 1)) :=
                mul_le_mul_of_nonneg_left hδ_le_q (by linarith)
            _ = q_min := mul_div_cancel₀ q_min (by linarith)
            _ ≤ q t := htm_min ht_aφ₁
        have hhc : -H ≤ h t - c := by linarith [(abs_le.mp (hH t (hIcc_aσ₂ ⟨ht_aφ₁.1,
          ht_aφ₁.2.trans hφ₁_lt.le⟩))).1]
        dsimp [F]; rw [hcl, div_neg, sub_neg_eq_add]; linarith)
      (sub_pos.mpr hnot)
    dsimp only [Pi.sub_apply] at hpos
    linarith [hz_le_top φ₁ ⟨le_rfl, hφ₁_lt.le⟩]
  refine ⟨z, ⟨ha.2, hz_cont.continuousOn, fun φ hφ ↦ ?_, fun φ hφ ↦ ?_⟩, hz_right, hz_ge_low⟩
  · exact (hz_le_negδ φ (Ioo_subset_Icc_self hφ)).trans_lt (neg_lt_zero.mpr hδ_pos)
  · have hcl : clamp (z φ) = z φ := hclamp_of_mem
      (hz_ge_negM φ (Ioo_subset_Icc_self hφ)) (hz_le_negδ φ (Ioo_subset_Icc_self hφ))
    simpa [F, hcl] using hz_deriv_oo φ hφ

/-- **Existence of backward continuation from `z σ₂ = -ε < 0`**: for `h, q` continuous on
`[σ₁, σ₂]` with `q > 0` on `(σ₁, σ₂)`, any `c : ℝ` and `ε > 0`, there exists a negative solution
`z` on `(σ₁, σ₂)` with `z σ₂ = -ε`. -/
theorem exists_negSol_right_neg {q h : ℝ → ℝ} {σ₁ σ₂ c ε : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hε : 0 < ε) :
    ∃ z : ℝ → ℝ, IsSingularFirstOrderNegSol q h σ₁ σ₂ c z ∧ z σ₂ = -ε := by
  classical
  obtain ⟨H, Q, hH_nn, hQ_nn, hH, hQ⟩ := exists_hc_q_bounds (c := c) hh hq
  let aSeq : ℕ → ℝ := fun n ↦ σ₁ + (σ₂ - σ₁) / ((n : ℝ) + 2)
  have haSeq_mem : ∀ n : ℕ, aSeq n ∈ Ioo σ₁ σ₂ := fun n ↦ by
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hgt : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨by dsimp [aSeq]; linarith [div_pos (sub_pos.mpr hσ) hpos],
      by dsimp [aSeq]; linarith [div_lt_self (sub_pos.mpr hσ) hgt]⟩
  have haSeq_anti : Antitone aSeq := fun m n hmn ↦ by dsimp [aSeq]; gcongr
  have haSeq_tend : Tendsto aSeq atTop (𝓝 σ₁) := by
    have hinv : Tendsto (fun n : ℕ ↦ (σ₂ - σ₁) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [aSeq] using tendsto_const_nhds.add hinv
  choose zN hzN_sol hzN_right hzN_low using fun n : ℕ ↦
    exists_negSol_subinterval_right_neg hσ hh hq hq_pos hε (haSeq_mem n) hH_nn hH hQ_nn hQ
  have hagree : ∀ m n : ℕ, m ≤ n → EqOn (zN m) (zN n) (Icc (aSeq m) σ₂) := fun m n hmn ↦
    eqOn_Icc_of_right_eq (hzN_sol m)
      ((hzN_sol n).restrict_Icc (haSeq_anti hmn) (haSeq_mem m).2 le_rfl)
      (fun φ hφ ↦ (hq_pos φ (Ioo_subset_Ioo_left (haSeq_mem m).1.le hφ)).le)
      ((hzN_right m).trans (hzN_right n).symm)
  let zIoc : ℝ → ℝ := fun φ ↦
    if hφ : σ₁ < φ then zN (Nat.find ((haSeq_tend.eventually (gt_mem_nhds hφ)).exists)) φ else 0
  have hzIoc_eq : ∀ n : ℕ, EqOn zIoc (zN n) (Icc (aSeq n) σ₂) := fun n φ hφ ↦ by
    have hφ_gt : σ₁ < φ := (haSeq_mem n).1.trans_le hφ.1
    simp only [zIoc, hφ_gt, ↓reduceDIte]
    let k : ℕ := Nat.find ((haSeq_tend.eventually (gt_mem_nhds hφ_gt)).exists)
    have hk_lt : aSeq k < φ := Nat.find_spec ((haSeq_tend.eventually (gt_mem_nhds hφ_gt)).exists)
    rcases le_total k n with hkn | hnk
    · exact hagree k n hkn ⟨hk_lt.le, hφ.2⟩
    · exact (hagree n k hnk hφ).symm
  have hzIoc_neg : ∀ φ ∈ Ioo σ₁ σ₂, zIoc φ < 0 := fun φ hφ ↦ by
    let n : ℕ := Nat.find ((haSeq_tend.eventually (gt_mem_nhds hφ.1)).exists)
    have hn_lt : aSeq n < φ := Nat.find_spec ((haSeq_tend.eventually (gt_mem_nhds hφ.1)).exists)
    rw [hzIoc_eq n ⟨hn_lt.le, hφ.2.le⟩]; exact (hzN_sol n).neg_on_Ioo ⟨hn_lt, hφ.2⟩
  have hzIoc_right : zIoc σ₂ = -ε := by
    rw [hzIoc_eq 0 ⟨(haSeq_mem 0).2.le, le_rfl⟩, hzN_right 0]
  have hzIoc_deriv : ∀ φ ∈ Ioo σ₁ σ₂, HasDerivAt zIoc (h φ - c - q φ / zIoc φ) φ := fun φ hφ ↦ by
    let n : ℕ := Nat.find ((haSeq_tend.eventually (gt_mem_nhds hφ.1)).exists)
    have hn_lt : aSeq n < φ := Nat.find_spec ((haSeq_tend.eventually (gt_mem_nhds hφ.1)).exists)
    rw [hzIoc_eq n ⟨hn_lt.le, hφ.2.le⟩]
    exact ((hzN_sol n).hasDerivAt ⟨hn_lt, hφ.2⟩).congr_of_eventuallyEq
      (Filter.mem_of_superset (Icc_mem_nhds hn_lt hφ.2) fun t ht ↦ hzIoc_eq n ht)
  have hzIoc_cont : ContinuousOn zIoc (Ioc σ₁ σ₂) := fun φ hφ ↦ by
    let n : ℕ := Nat.find ((haSeq_tend.eventually (gt_mem_nhds hφ.1)).exists)
    have hn_lt : aSeq n < φ := Nat.find_spec ((haSeq_tend.eventually (gt_mem_nhds hφ.1)).exists)
    have hnhds : Icc (aSeq n) σ₂ ∈ 𝓝[Ioc σ₁ σ₂] φ :=
      mem_of_superset (inter_mem_nhdsWithin (Ioc σ₁ σ₂) (Ici_mem_nhds hn_lt))
        fun t ht ↦ ⟨ht.2, ht.1.2⟩
    exact ContinuousWithinAt.congr_of_eventuallyEq
      (((hzN_sol n).continuousOn φ ⟨hn_lt.le, hφ.2⟩).mono_left (nhdsWithin_le_of_mem hnhds))
      (Filter.mem_of_superset hnhds fun t ht ↦ hzIoc_eq n ht) (hzIoc_eq n ⟨hn_lt.le, hφ.2⟩)
  let M : ℝ := ε + 1 + (H + Q + 1) * (σ₂ - σ₁)
  let L : ℝ := 2 * (H * M + Q)
  have hsq_lip : ∀ φ₁ ∈ Ioc σ₁ σ₂, ∀ φ₂ ∈ Ioc σ₁ σ₂,
      |zIoc φ₁ ^ 2 - zIoc φ₂ ^ 2| ≤ L * |φ₁ - φ₂| := fun φ₁ hφ₁ φ₂ hφ₂ ↦ by
    have ha_gt : σ₁ < min φ₁ φ₂ := lt_min hφ₁.1 hφ₂.1
    let n : ℕ := Nat.find ((haSeq_tend.eventually (gt_mem_nhds ha_gt)).exists)
    have hn_lt : aSeq n < min φ₁ φ₂ :=
      Nat.find_spec ((haSeq_tend.eventually (gt_mem_nhds ha_gt)).exists)
    have hφ₁_cc : φ₁ ∈ Icc (aSeq n) σ₂ := ⟨hn_lt.le.trans (min_le_left _ _), hφ₁.2⟩
    have hφ₂_cc : φ₂ ∈ Icc (aSeq n) σ₂ := ⟨hn_lt.le.trans (min_le_right _ _), hφ₂.2⟩
    rw [hzIoc_eq n hφ₁_cc, hzIoc_eq n hφ₂_cc]
    have hIcc_n : Icc (aSeq n) σ₂ ⊆ Icc σ₁ σ₂ := Icc_subset_Icc_left (haSeq_mem n).1.le
    refine abs_sq_sub_sq_le_of_energy_bound (hzN_sol n) (hh.mono hIcc_n) (hq.mono hIcc_n)
      (fun t ht ↦ hH t (hIcc_n ht)) (fun t ht ↦ hQ t (hIcc_n ht)) (fun t ht ↦ ?_)
      φ₁ hφ₁_cc φ₂ hφ₂_cc
    have hlow := hzN_low n t ht
    have hsub_le : σ₂ - t ≤ σ₂ - σ₁ := by linarith [(hIcc_n ht).1]
    dsimp [M]; nlinarith [hH_nn, hQ_nn]
  let b : ℕ → ℝ := fun n ↦ zIoc (aSeq n) ^ 2
  have hb_cauchy : CauchySeq b := by
    rw [Metric.cauchySeq_iff]
    intro η hη
    have ha_cauchy := haSeq_tend.cauchySeq
    rw [Metric.cauchySeq_iff] at ha_cauchy
    have hM_nn : 0 ≤ M := by dsimp [M]; nlinarith [hH_nn, hQ_nn, hσ.le, hε.le]
    let L₁ : ℝ := L + 1
    have hL₁ : 0 < L₁ := by dsimp [L₁, L]; positivity
    obtain ⟨N, hN⟩ := ha_cauchy (η / L₁) (div_pos hη hL₁)
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    have h1 := hsq_lip (aSeq m) ⟨(haSeq_mem m).1, (haSeq_mem m).2.le⟩
      (aSeq k) ⟨(haSeq_mem k).1, (haSeq_mem k).2.le⟩
    have h2 : |aSeq m - aSeq k| < η / L₁ := by simpa only [Real.dist_eq] using hN m hm k hk
    rw [Real.dist_eq]
    calc |b m - b k| ≤ L * |aSeq m - aSeq k| := h1
      _ ≤ L₁ * |aSeq m - aSeq k| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < L₁ * (η / L₁) := mul_lt_mul_of_pos_left h2 hL₁
      _ = η := mul_div_cancel₀ η hL₁.ne'
  obtain ⟨w₁, hw₁_lim⟩ := cauchySeq_tendsto_of_complete hb_cauchy
  have hw_bound : ∀ φ ∈ Ioc σ₁ σ₂, |zIoc φ ^ 2 - w₁| ≤ L * |φ - σ₁| := fun φ hφ ↦
    le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub hw₁_lim).abs)
      (tendsto_const_nhds.mul ((tendsto_const_nhds.sub haSeq_tend).abs))
      (Eventually.of_forall fun n ↦ hsq_lip φ hφ (aSeq n) ⟨(haSeq_mem n).1, (haSeq_mem n).2.le⟩)
  let z : ℝ → ℝ := fun φ ↦ if φ = σ₁ then -√w₁ else zIoc φ
  have hz_eq_Ioc : EqOn z zIoc (Ioc σ₁ σ₂) := fun φ hφ ↦ by simp only [z, hφ.1.ne', ↓reduceIte]
  have hz_tend_left : Tendsto z (𝓝[Ioc σ₁ σ₂] σ₁) (𝓝 (z σ₁)) := by
    rw [show z σ₁ = -√w₁ by simp only [z, ↓reduceIte]]
    have hw_tend : Tendsto (fun φ ↦ zIoc φ ^ 2) (𝓝[Ioc σ₁ σ₂] σ₁) (𝓝 w₁) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hlin : Tendsto (fun φ ↦ L * |φ - σ₁|) (𝓝[Ioc σ₁ σ₂] σ₁) (𝓝 (L * |σ₁ - σ₁|)) :=
        ((continuous_const.mul
          (continuous_id.sub continuous_const).abs).continuousAt).tendsto.mono_left
          nhdsWithin_le_nhds
      rw [sub_self, abs_zero, mul_zero] at hlin
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlin
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (eventually_mem_nhdsWithin.mono fun φ hφ ↦ by
          simpa only [Real.norm_eq_abs] using hw_bound φ hφ)
    refine (continuous_sqrt.neg.continuousAt.tendsto.comp hw_tend).congr'
      (eventually_mem_nhdsWithin.mono fun φ hφ ↦ ?_)
    have hle : zIoc φ ≤ 0 := (eq_or_lt_of_le hφ.2).elim (fun h ↦ by linarith [h ▸ hzIoc_right])
      (fun h ↦ (hzIoc_neg φ ⟨hφ.1, h⟩).le)
    dsimp only [Function.comp_def]
    change -√(zIoc φ ^ 2) = z φ
    rw [Real.sqrt_sq_eq_abs, abs_of_nonpos hle, neg_neg, hz_eq_Ioc hφ]
  have hz_cont : ContinuousOn z (Icc σ₁ σ₂) := fun φ hφ ↦ by
    rcases eq_or_lt_of_le hφ.1 with heq | hgt
    · rw [← heq]
      have hIcc_ins : Icc σ₁ σ₂ = insert σ₁ (Ioc σ₁ σ₂) := by
        ext t; constructor
        · intro ht
          rcases eq_or_lt_of_le ht.1 with rfl | h1
          · exact Or.inl rfl
          · exact Or.inr ⟨h1, ht.2⟩
        · rintro (rfl | ht)
          · exact left_mem_Icc.mpr hσ.le
          · exact Ioc_subset_Icc_self ht
      rw [ContinuousWithinAt, hIcc_ins, nhdsWithin_insert]
      exact (tendsto_pure_nhds z σ₁).sup hz_tend_left
    · have hnhds : Ioc σ₁ σ₂ ∈ 𝓝[Icc σ₁ σ₂] φ :=
        mem_of_superset (inter_mem_nhdsWithin (Icc σ₁ σ₂) (Ioi_mem_nhds hgt))
          fun t ht ↦ ⟨ht.2, ht.1.2⟩
      exact ContinuousWithinAt.congr_of_eventuallyEq
        ((hzIoc_cont φ ⟨hgt, hφ.2⟩).mono_left (nhdsWithin_le_of_mem hnhds))
        (Filter.mem_of_superset hnhds fun t ht ↦ hz_eq_Ioc ht) (hz_eq_Ioc ⟨hgt, hφ.2⟩)
  refine ⟨z, ⟨hσ, hz_cont, fun φ hφ ↦ ?_, fun φ hφ ↦ ?_⟩,
    by rw [hz_eq_Ioc (right_mem_Ioc.mpr hσ), hzIoc_right]⟩
  · rw [hz_eq_Ioc (Ioo_subset_Ioc_self hφ)]; exact hzIoc_neg φ hφ
  · have hmem : Ioc σ₁ σ₂ ∈ 𝓝 φ := mem_of_superset (Ioo_mem_nhds hφ.1 hφ.2) Ioo_subset_Ioc_self
    rw [hz_eq_Ioc (Ioo_subset_Ioc_self hφ)]
    exact (hzIoc_deriv φ hφ).congr_of_eventuallyEq
      (Filter.mem_of_superset hmem fun t ht ↦ hz_eq_Ioc ht)

/-- **Existence and uniqueness of backward continuation from `z σ₂ = -ε < 0`**: for `h, q`
continuous on `[σ₁, σ₂]` with `q > 0` on `(σ₁, σ₂)`, any `c : ℝ` and `ε > 0`, there exists a
negative solution `z` on `(σ₁, σ₂)` with `z σ₂ = -ε`, unique on `[σ₁, σ₂]`. -/
theorem existsUnique_negSol_right_neg {q h : ℝ → ℝ} {σ₁ σ₂ c ε : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hε : 0 < ε) :
    ∃ z : ℝ → ℝ, IsSingularFirstOrderNegSol q h σ₁ σ₂ c z ∧ z σ₂ = -ε ∧
      ∀ w : ℝ → ℝ, IsSingularFirstOrderNegSol q h σ₁ σ₂ c w → w σ₂ = -ε →
        EqOn w z (Icc σ₁ σ₂) := by
  obtain ⟨z, hz, hz_right⟩ := exists_negSol_right_neg hσ hh hq hq_pos hε
  exact ⟨z, hz, hz_right, fun w hw hw_right ↦
    eqOn_Icc_of_right_eq hw hz (fun φ hφ ↦ (hq_pos φ hφ).le) (hw_right.trans hz_right.symm)⟩

end BackwardShooting

/-! ## 2. Existence and Uniqueness of the Right-Zero Shooting Solution `ζ_c` -/

section RightZeroShooting

/-- **Existence of the right-zero shooting solution `ζ_c`**: for `h, q` continuous on `[σ₁, σ₂]`
with `q > 0` on `(σ₁, σ₂)` and any `c : ℝ`, there exists a negative solution `ζ` on `(σ₁, σ₂)`
with `ζ σ₂ = 0`. -/
theorem exists_isSingularFirstOrderNegSol_right_zero {q h : ℝ → ℝ} {σ₁ σ₂ c : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) :
    ∃ ζ : ℝ → ℝ, IsSingularFirstOrderNegSol q h σ₁ σ₂ c ζ ∧ ζ σ₂ = 0 := by
  classical
  let εSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < εSeq n := fun n ↦ by dsimp [εSeq]; positivity
  choose zSeq hzSeq_sol hzSeq_right using fun n : ℕ ↦
    exists_negSol_right_neg (c := c) hσ hh hq hq_pos (hε_pos n)
  have hq_nn : ∀ φ ∈ Ioo σ₁ σ₂, 0 ≤ q φ := fun φ hφ ↦ (hq_pos φ hφ).le
  have hz_mono : ∀ φ ∈ Icc σ₁ σ₂, Monotone (fun n ↦ zSeq n φ) := fun φ hφ m n hmn ↦ by
    have hright : zSeq m σ₂ ≤ zSeq n σ₂ := by
      rw [hzSeq_right m, hzSeq_right n]; dsimp [εSeq]; gcongr
    exact le_on_Icc_of_right_le (hzSeq_sol m) (hzSeq_sol n) le_rfl hq_nn hright φ hφ
  obtain ⟨H, Q, hH_nn, hQ_nn, hH, hQ⟩ := exists_hc_q_bounds (c := c) hh hq
  let M : ℝ := 2 + (H + Q + 1) * (σ₂ - σ₁)
  let y_low : ℝ → ℝ := fun φ ↦ -2 - (H + Q + 1) * (σ₂ - φ)
  have hy_low_cont : ContinuousOn y_low (Icc σ₁ σ₂) :=
    (continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
  have hy_low_neg : ∀ φ ∈ Ioo σ₁ σ₂, y_low φ < 0 := fun φ hφ ↦ by
    dsimp [y_low]; nlinarith [hH_nn, hQ_nn, hφ.2]
  have hy_low_deriv : ∀ φ ∈ Ioo σ₁ σ₂, HasDerivAt y_low (H + Q + 1) φ := fun φ _ ↦
    ((hasDerivAt_const φ (-2 : ℝ)).sub
      (((hasDerivAt_const φ σ₂).sub (hasDerivAt_id' φ)).const_mul (H + Q + 1))).congr_deriv
      (by ring)
  have hy_low_ge : ∀ φ ∈ Ioo σ₁ σ₂, h φ - c - q φ / y_low φ ≤ H + Q + 1 := fun φ hφ ↦ by
    have hφ_cc := Ioo_subset_Icc_self hφ
    have hprod_nn : 0 ≤ (H + Q + 1) * (σ₂ - φ) := mul_nonneg (by linarith) (sub_nonneg.mpr hφ.2.le)
    have hy_le : y_low φ ≤ -1 := by dsimp [y_low]; linarith
    have hq_div : |q φ / y_low φ| ≤ Q := by
      rw [abs_div, abs_of_neg (hy_le.trans_lt (by norm_num))]
      exact (div_le_self (abs_nonneg (q φ)) (by linarith)).trans (hQ φ hφ_cc)
    linarith [(le_abs_self _).trans ((abs_sub _ _).trans (add_le_add (hH φ hφ_cc) hq_div))]
  have hz_bdd_below : ∀ n, ∀ φ ∈ Icc σ₁ σ₂, -M ≤ zSeq n φ := fun n φ hφ ↦ by
    have hright : y_low σ₂ ≤ zSeq n σ₂ := by
      rw [hzSeq_right n]
      have hε_le : εSeq n ≤ 1 := by
        dsimp [εSeq]
        exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      dsimp [y_low]; linarith
    have h1 := (hzSeq_sol n).le_on_Icc_of_barrier_right hy_low_cont hy_low_neg hy_low_deriv
      hq_nn hy_low_ge hright φ hφ
    have h2 : -M ≤ y_low φ := by dsimp [M, y_low]; nlinarith [hH_nn, hQ_nn, hφ.1]
    exact h2.trans h1
  let ζ : ℝ → ℝ := fun φ ↦ ⨆ n : ℕ, zSeq n φ
  have hζ_lim : ∀ φ ∈ Icc σ₁ σ₂, Tendsto (fun n ↦ zSeq n φ) atTop (𝓝 (ζ φ)) := fun φ hφ ↦
    tendsto_atTop_ciSup (hz_mono φ hφ)
      ⟨0, by rintro _ ⟨n, rfl⟩; exact (hzSeq_sol n).nonpos_on_Icc hφ⟩
  obtain ⟨hζ_cont, _, hζ_nonpos, hζ_int⟩ :=
    continuousOn_and_sq_integral_of_monotone_negSol hh hq tendsto_const_nhds hzSeq_sol
      (Or.inl hz_mono) hz_bdd_below hζ_lim
  have hζ_neg : ∀ φ ∈ Ioo σ₁ σ₂, ζ φ < 0 :=
    neg_on_Ioo_of_sq_div_two_integral_eq hh hq hq_pos hζ_cont
      (fun φ hφ ↦ hζ_nonpos φ (Ioo_subset_Icc_self hφ)) hζ_int
  obtain ⟨hζ_sol, _⟩ := tendstoUniformlyOn_Icc_of_monotone_negSol hσ hh hq tendsto_const_nhds
    hzSeq_sol (Or.inl hz_mono) hz_bdd_below hζ_lim hζ_neg
  have hζ_right : ζ σ₂ = 0 := by
    have hε_tend : Tendsto (fun n ↦ -εSeq n) atTop (𝓝 (0 : ℝ)) := by
      have : Tendsto εSeq atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using this.neg
    exact tendsto_nhds_unique
      ((hζ_lim σ₂ (right_mem_Icc.mpr hσ.le)).congr fun n ↦ hzSeq_right n) hε_tend
  exact ⟨ζ, hζ_sol, hζ_right⟩

/-- **Existence and uniqueness of the canonical right-zero solution `ζ_c`**: for `h, q` continuous
on `[σ₁, σ₂]` with `q > 0` on `(σ₁, σ₂)` and any `c : ℝ`, there exists a negative solution `ζ` on
`(σ₁, σ₂)` with `ζ σ₂ = 0`, unique on `[σ₁, σ₂]`. -/
theorem existsUnique_isSingularFirstOrderNegSol_right_zero {q h : ℝ → ℝ} {σ₁ σ₂ c : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) :
    ∃ ζ : ℝ → ℝ, IsSingularFirstOrderNegSol q h σ₁ σ₂ c ζ ∧ ζ σ₂ = 0 ∧
      ∀ w : ℝ → ℝ, IsSingularFirstOrderNegSol q h σ₁ σ₂ c w → w σ₂ = 0 →
        EqOn w ζ (Icc σ₁ σ₂) := by
  obtain ⟨ζ, hζ, hζ_right⟩ := exists_isSingularFirstOrderNegSol_right_zero hσ hh hq hq_pos
  exact ⟨ζ, hζ, hζ_right, fun w hw hw_right ↦
    eqOn_Icc_of_right_zero hw hζ (fun φ hφ ↦ (hq_pos φ hφ).le) hw_right hζ_right⟩

end RightZeroShooting

/-! ## 3. Concrete Shooting Benchmarks and `q > 0` Sharpness Counterexamples -/

section Witnesses

/-- Concrete right-negative solution `z(φ) = -1` on `[0, 1]` for `q(φ) = φ(1 - φ)`,
`h(φ) = -φ(1 - φ)`, and `c = 0` with `z(1) = -1`. -/
theorem isSingularFirstOrderNegSol_const_neg_one :
    IsSingularFirstOrderNegSol (fun φ ↦ φ * (1 - φ)) (fun φ ↦ -(φ * (1 - φ))) 0 1 0
      (fun _ ↦ -1) := by
  refine ⟨zero_lt_one, continuousOn_const, fun _ _ ↦ by norm_num, fun φ _ ↦ ?_⟩
  exact (hasDerivAt_const φ (-1 : ℝ)).congr_deriv (by ring)

/-- Every right-zero negative solution for `q(φ) = φ(1 - φ)`, `h(φ) = 2φ`, and `c = 2` on `[0, 1]`
coincides on `[0, 1]` with `φ ↦ -φ(1 - φ)`. -/
theorem eqOn_poly_of_right_zero {z : ℝ → ℝ}
    (hz : IsSingularFirstOrderNegSol (fun φ ↦ φ * (1 - φ)) (fun φ ↦ 2 * φ) 0 1 2 z)
    (hz_right : z 1 = 0) :
    EqOn z (fun φ ↦ -(φ * (1 - φ))) (Icc 0 1) :=
  eqOn_Icc_of_right_zero hz isSingularFirstOrderNegSol_poly_witness
    (fun _ hφ ↦ (mul_pos hφ.1 (sub_pos.mpr hφ.2)).le) hz_right (by norm_num)

/-- Sharpness counterexample for `ODE.exists_negSol_right_neg`: when `q ≡ 0` (violating `q > 0`
on `(0, 1)`) and `h ≡ -2`, `c = 0`, `ε = 1`, no negative solution exists with `z(1) = -1`. -/
theorem not_exists_negSol_right_neg_of_q_zero :
    ¬ ∃ z : ℝ → ℝ, IsSingularFirstOrderNegSol (fun _ ↦ 0) (fun _ ↦ -2) 0 1 0 z ∧ z 1 = -1 := by
  rintro ⟨z, hz, hz1⟩
  obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope z (fun _ ↦ -2) (by norm_num : (1 / 4 : ℝ) < 1)
    (hz.continuousOn.mono (Icc_subset_Icc_left (by norm_num)))
    (fun φ hφ ↦ by simpa using hz.hasDerivAt ⟨by linarith [hφ.1], hφ.2⟩)
  have hmul : -1 - z (1 / 4) = -2 * (1 - 1 / 4) := by
    rw [hz1] at hξ
    exact ((eq_div_iff (by norm_num)).mp hξ).symm
  have hz_neg := hz.neg_on_Ioo (show (1 / 4 : ℝ) ∈ Ioo 0 1 from ⟨by norm_num, by norm_num⟩)
  linarith

/-- Sharpness counterexample for `ODE.exists_isSingularFirstOrderNegSol_right_zero`: when
`q ≡ 0` (violating `q > 0` on `(0, 1)`) and `h ≡ -1`, `c = 0`, no negative solution exists with
`z(1) = 0`. -/
theorem not_exists_isSingularFirstOrderNegSol_right_zero_of_q_zero :
    ¬ ∃ z : ℝ → ℝ, IsSingularFirstOrderNegSol (fun _ ↦ 0) (fun _ ↦ -1) 0 1 0 z ∧ z 1 = 0 := by
  rintro ⟨z, hz, hz1⟩
  obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope z (fun _ ↦ -1) (by norm_num : (1 / 2 : ℝ) < 1)
    (hz.continuousOn.mono (Icc_subset_Icc_left (by norm_num)))
    (fun φ hφ ↦ by simpa using hz.hasDerivAt ⟨by linarith [hφ.1], hφ.2⟩)
  have hmul : 0 - z (1 / 2) = -1 * (1 - 1 / 2) := by
    rw [hz1] at hξ
    exact ((eq_div_iff (by norm_num)).mp hξ).symm
  have hz_neg := hz.neg_on_Ioo (show (1 / 2 : ℝ) ∈ Ioo 0 1 from ⟨by norm_num, by norm_num⟩)
  linarith

end Witnesses

end ODE

end
