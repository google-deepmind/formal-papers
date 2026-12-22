/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import PaperLib.Optimization.VariationalAnalysis.FrechetSmoothSpace
public import PaperLib.Optimization.VariationalAnalysis.MordukhovichSubdiff

import Mathlib.Analysis.Calculus.Deriv.Abs
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# Fréchet Sequential Subdifferentials and Mordukhovich's Lipschitz Criterion

Variational analysis of locally lower semicontinuous functionals on Fréchet-smooth renormable
Asplund Banach spaces:

1. **Borwein–Preiss fuzzy Fréchet approximation**:
   `exists_frechetSubdiff_approx_of_mem_analyticEpsSubdiff` and
   `exists_constant_frechetSubdiff_approx_of_isFrechetSmoothSpace` approximate every analytic
   `ε`-subgradient by an exact Fréchet subgradient at a nearby point with nearby value.
2. **Exact Fréchet sequential representations**:
   `zero_mem_singularSubdiffReal_of_isFrechetSmoothSpace`,
   `mem_mordukhovichSubdiffReal_iff_exists_frechetSubdiff`,
   `mem_singularSubdiffReal_iff_exists_frechetSubdiff`, and
   `mem_singularSubdiffReal_iff_exists_frechetSubdiff_strictAnti`.
3. **Mordukhovich's Lipschitz criterion** (Mordukhovich, *Variational Analysis and Generalized
   Differentiation I*, Theorem 3.52): equivalence on complete Fréchet-smooth Asplund spaces
   between `IsLocallyLipschitzAt f xBar` and `singularSubdiffReal f xBar = {0}` together with
   either `IsSNECAtReal f xBar` or Fréchet-level scaled subgradient compactness.
4. **`[Nontrivial]` sharpness witnesses**: nonsmooth `|t|`, continuous non-Lipschitz `√|t|`, and
   discontinuous non-LSC jump counterexample with `singularSubdiffReal f 0 = ∅`.

## Main declarations

- `VariationalAnalysis.exists_frechetSubdiff_approx_of_mem_analyticEpsSubdiff`,
  `VariationalAnalysis.exists_constant_frechetSubdiff_approx_of_isFrechetSmoothSpace`,
  `VariationalAnalysis.zero_mem_singularSubdiffReal_of_isFrechetSmoothSpace`,
  `VariationalAnalysis.mem_mordukhovichSubdiffReal_iff_exists_frechetSubdiff`,
  `VariationalAnalysis.mem_singularSubdiffReal_iff_exists_frechetSubdiff`,
  `VariationalAnalysis.mem_singularSubdiffReal_iff_exists_frechetSubdiff_strictAnti`.
- Lipschitz criterion theorems in `VariationalAnalysis`:
  `isLocallyLipschitzAt_iff_singularSubdiffReal_eq_singleton_zero_and_frechetSNEC` and
  `isLocallyLipschitzAt_iff_singularSubdiffReal_eq_singleton_zero_and_isSNECAtReal`.
- `VariationalAnalysis.exists_nontrivial_mordukhovich_lipschitz_criterion_nonsmooth`,
  `VariationalAnalysis.exists_nontrivial_mordukhovich_lipschitz_sharpness_singular`,
  `VariationalAnalysis.exists_nontrivial_singularSubdiffReal_empty_without_lsc`.

## References

* Patrick Mehlitz, Gerd Wachsmuth, *Subdifferentiation of nonconvex sparsity-promoting
  functionals on Lebesgue spaces*, arXiv:2107.09340 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped NNReal Pointwise

namespace VariationalAnalysis

/-! ### Fuzzy Fréchet Approximation and Fréchet Sequential Subdifferentials -/

section FrechetSequentialSubdiff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
private lemma lsc_closedBall_add_cont {s : Set X} (hs : IsClosed s) {f g : X → ℝ}
    (hf : ∀ x ∈ s, LowerSemicontinuousAt f x) (hg : Continuous g)
    {Φ : X → EReal} (hΦ_in : ∀ x ∈ s, Φ x = ((f x + g x : ℝ) : EReal))
    (hΦ_out : ∀ x ∉ s, Φ x = ⊤) : LowerSemicontinuous Φ := fun x a ha ↦ by
  change a < Φ x at ha
  by_cases hx : x ∈ s
  · rw [hΦ_in x hx] at ha
    obtain ⟨b, hab, hb⟩ : ∃ b : ℝ, a < (b : EReal) ∧ b < f x + g x := by
      cases a using EReal.rec with
      | bot => exact ⟨f x + g x - 1, EReal.bot_lt_coe _, by linarith⟩
      | top => exact False.elim (not_top_lt ha)
      | coe a₀ =>
        rw [EReal.coe_lt_coe_iff] at ha
        exact ⟨(a₀ + (f x + g x)) / 2, EReal.coe_lt_coe_iff.2 (by linarith), by linarith⟩
    let τ : ℝ := (f x + g x - b) / 2
    have hτ : 0 < τ := by dsimp [τ]; linarith
    filter_upwards [hf x hx (f x - τ) (sub_lt_self _ hτ),
      hg.continuousAt.eventually (Ioi_mem_nhds (sub_lt_self (g x) hτ))] with y hyf hyg
    change a < Φ y
    by_cases hy : y ∈ s
    · rw [hΦ_in y hy]; exact hab.trans (EReal.coe_lt_coe_iff.2 (by dsimp [τ] at *; linarith))
    · rw [hΦ_out y hy]; exact hab.trans (EReal.coe_lt_top b)
  · filter_upwards [hs.isOpen_compl.mem_nhds hx] with y hy
    change a < Φ y; rw [hΦ_out y hy]; rwa [hΦ_out x hx] at ha

/-- Quantitative fuzzy Fréchet approximation of an analytic `ε`-subgradient on a Banach space
equipped with a gauge `N` whose square is everywhere Fréchet differentiable: any
`η ∈ analyticEpsSubdiff ε (f · : EReal) u₀` of a locally lower semicontinuous `f : X → ℝ` is
approximated arbitrarily closely in primal point and function value by an exact Fréchet subgradient
`ηHat ∈ frechetSubdiff (f · : EReal) uHat` with
`‖ηHat - η‖ ≤ ((19 * c₂) / (3 * c₁)) * ε + δ`. -/
theorem exists_frechetSubdiff_approx_of_mem_analyticEpsSubdiff [CompleteSpace X]
    {N : X → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hN_equiv : ∀ x : X, c₁ * ‖x‖ ≤ N x ∧ N x ≤ c₂ * ‖x‖) (hN_zero : N 0 = 0)
    (hN_smul : ∀ c : ℝ, ∀ x : X, N (c • x) = |c| * N x)
    (hN_add : ∀ x₁ x₂ : X, N (x₁ + x₂) ≤ N x₁ + N x₂)
    (hN_diffSq : ∀ x : X, DifferentiableAt ℝ (fun z ↦ (N z) ^ 2) x)
    {f : X → ℝ} {u₀ : X} {r₀ ε δ : ℝ} (hr₀ : 0 < r₀)
    (hf_lsc : ∀ x ∈ Metric.closedBall u₀ r₀, LowerSemicontinuousAt f x)
    (hε : 0 ≤ ε) {η : StrongDual ℝ X}
    (hη : η ∈ analyticEpsSubdiff ε (fun x ↦ (f x : EReal)) u₀) (hδ : 0 < δ) :
    ∃ (uHat : X) (ηHat : StrongDual ℝ X),
      ‖uHat - u₀‖ < δ ∧ |f uHat - f u₀| < δ ∧
      ηHat ∈ frechetSubdiff (fun x ↦ (f x : EReal)) uHat ∧
      ‖ηHat - η‖ ≤ ((19 * c₂) / (3 * c₁)) * ε + δ := by
  have hN_neg : ∀ x, N (-x) = N x := fun x ↦ by simpa [neg_one_smul] using hN_smul (-1) x
  have hN_cont := continuous_of_gauge_equiv hc₂ (fun x ↦ (hN_equiv x).2) hN_smul hN_add
  let K : ℝ := (19 * c₂) / (3 * c₁)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let τ : ℝ := δ / (2 * (K + 1))
  have hτ_pos : 0 < τ := div_pos hδ (by positivity)
  have hKτ_le : K * τ ≤ δ := by
    have h2 : K * τ ≤ (K + 1) * τ := mul_le_mul_of_nonneg_right (by linarith) hτ_pos.le
    have h3 : (K + 1) * τ = δ / 2 := by dsimp [τ]; field_simp [show K + 1 ≠ 0 by positivity]
    linarith
  let α : ℝ := (ε + τ) / c₁
  have hα_pos : 0 < α := div_pos (by linarith) hc₁
  obtain ⟨r₁, hr₁, hsub_ball⟩ := Metric.eventually_nhds_iff.1
    ((mem_analyticEpsSubdiff_coe_iff.1 hη).2 τ hτ_pos)
  obtain ⟨r₂, hr₂, hlsc_u₀⟩ := Metric.eventually_nhds_iff.1
    (hf_lsc u₀ (Metric.mem_closedBall_self hr₀.le) (f u₀ - δ) (sub_lt_self _ hδ))
  let r : ℝ := min (r₀ / 2) (min (δ / 2) (min (r₁ / 2) (r₂ / 2)))
  have hr_pos : 0 < r := by positivity
  have hr_r0 : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
  have hr_δ : r < δ :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have hr_r1 : r < r₁ :=
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt
      (half_lt_self hr₁)
  have hr_r2 : r < r₂ :=
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt
      (half_lt_self hr₂)
  let γ : ℝ := min (c₁ * r / (2 * α)) (δ / (2 * (‖η‖ * (α / c₁) + 1)))
  have hγ_pos : 0 < γ := by positivity
  let q : X → ℝ := fun y ↦ (1 / (2 * γ)) * (N (y - u₀)) ^ 2
  let g : X → ℝ := fun y ↦ -f u₀ - η (y - u₀) + q y
  classical
  let Φ : X → EReal := fun y ↦
    if y ∈ Metric.closedBall u₀ r then ((f y + g y : ℝ) : EReal) else ⊤
  have hΦ_lsc : LowerSemicontinuous Φ := lsc_closedBall_add_cont
    (g := g) Metric.isClosed_closedBall
    (fun y hy ↦ hf_lsc y (Metric.closedBall_subset_closedBall hr_r0.le hy))
    ((continuous_const.sub (η.continuous.comp (continuous_id.sub continuous_const))).add
      (continuous_const.mul ((hN_cont.comp (continuous_id.sub continuous_const)).pow 2)))
    (fun y hy ↦ by dsimp [Φ]; rw [ite_eq_left_iff.2 (fun h ↦ False.elim (h hy))])
    (fun y hy ↦ by dsimp [Φ]; exact ite_eq_right_iff.2 (fun h ↦ False.elim (hy h)))
  have hΦ_lb : ∀ y : X, ((-(γ / 2) * α ^ 2 : ℝ) : EReal) ≤ Φ y := fun y ↦ by
    by_cases hy : y ∈ Metric.closedBall u₀ r
    · simp only [Φ, hy, ↓reduceIte, EReal.coe_le_coe_iff]
      have hy_r1 : dist y u₀ < r₁ := (Metric.mem_closedBall.1 hy).trans_lt hr_r1
      have hsub := hsub_ball hy_r1
      have hN_lb : (ε + τ) * ‖y - u₀‖ ≤ α * N (y - u₀) := by
        dsimp [α]; rw [div_mul_eq_mul_div, le_div_iff₀ hc₁]
        nlinarith [(hN_equiv (y - u₀)).1]
      have hsq : 0 ≤ (1 / (2 * γ)) * (N (y - u₀) - γ * α) ^ 2 := by positivity
      have hexp : (1 / (2 * γ)) * (N (y - u₀) - γ * α) ^ 2 =
          q y - α * N (y - u₀) + (γ / 2) * α ^ 2 := by
        dsimp [q]; field_simp [hγ_pos.ne']; ring
      dsimp [g]; linarith
    · dsimp [Φ]; rw [ite_eq_right_iff.2 (fun h ↦ False.elim (hy h))]; exact le_top
  have hΦ_u₀ : Φ u₀ = ((0 : ℝ) : EReal) := by
    dsimp [Φ]
    rw [ite_eq_left_iff.2 (fun h ↦ False.elim (h (Metric.mem_closedBall_self hr_pos.le)))]
    exact congrArg Real.toEReal (by simp [g, q, hN_zero])
  have hΦ_min : ∀ y : X, Φ u₀ ≤ Φ y + (((γ / 2) * α ^ 2 : ℝ) : EReal) := fun y ↦ by
    refine le_trans ?_ (add_le_add (hΦ_lb y) le_rfl)
    rw [hΦ_u₀, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  obtain ⟨uHat, ψ, gBP, hN_uHat, hψ_nn, hΦ_uHat, hmin_uHat, hψ_deriv, hgBP_norm⟩ :=
    exists_borwein_preiss_min hc₁ hc₂ hN_equiv hN_zero hN_neg hN_add hN_diffSq hΦ_lsc
      ⟨-(γ / 2) * α ^ 2, hΦ_lb⟩ (show 0 < (γ / 2) * α ^ 2 by positivity)
      (show 0 < γ * α by positivity) (by rw [hΦ_u₀]; exact EReal.coe_ne_top _) hΦ_min
  have huHat_norm : ‖uHat - u₀‖ ≤ (γ * α) / c₁ :=
    (le_div_iff₀' hc₁).2 ((hN_equiv (uHat - u₀)).1.trans hN_uHat)
  have huHat_ball : ‖uHat - u₀‖ < r := by
    have hγ1 : γ ≤ c₁ * r / (2 * α) := min_le_left _ _
    have h1 : γ * α ≤ c₁ * r / 2 := by
      have := mul_le_mul_of_nonneg_right hγ1 (show 0 ≤ 2 * α by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at this; linarith
    have h2 : (γ * α) / c₁ ≤ r / 2 := (div_le_iff₀ hc₁).2 (by linarith)
    linarith
  have huHat_cl : uHat ∈ Metric.closedBall u₀ r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using huHat_ball.le
  have hΦ_uHat_le : f uHat + g uHat ≤ 0 := by
    have h1 := (le_add_of_nonneg_right (EReal.coe_nonneg.2 hψ_nn)).trans hΦ_uHat
    rw [hΦ_u₀] at h1; simpa only [Φ, huHat_cl, ↓reduceIte, EReal.coe_le_coe_iff] using h1
  have hf_abs : |f uHat - f u₀| < δ := by
    rw [abs_lt]; refine ⟨?_, ?_⟩
    · linarith [hlsc_u₀ (by rw [dist_eq_norm]; exact huHat_ball.trans hr_r2)]
    · have hqu_nn : 0 ≤ q uHat := by dsimp [q]; positivity
      have hfu_le : f uHat - f u₀ ≤ ‖η‖ * ((γ * α) / c₁) := by
        have h1 : f uHat - f u₀ ≤ η (uHat - u₀) := by dsimp [g] at hΦ_uHat_le; linarith
        exact h1.trans (((Real.le_norm_self _).trans (η.le_opNorm _)).trans
          (mul_le_mul_of_nonneg_left huHat_norm (norm_nonneg η)))
      have hγ2 : γ ≤ δ / (2 * (‖η‖ * (α / c₁) + 1)) := min_le_right _ _
      have h2 : γ * (‖η‖ * (α / c₁) + 1) ≤ δ / 2 := by
        have := mul_le_mul_of_nonneg_right hγ2
          (show 0 ≤ 2 * (‖η‖ * (α / c₁) + 1) by positivity)
        rw [div_mul_cancel₀ _ (by positivity)] at this; linarith
      linarith [show ‖η‖ * ((γ * α) / c₁) = γ * (‖η‖ * (α / c₁)) by ring]
  let Lq : StrongDual ℝ X := fderiv ℝ (fun z ↦ (N z) ^ 2) (uHat - u₀)
  let q' : StrongDual ℝ X := (1 / (2 * γ)) • Lq
  have hq_deriv : HasFDerivAt q q' uHat :=
    (Lq.comp_id ▸ (hN_diffSq (uHat - u₀)).hasFDerivAt.comp uHat
      ((hasFDerivAt_id uHat).sub_const u₀)).const_mul _
  have hq'_norm : ‖q'‖ ≤ c₂ * α := by
    have hLq := norm_fderiv_sq_le_gauge hc₁ hc₂ hN_equiv hN_smul hN_add hN_diffSq (uHat - u₀)
    have hsm : ‖q'‖ = (1 / (2 * γ)) * ‖Lq‖ := by
      dsimp [q']; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left
      (hLq.trans (mul_le_mul_of_nonneg_left hN_uHat (by positivity)))
      (show 0 ≤ 1 / (2 * γ) by positivity)
    linarith [show (1 / (2 * γ)) * (2 * c₂ * (γ * α)) = c₂ * α by field_simp [hγ_pos.ne']]
  have hgBP_le : ‖gBP‖ ≤ (16 * c₂ / 3) * α := by
    linarith [show (32 * c₂ * ((γ / 2) * α ^ 2)) / (3 * (γ * α)) = (16 * c₂ / 3) * α by
      field_simp [hγ_pos.ne', hα_pos.ne']; ring]
  let ηHat : StrongDual ℝ X := η - q' - gBP
  have hdist_η : ‖ηHat - η‖ ≤ K * ε + δ := by
    rw [show ηHat - η = -(q' + gBP) by dsimp [ηHat]; abel, norm_neg]
    have hsum : ‖q' + gBP‖ ≤ K * ε + K * τ :=
      (norm_add_le q' gBP).trans <| (add_le_add hq'_norm hgBP_le).trans_eq
        (by dsimp [K, α]; field_simp [hc₁.ne']; ring)
    linarith
  have hgψ_deriv : HasFDerivAt (fun y ↦ g y + ψ y) (-ηHat) uHat := by
    have hη_d : HasFDerivAt (fun y ↦ -f u₀ - η (y - u₀)) (-η) uHat := by
      have hcomp : HasFDerivAt (fun y ↦ η (y - u₀)) η uHat :=
        η.comp_id ▸ η.hasFDerivAt.comp uHat ((hasFDerivAt_id uHat).sub_const u₀)
      simpa using hcomp.const_sub (-f u₀)
    have htot := (hη_d.add hq_deriv).add hψ_deriv
    rwa [show -η + q' + gBP = -ηHat by dsimp [ηHat]; abel] at htot
  have h0_sub : (0 : StrongDual ℝ X) ∈
      frechetSubdiff (fun y ↦ (f y : EReal) + ((g y + ψ y : ℝ) : EReal)) uHat := by
    refine zero_mem_frechetSubdiff_of_isLocalMin (by simp [← EReal.coe_add])
      (by simp [← EReal.coe_add]) ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (by simpa [dist_eq_norm] using huHat_ball : uHat ∈ Metric.ball u₀ r)] with y hy
    have hmin := hmin_uHat y
    have hy_cl : y ∈ Metric.closedBall u₀ r := Metric.ball_subset_closedBall hy
    simp only [Φ, huHat_cl, hy_cl, ↓reduceIte, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin ⊢
    linarith
  have hηHat_sub : ηHat ∈ frechetSubdiff (fun x ↦ (f x : EReal)) uHat := by
    simpa using (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hgψ_deriv).1 h0_sub
  exact ⟨uHat, ηHat, huHat_ball.trans hr_δ, hf_abs, hηHat_sub, hdist_η⟩

/-- Uniform fuzzy Fréchet approximation on a Fréchet-smooth renormable Banach space `X`: there
exists a constant `K ≥ 0` depending only on `X` such that every analytic `ε`-subgradient of a
locally lower semicontinuous `f : X → ℝ` is approximated within `K * ε + δ` in dual norm by an
exact Fréchet subgradient at a nearby point with nearby value. -/
theorem exists_constant_frechetSubdiff_approx_of_isFrechetSmoothSpace
    [CompleteSpace X] (hX : IsFrechetSmoothSpace X) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {f : X → ℝ} {u₀ : X} {r₀ ε δ : ℝ},
      0 < r₀ → (∀ x ∈ Metric.closedBall u₀ r₀, LowerSemicontinuousAt f x) →
      0 ≤ ε → ∀ {η : StrongDual ℝ X},
      η ∈ analyticEpsSubdiff ε (fun x ↦ (f x : EReal)) u₀ → 0 < δ →
      ∃ (uHat : X) (ηHat : StrongDual ℝ X),
        ‖uHat - u₀‖ < δ ∧ |f uHat - f u₀| < δ ∧
        ηHat ∈ frechetSubdiff (fun x ↦ (f x : EReal)) uHat ∧
        ‖ηHat - η‖ ≤ K * ε + δ := by
  obtain ⟨N, c₁, c₂, hc₁, hc₂, hEq, h0, hSmul, hAdd, _, hDiffSq⟩ := hX
  exact ⟨(19 * c₂) / (3 * c₁), by positivity, fun hr₀ hf hε η hη hδ ↦
    exists_frechetSubdiff_approx_of_mem_analyticEpsSubdiff hc₁ hc₂ hEq h0 hSmul hAdd hDiffSq
      hr₀ hf hε hη hδ⟩

private lemma exists_frechetSubdiff_strictAnti_tendsto_zero [CompleteSpace X]
    (hX : IsFrechetSmoothSpace X) {f : X → ℝ} {xBar : X}
    (hf_lsc : ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt f x) :
    ∃ (u : ℕ → X) (t : ℕ → ℝ) (η : ℕ → StrongDual ℝ X),
      (∀ n, 0 < t n) ∧ StrictAnti t ∧ Tendsto t atTop (𝓝 0) ∧
      Tendsto u atTop (𝓝 xBar) ∧ Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f xBar)) ∧
      (∀ n, η n ∈ frechetSubdiff (fun x ↦ (f x : EReal)) (u n)) ∧
      Tendsto (fun n ↦ ‖t n • η n‖) atTop (𝓝 0) := by
  obtain ⟨N, c₁, c₂, hc₁, hc₂, hEq, h0, hSmul, hAdd, _, hDiffSq⟩ := hX
  have hN_neg : ∀ x, N (-x) = N x := fun x ↦ by simpa [neg_one_smul] using hSmul (-1) x
  obtain ⟨R, hR, hR_lsc⟩ := Metric.eventually_nhds_iff.1 hf_lsc
  have hstep : ∀ n : ℕ, ∃ (u : X) (η : StrongDual ℝ X),
      ‖u - xBar‖ < 1 / (n + 1 : ℝ) ∧ |f u - f xBar| < 1 / (n + 1 : ℝ) ∧
      η ∈ frechetSubdiff (fun x ↦ (f x : EReal)) u := fun n ↦ by
    let δn : ℝ := 1 / (n + 1 : ℝ)
    have hδn : 0 < δn := by dsimp [δn]; positivity
    let ε₀ : ℝ := min (δn / 2) 1
    have hε₀ : 0 < ε₀ := lt_min (half_pos hδn) zero_lt_one
    obtain ⟨r₂, hr₂, hlsc_x⟩ := Metric.eventually_nhds_iff.1
      (hR_lsc (Metric.mem_ball_self hR) (f xBar - ε₀) (sub_lt_self _ hε₀))
    let r₁ : ℝ := min (R / 2) (min (δn / 2) (r₂ / 2))
    have hr₁_pos : 0 < r₁ := by positivity
    have hr₁_R : r₁ < R := (min_le_left _ _).trans_lt (half_lt_self hR)
    have hr₁_δ : r₁ < δn :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδn)
    have hr₁_r2 : r₁ < r₂ :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr₂)
    classical
    let Φ : X → EReal := fun y ↦
      if y ∈ Metric.closedBall xBar r₁ then (f y : EReal) else ⊤
    have hΦ_lsc : LowerSemicontinuous Φ := lsc_closedBall_add_cont (g := fun _ ↦ 0)
      Metric.isClosed_closedBall
      (fun y hy ↦ hR_lsc ((Metric.mem_closedBall.1 hy).trans_lt hr₁_R))
      continuous_const
      (fun y hy ↦ by
        dsimp [Φ]; rw [ite_eq_left_iff.2 (fun h ↦ False.elim (h hy)), add_zero])
      (fun y hy ↦ by dsimp [Φ]; exact ite_eq_right_iff.2 (fun h ↦ False.elim (hy h)))
    have hΦ_lb : ∀ y : X, ((f xBar - ε₀ : ℝ) : EReal) ≤ Φ y := fun y ↦ by
      by_cases hy : y ∈ Metric.closedBall xBar r₁
      · dsimp [Φ]; rw [ite_eq_left_iff.2 (fun h ↦ False.elim (h hy))]
        exact EReal.coe_le_coe_iff.2 (hlsc_x ((Metric.mem_closedBall.1 hy).trans_lt hr₁_r2)).le
      · dsimp [Φ]; rw [ite_eq_right_iff.2 (fun h ↦ False.elim (hy h))]; exact le_top
    have hΦ_min : ∀ y : X, Φ xBar ≤ Φ y + (ε₀ : EReal) := fun y ↦ by
      refine le_trans ?_ (add_le_add (hΦ_lb y) le_rfl)
      dsimp [Φ]
      rw [ite_eq_left_iff.2 (fun h ↦ False.elim (h (Metric.mem_closedBall_self hr₁_pos.le)))]
      exact (le_of_eq (congrArg Real.toEReal (by ring : f xBar = (f xBar - ε₀) + ε₀))).trans_eq
        (EReal.coe_add _ _)
    have hΦ_xBar : Φ xBar ≠ ⊤ := by
      dsimp [Φ]
      rw [ite_eq_left_iff.2 (fun h ↦ False.elim (h (Metric.mem_closedBall_self hr₁_pos.le)))]
      exact EReal.coe_ne_top _
    obtain ⟨uHat, ψ, gBP, hN_u, hψ_nn, hΦ_u, hmin_u, hψ_deriv, _⟩ :=
      exists_borwein_preiss_min hc₁ hc₂ hEq h0 hN_neg hAdd hDiffSq hΦ_lsc ⟨f xBar - ε₀, hΦ_lb⟩
        hε₀ (show 0 < c₁ * (r₁ / 2) by positivity) hΦ_xBar hΦ_min
    have hu_ball : ‖uHat - xBar‖ < r₁ := by
      have h1 : ‖uHat - xBar‖ ≤ r₁ / 2 := by
        have := (hEq (uHat - xBar)).1.trans hN_u
        exact le_of_mul_le_mul_left (by linarith) hc₁
      linarith
    have hu_cl : uHat ∈ Metric.closedBall xBar r₁ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hu_ball.le
    have hfu_le : f uHat ≤ f xBar := by
      have h1 := (le_add_of_nonneg_right (EReal.coe_nonneg.2 hψ_nn)).trans hΦ_u
      dsimp [Φ] at h1
      rw [ite_eq_left_iff.2 (fun h ↦ False.elim (h hu_cl)),
        ite_eq_left_iff.2 (fun h ↦ False.elim (h (Metric.mem_closedBall_self hr₁_pos.le))),
        EReal.coe_le_coe_iff] at h1
      exact h1
    have hfu_gt : f xBar - ε₀ < f uHat :=
      hlsc_x (by rw [dist_eq_norm]; exact hu_ball.trans hr₁_r2)
    have hfu_abs : |f uHat - f xBar| < δn := abs_lt.2
      ⟨by linarith [min_le_left (δn / 2) 1], by linarith⟩
    have h0_sub : (0 : StrongDual ℝ X) ∈
        frechetSubdiff (fun y ↦ (f y : EReal) + (ψ y : EReal)) uHat := by
      refine zero_mem_frechetSubdiff_of_isLocalMin (by simp [← EReal.coe_add])
        (by simp [← EReal.coe_add]) ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (by simpa [dist_eq_norm] using hu_ball : uHat ∈ Metric.ball xBar r₁)] with y hy
      have hmin := hmin_u y
      have hy_cl : y ∈ Metric.closedBall xBar r₁ := Metric.ball_subset_closedBall hy
      dsimp [Φ] at hmin
      rw [ite_eq_left_iff.2 (fun h ↦ False.elim (h hu_cl)),
        ite_eq_left_iff.2 (fun h ↦ False.elim (h hy_cl)),
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
      simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
      exact hmin
    have hneg_sub : -gBP ∈ frechetSubdiff (fun x ↦ (f x : EReal)) uHat := by
      simpa using (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hψ_deriv).1 h0_sub
    exact ⟨uHat, -gBP, hu_ball.trans hr₁_δ, hfu_abs, hneg_sub⟩
  choose u η hu_dist hfu_dist hη_mem using hstep
  let t : ℕ → ℝ := Nat.rec (1 / (‖η 0‖ + 1)) fun k tk ↦
    min (tk / 2) (1 / ((k + 2 : ℝ) * (‖η (k + 1)‖ + 1)))
  have ht_pos : ∀ n, 0 < t n := fun n ↦ by
    induction n with
    | zero => dsimp [t]; positivity
    | succ k ih => exact lt_min (half_pos ih) (by positivity)
  have ht_anti : StrictAnti t := strictAnti_nat_of_succ_lt fun k ↦
    (min_le_left _ _).trans_lt (half_lt_self (ht_pos k))
  have ht_cap : ∀ n, t n * (‖η n‖ + 1) ≤ 1 / (n + 1 : ℝ) := fun n ↦ by
    cases n with
    | zero =>
      dsimp [t]; rw [div_mul_cancel₀ _ (by positivity), Nat.cast_zero, zero_add, div_one]
    | succ k =>
      have hle : t (k + 1) ≤ 1 / ((k + 2 : ℝ) * (‖η (k + 1)‖ + 1)) := min_le_right _ _
      refine (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq ?_
      have hne1 : ‖η (k + 1)‖ + 1 ≠ 0 := by positivity
      have hne2 : (k : ℝ) + 2 ≠ 0 := by positivity
      push_cast; field_simp [hne1, hne2]; ring
  have hinv0 : Tendsto (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ht_zero : Tendsto t atTop (𝓝 0) := squeeze_zero (fun n ↦ (ht_pos n).le)
    (fun n ↦ (le_mul_of_one_le_right (ht_pos n).le
      (by linarith [norm_nonneg (η n)])).trans (ht_cap n)) hinv0
  have htη_zero : Tendsto (fun n ↦ ‖t n • η n‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [norm_smul, Real.norm_of_nonneg (ht_pos n).le]
      exact (mul_le_mul_of_nonneg_left (by linarith) (ht_pos n).le).trans (ht_cap n)) hinv0
  have hu_lim : Tendsto u atTop (𝓝 xBar) :=
    tendsto_iff_norm_sub_tendsto_zero.2 <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hu_dist n).le) hinv0
  have hfu_lim : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f xBar)) :=
    (tendsto_iff_norm_sub_tendsto_zero.2 <|
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ by simpa [Real.norm_eq_abs] using (hfu_dist n).le) hinv0)
  exact ⟨u, t, η, ht_pos, ht_anti, ht_zero, hu_lim, hfu_lim, hη_mem, htη_zero⟩

/-- On any complete Fréchet-smooth renormable Banach space `X`, if `f : X → ℝ` is locally lower
semicontinuous on a neighborhood of `xBar`, then `0 ∈ singularSubdiffReal f xBar`. -/
theorem zero_mem_singularSubdiffReal_of_isFrechetSmoothSpace [CompleteSpace X]
    (hX : IsFrechetSmoothSpace X) {f : X → ℝ} {xBar : X}
    (hf_lsc : ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt f x) :
    (0 : StrongDual ℝ X) ∈ singularSubdiffReal f xBar := by
  obtain ⟨u, t, η, ht_pos, _, ht0, hu, hfu, hη, htη⟩ :=
    exists_frechetSubdiff_strictAnti_tendsto_zero hX hf_lsc
  refine mem_singularSubdiffReal_iff.2 ⟨u, fun _ ↦ 0, t, η, fun _ ↦ le_rfl,
    fun n ↦ (ht_pos n).le, tendsto_const_nhds, ht0, hu, hfu,
    fun n ↦ by rw [analyticEpsSubdiff_zero_eq_frechetSubdiff]; exact hη n, ?_⟩
  rw [WeakDual.tendsto_iff_forall_eval_tendsto]; intro v
  exact squeeze_zero_norm (fun n ↦ ((t n • η n).le_opNorm v))
    (by simpa using htη.mul_const ‖v‖)

/-- Exact Fréchet sequential characterization of the weak-$*$ Mordukhovich subdifferential on a
complete Fréchet-smooth renormable Banach space: for locally lower semicontinuous `f : X → ℝ`,
`ξ ∈ mordukhovichSubdiffReal f xBar` if and only if `ξ` is a weak-$*$ sequential limit of exact
Fréchet subgradients (`ε_n = 0`). -/
theorem mem_mordukhovichSubdiffReal_iff_exists_frechetSubdiff [CompleteSpace X]
    (hX : IsFrechetSmoothSpace X) {f : X → ℝ} {xBar : X}
    (hf_lsc : ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt f x) {ξ : StrongDual ℝ X} :
    ξ ∈ mordukhovichSubdiffReal f xBar ↔
      ∃ (u : ℕ → X) (η : ℕ → StrongDual ℝ X),
        Tendsto u atTop (𝓝 xBar) ∧
        Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f xBar)) ∧
        (∀ n, η n ∈ frechetSubdiff (fun x ↦ (f x : EReal)) (u n)) ∧
        Tendsto (fun n ↦ WeakDual.toStrongDual.symm (η n)) atTop
          (𝓝 (WeakDual.toStrongDual.symm ξ)) := by
  refine ⟨fun hξ ↦ ?_, fun ⟨u, η, hu, hfu, hη, hweak⟩ ↦
    mem_mordukhovichSubdiffReal_iff.2 ⟨u, fun _ ↦ 0, η, fun _ ↦ le_rfl, tendsto_const_nhds,
      hu, hfu, fun n ↦ by rw [analyticEpsSubdiff_zero_eq_frechetSubdiff]; exact hη n, hweak⟩⟩
  obtain ⟨u, ε, η, hε_nn, hε0, hu, hfu, hη, hweak⟩ := mem_mordukhovichSubdiffReal_iff.1 hξ
  obtain ⟨K, hK_nn, happrox⟩ := exists_constant_frechetSubdiff_approx_of_isFrechetSmoothSpace hX
  obtain ⟨R, hR, hR_lsc⟩ := Metric.eventually_nhds_iff.1 hf_lsc
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hu.eventually (Metric.ball_mem_nhds xBar (half_pos hR)))
  have hstep : ∀ k : ℕ, ∃ (uHat : X) (ηHat : StrongDual ℝ X),
      ‖uHat - u (k + N₀)‖ < 1 / (k + 1 : ℝ) ∧
      |f uHat - f (u (k + N₀))| < 1 / (k + 1 : ℝ) ∧
      ηHat ∈ frechetSubdiff (fun x ↦ (f x : EReal)) uHat ∧
      ‖ηHat - η (k + N₀)‖ ≤ K * ε (k + N₀) + 1 / (k + 1 : ℝ) := fun k ↦ by
    have hu_ball : dist (u (k + N₀)) xBar < R / 2 := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
    refine happrox (r₀ := R / 2) (half_pos hR) (fun y hy ↦ hR_lsc ?_)
      (hε_nn _) (hη _) (by positivity)
    exact (dist_triangle y (u (k + N₀)) xBar).trans_lt (by linarith [Metric.mem_closedBall.1 hy])
  choose uHat ηHat hu_d hfu_d hηHat hη_d using hstep
  have hinv0 : Tendsto (fun k : ℕ ↦ 1 / (k + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hu_sh : Tendsto (fun k ↦ u (k + N₀)) atTop (𝓝 xBar) := hu.comp (tendsto_add_atTop_nat N₀)
  have hfu_sh : Tendsto (fun k ↦ f (u (k + N₀))) atTop (𝓝 (f xBar)) :=
    hfu.comp (tendsto_add_atTop_nat N₀)
  have hε_sh : Tendsto (fun k ↦ ε (k + N₀)) atTop (𝓝 0) := hε0.comp (tendsto_add_atTop_nat N₀)
  have hweak_sh := hweak.comp (tendsto_add_atTop_nat N₀)
  have huHat_lim : Tendsto uHat atTop (𝓝 xBar) := by
    have hd0 : Tendsto (fun k ↦ uHat k - u (k + N₀)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 <|
        squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hu_d k).le) hinv0
    simpa using hd0.add hu_sh
  have hfuHat_lim : Tendsto (fun k ↦ f (uHat k)) atTop (𝓝 (f xBar)) := by
    have hd0 : Tendsto (fun k ↦ f (uHat k) - f (u (k + N₀))) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 <|
        squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun k ↦ by simpa [Real.norm_eq_abs] using (hfu_d k).le) hinv0
    simpa using hd0.add hfu_sh
  have hdiff_norm : Tendsto (fun k ↦ ‖ηHat k - η (k + N₀)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hη_d
      (by simpa using (hε_sh.const_mul K).add hinv0)
  refine ⟨uHat, ηHat, huHat_lim, hfuHat_lim, hηHat, ?_⟩
  rw [WeakDual.tendsto_iff_forall_eval_tendsto] at hweak_sh ⊢
  intro v
  have hv0 : Tendsto (fun k ↦ (ηHat k - η (k + N₀)) v) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k ↦ (ηHat k - η (k + N₀)).le_opNorm v)
      (by simpa using hdiff_norm.mul_const ‖v‖)
  have heq : (fun k ↦ WeakDual.toStrongDual.symm (ηHat k) v) =
      fun k ↦ (ηHat k - η (k + N₀)) v + WeakDual.toStrongDual.symm (η (k + N₀)) v :=
    funext fun k ↦ by change (ηHat k) v = (ηHat k v - η (k + N₀) v) + η (k + N₀) v; ring
  rw [heq]
  simpa using hv0.add (hweak_sh v)

/-- Strengthened Fréchet sequential characterization of the singular subdifferential with strictly
decreasing positive multipliers `StrictAnti t`. -/
theorem mem_singularSubdiffReal_iff_exists_frechetSubdiff_strictAnti [CompleteSpace X]
    (hX : IsFrechetSmoothSpace X) {f : X → ℝ} {xBar : X}
    (hf_lsc : ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt f x) {ξ : StrongDual ℝ X} :
    ξ ∈ singularSubdiffReal f xBar ↔
      ∃ (u : ℕ → X) (t : ℕ → ℝ) (η : ℕ → StrongDual ℝ X),
        (∀ n, 0 < t n) ∧ StrictAnti t ∧ Tendsto t atTop (𝓝 0) ∧
        Tendsto u atTop (𝓝 xBar) ∧
        Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f xBar)) ∧
        (∀ n, η n ∈ frechetSubdiff (fun x ↦ (f x : EReal)) (u n)) ∧
        Tendsto (fun n ↦ WeakDual.toStrongDual.symm (t n • η n)) atTop
          (𝓝 (WeakDual.toStrongDual.symm ξ)) := by
  refine ⟨fun hξ ↦ ?_, fun ⟨u, t, η, ht_pos, _, ht0, hu, hfu, hη, hweak⟩ ↦
    mem_singularSubdiffReal_iff.2 ⟨u, fun _ ↦ 0, t, η, fun _ ↦ le_rfl, fun n ↦ (ht_pos n).le,
      tendsto_const_nhds, ht0, hu, hfu,
      fun n ↦ by rw [analyticEpsSubdiff_zero_eq_frechetSubdiff]; exact hη n, hweak⟩⟩
  obtain ⟨u, ε, lam, η, hε_nn, hlam_nn, hε0, hlam0, hu, hfu, hη, hweak⟩ :=
    mem_singularSubdiffReal_iff.1 hξ
  by_cases hpos_ev : ∀ᶠ n in atTop, 0 < lam n
  · obtain ⟨K, hK_nn, happrox⟩ := exists_constant_frechetSubdiff_approx_of_isFrechetSmoothSpace hX
    obtain ⟨R, hR, hR_lsc⟩ := Metric.eventually_nhds_iff.1 hf_lsc
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
      (hpos_ev.and (hu.eventually (Metric.ball_mem_nhds xBar (half_pos hR))))
    have hnext : ∀ m ≥ N₀, ∃ m' > m, lam m' < lam m := fun m hm ↦ by
      have hm_pos : 0 < lam m := (hN₀ m hm).1
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hlam0.eventually (Iio_mem_nhds hm_pos))
      exact ⟨max (m + 1) N₁, (Nat.lt_succ_self m).trans_le (le_max_left _ _),
        hN₁ _ (le_max_right _ _)⟩
    let φ_st : ℕ → { m : ℕ // N₀ ≤ m } := Nat.rec ⟨N₀, le_rfl⟩ fun _ prev ↦
      let h := hnext prev.val prev.property
      ⟨h.choose, prev.property.trans (le_of_lt h.choose_spec.1)⟩
    let φ : ℕ → ℕ := fun k ↦ (φ_st k).val
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
      (hnext (φ_st k).val (φ_st k).property).choose_spec.1
    have ht_anti : StrictAnti (fun k ↦ lam (φ k)) := strictAnti_nat_of_succ_lt fun k ↦
      (hnext (φ_st k).val (φ_st k).property).choose_spec.2
    have ht_pos : ∀ k, 0 < lam (φ k) := fun k ↦ (hN₀ (φ k) (φ_st k).property).1
    have hstep : ∀ k : ℕ, ∃ (uHat : X) (ηHat : StrongDual ℝ X),
        ‖uHat - u (φ k)‖ < 1 / (k + 1 : ℝ) ∧
        |f uHat - f (u (φ k))| < 1 / (k + 1 : ℝ) ∧
        ηHat ∈ frechetSubdiff (fun x ↦ (f x : EReal)) uHat ∧
        ‖ηHat - η (φ k)‖ ≤ K * ε (φ k) + 1 / (k + 1 : ℝ) := fun k ↦ by
      have hu_ball : dist (u (φ k)) xBar < R / 2 := (hN₀ (φ k) (φ_st k).property).2
      refine happrox (r₀ := R / 2) (half_pos hR) (fun y hy ↦ hR_lsc ?_)
        (hε_nn _) (hη _) (by positivity)
      exact (dist_triangle y (u (φ k)) xBar).trans_lt (by linarith [Metric.mem_closedBall.1 hy])
    choose uHat ηHat hu_d hfu_d hηHat hη_d using hstep
    have hinv0 : Tendsto (fun k : ℕ ↦ 1 / (k + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have huHat_lim : Tendsto uHat atTop (𝓝 xBar) := by
      have hd0 : Tendsto (fun k ↦ uHat k - u (φ k)) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.2 <|
          squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hu_d k).le) hinv0
      simpa using hd0.add (hu.comp hφ_mono.tendsto_atTop)
    have hfuHat_lim : Tendsto (fun k ↦ f (uHat k)) atTop (𝓝 (f xBar)) := by
      have hd0 : Tendsto (fun k ↦ f (uHat k) - f (u (φ k))) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.2 <|
          squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun k ↦ by simpa [Real.norm_eq_abs] using (hfu_d k).le) hinv0
      simpa using hd0.add (hfu.comp hφ_mono.tendsto_atTop)
    have ht_lim : Tendsto (fun k ↦ lam (φ k)) atTop (𝓝 0) := hlam0.comp hφ_mono.tendsto_atTop
    have hdiff_norm : Tendsto (fun k ↦ ‖lam (φ k) • ηHat k - lam (φ k) • η (φ k)‖)
        atTop (𝓝 0) := by
      have herr : Tendsto (fun k ↦ lam (φ k) * (K * ε (φ k) + 1 / (k + 1 : ℝ))) atTop (𝓝 0) := by
        simpa using ht_lim.mul (((hε0.comp hφ_mono.tendsto_atTop).const_mul K).add hinv0)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) herr
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (ht_pos k).le]
      exact mul_le_mul_of_nonneg_left (hη_d k) (ht_pos k).le
    have hweak_sub := hweak.comp hφ_mono.tendsto_atTop
    refine ⟨uHat, fun k ↦ lam (φ k), ηHat, ht_pos, ht_anti, ht_lim, huHat_lim, hfuHat_lim,
      hηHat, ?_⟩
    rw [WeakDual.tendsto_iff_forall_eval_tendsto] at hweak_sub ⊢
    intro v
    have hv0 : Tendsto (fun k ↦ (lam (φ k) • ηHat k - lam (φ k) • η (φ k)) v) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k ↦ (lam (φ k) • ηHat k - lam (φ k) • η (φ k)).le_opNorm v)
        (by simpa using hdiff_norm.mul_const ‖v‖)
    have heq : (fun k ↦ WeakDual.toStrongDual.symm (lam (φ k) • ηHat k) v) =
        fun k ↦ (lam (φ k) • ηHat k - lam (φ k) • η (φ k)) v +
          WeakDual.toStrongDual.symm (lam (φ k) • η (φ k)) v :=
      funext fun k ↦ by
        change lam (φ k) * (ηHat k) v =
          (lam (φ k) * (ηHat k) v - lam (φ k) * (η (φ k)) v) + lam (φ k) * (η (φ k)) v
        ring
    rw [heq]
    simpa using hv0.add (hweak_sub v)
  · have hzero_inf : {n : ℕ | lam n = 0}.Infinite := by
      rw [Set.infinite_iff_exists_gt]; intro m
      rw [eventually_atTop] at hpos_ev; push Not at hpos_ev
      obtain ⟨n, hn, hle⟩ := hpos_ev (m + 1)
      exact ⟨n, le_antisymm hle (hlam_nn n), Nat.lt_of_succ_le hn⟩
    let φ : ℕ → ℕ := Nat.rec hzero_inf.nonempty.some fun _ prev ↦
      (hzero_inf.exists_gt prev).choose
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
      (hzero_inf.exists_gt (φ k)).choose_spec.2
    have hφ_zero : ∀ k, lam (φ k) = 0 := fun k ↦ by
      cases k with
      | zero => exact hzero_inf.nonempty.some_mem
      | succ k => exact (hzero_inf.exists_gt (φ k)).choose_spec.1
    have hξ0 : ξ = 0 := by
      have hw1 := hweak.comp hφ_mono.tendsto_atTop
      have hw0 : Tendsto (fun k ↦ WeakDual.toStrongDual.symm (lam (φ k) • η (φ k)))
          atTop (𝓝 0) := by simp [hφ_zero]
      exact WeakDual.toStrongDual.symm.injective (tendsto_nhds_unique hw1 hw0)
    subst hξ0
    obtain ⟨u', t', η', ht'_pos, ht'_anti, ht'0, hu', hfu', hη', ht'η'⟩ :=
      exists_frechetSubdiff_strictAnti_tendsto_zero hX hf_lsc
    refine ⟨u', t', η', ht'_pos, ht'_anti, ht'0, hu', hfu', hη', ?_⟩
    rw [map_zero, WeakDual.tendsto_iff_forall_eval_tendsto]; intro v
    exact squeeze_zero_norm (fun k ↦ (t' k • η' k).le_opNorm v)
      (by simpa using ht'η'.mul_const ‖v‖)

/-- Exact Fréchet sequential characterization of the singular subdifferential with positive
antitone multipliers `Antitone t`. -/
theorem mem_singularSubdiffReal_iff_exists_frechetSubdiff [CompleteSpace X]
    (hX : IsFrechetSmoothSpace X) {f : X → ℝ} {xBar : X}
    (hf_lsc : ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt f x) {ξ : StrongDual ℝ X} :
    ξ ∈ singularSubdiffReal f xBar ↔
      ∃ (u : ℕ → X) (t : ℕ → ℝ) (η : ℕ → StrongDual ℝ X),
        (∀ n, 0 < t n) ∧ Antitone t ∧ Tendsto t atTop (𝓝 0) ∧
        Tendsto u atTop (𝓝 xBar) ∧
        Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f xBar)) ∧
        (∀ n, η n ∈ frechetSubdiff (fun x ↦ (f x : EReal)) (u n)) ∧
        Tendsto (fun n ↦ WeakDual.toStrongDual.symm (t n • η n)) atTop
          (𝓝 (WeakDual.toStrongDual.symm ξ)) := by
  refine ⟨fun hξ ↦ ?_, fun ⟨u, t, η, ht_pos, _, ht0, hu, hfu, hη, hweak⟩ ↦
    mem_singularSubdiffReal_iff.2 ⟨u, fun _ ↦ 0, t, η, fun _ ↦ le_rfl, fun n ↦ (ht_pos n).le,
      tendsto_const_nhds, ht0, hu, hfu,
      fun n ↦ by rw [analyticEpsSubdiff_zero_eq_frechetSubdiff]; exact hη n, hweak⟩⟩
  obtain ⟨u, t, η, ht_pos, ht_anti, ht0, hu, hfu, hη, hweak⟩ :=
    (mem_singularSubdiffReal_iff_exists_frechetSubdiff_strictAnti hX hf_lsc).1 hξ
  exact ⟨u, t, η, ht_pos, ht_anti.antitone, ht0, hu, hfu, hη, hweak⟩

end FrechetSequentialSubdiff

/-! ### Mordukhovich's Lipschitz Criterion on Fréchet-Smooth Asplund Spaces -/

section MordukhovichLipschitzCriterion

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma frechetSNEC_of_isSNECAtReal {f : X → ℝ} {xBar : X} (hSNEC : IsSNECAtReal f xBar) :
    ∀ (u : ℕ → X) (t : ℕ → ℝ) (η : ℕ → StrongDual ℝ X),
      (∀ n, 0 < t n) → Antitone t → Tendsto t atTop (𝓝 0) →
      Tendsto u atTop (𝓝 xBar) → Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f xBar)) →
      (∀ n, η n ∈ frechetSubdiff (fun x ↦ (f x : EReal)) (u n)) →
      Tendsto (fun n ↦ WeakDual.toStrongDual.symm (t n • η n)) atTop (𝓝 0) →
      Tendsto (fun n ↦ ‖t n • η n‖) atTop (𝓝 0) := by
  intro u t η ht_pos _ ht0 hu hfu hη hweak
  let ζ : ℕ → StrongDual ℝ (X × ℝ) := fun n ↦ t n • epigraphLinear (η n)
  have hζ_mem : ∀ n, ζ n ∈ epsNormalSet 0 (epigraphSet (fun x ↦ (f x : EReal)))
      (u n, f (u n)) := fun n ↦ by
    have h0 : epigraphLinear (η n) ∈ epsNormalSet 0 (epigraphSet (fun x ↦ (f x : EReal)))
        (u n, f (u n)) := by
      rw [epsNormalSet_zero_eq_frechetNormalCone]
      exact (mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone
        (f := fun x ↦ (f x : EReal)) (r := f (u n)) rfl).1 (hη n)
    simpa [ζ, mul_zero] using smul_mem_epsNormalSet (ht_pos n).le h0
  have hζ_weak : Tendsto (fun n ↦ WeakDual.toStrongDual.symm (ζ n)) atTop (𝓝 0) := by
    rw [WeakDual.tendsto_iff_forall_eval_tendsto] at hweak ⊢
    intro p
    have heq : (fun n ↦ WeakDual.toStrongDual.symm (ζ n) p) =
        fun n ↦ (t n • η n) p.1 - t n * p.2 :=
      funext fun n ↦ by simp [ζ, epigraphLinear_apply, mul_sub]
    rw [heq]
    have hweak1 : Tendsto (fun n ↦ (t n • η n) p.1) atTop (𝓝 0) := by
      have hw := hweak p.1
      change Tendsto (fun n ↦ (t n • η n) p.1) atTop (𝓝 0) at hw
      exact hw
    simpa using hweak1.sub (ht0.mul_const p.2)
  have hζ_norm := (isSNECAtReal_iff.1 hSNEC).2 (fun n ↦ (u n, f (u n))) (fun _ ↦ 0) ζ
    (fun _ ↦ le_rfl) tendsto_const_nhds (fun _ ↦ by simp) (hu.prodMk_nhds hfu) hζ_mem hζ_weak
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hζ_norm
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (ζ n)) fun v ↦ ?_
  simpa [ζ, epigraphLinear_apply, Prod.norm_def] using (ζ n).le_opNorm (v, (0 : ℝ))

private lemma exists_local_bound_frechetSubdiff
    (hAsp : IsAsplundSpace X) {f : X → ℝ} {xBar : X}
    (hsing : singularSubdiffReal f xBar = {0})
    (hsnec : ∀ (u : ℕ → X) (t : ℕ → ℝ) (η : ℕ → StrongDual ℝ X),
      (∀ n, 0 < t n) → Antitone t → Tendsto t atTop (𝓝 0) →
      Tendsto u atTop (𝓝 xBar) → Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f xBar)) →
      (∀ n, η n ∈ frechetSubdiff (fun x ↦ (f x : EReal)) (u n)) →
      Tendsto (fun n ↦ WeakDual.toStrongDual.symm (t n • η n)) atTop (𝓝 0) →
      Tendsto (fun n ↦ ‖t n • η n‖) atTop (𝓝 0)) :
    ∃ δ₀ > (0 : ℝ), ∃ L > (0 : ℝ), ∀ u : X,
      ‖u - xBar‖ < δ₀ → |f u - f xBar| < δ₀ →
      ∀ η ∈ frechetSubdiff (fun x ↦ (f x : EReal)) u, ‖η‖ ≤ L := by
  by_contra hnot
  have hseq : ∀ n : ℕ, ∃ (u : X) (η : StrongDual ℝ X),
      ‖u - xBar‖ < 1 / (n + 1 : ℝ) ∧ |f u - f xBar| < 1 / (n + 1 : ℝ) ∧
      η ∈ frechetSubdiff (fun x ↦ (f x : EReal)) u ∧ (n : ℝ) + 1 < ‖η‖ := fun n ↦ by
    by_contra hall; push Not at hall
    exact hnot ⟨1 / (n + 1 : ℝ), by positivity, (n : ℝ) + 1, by positivity,
      fun u hu hfu η hη ↦ hall u η hu hfu hη⟩
  choose u η hu_d hfu_d hη_mem hη_gt using hseq
  have hη_pos : ∀ n, 0 < ‖η n‖ := fun n ↦ lt_trans (by positivity) (hη_gt n)
  let t₀ : ℕ → ℝ := fun n ↦ 1 / ‖η n‖
  have ht₀_pos : ∀ n, 0 < t₀ n := fun n ↦ one_div_pos.2 (hη_pos n)
  have hinv0 : Tendsto (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ht₀_zero : Tendsto t₀ atTop (𝓝 0) := squeeze_zero (fun n ↦ (ht₀_pos n).le)
    (fun n ↦ one_div_le_one_div_of_le (by positivity) (hη_gt n).le) hinv0
  have hnext : ∀ m : ℕ, ∃ m' > m, t₀ m' < t₀ m := fun m ↦ by
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (ht₀_zero.eventually (Iio_mem_nhds (ht₀_pos m)))
    exact ⟨max (m + 1) N₁, (Nat.lt_succ_self m).trans_le (le_max_left _ _),
      hN₁ _ (le_max_right _ _)⟩
  let φ₁ : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ (hnext prev).choose
  have hφ₁_mono : StrictMono φ₁ := strictMono_nat_of_lt_succ fun k ↦
    (hnext (φ₁ k)).choose_spec.1
  have ht₁_anti : StrictAnti (fun k ↦ t₀ (φ₁ k)) := strictAnti_nat_of_succ_lt fun k ↦
    (hnext (φ₁ k)).choose_spec.2
  have hunit : ∀ k, ‖t₀ (φ₁ k) • η (φ₁ k)‖ = 1 := fun k ↦ by
    dsimp [t₀]; rw [norm_smul, Real.norm_of_nonneg (ht₀_pos _).le,
      one_div_mul_cancel (hη_pos _).ne']
  obtain ⟨φ₂, ξ, hφ₂_mono, hweak⟩ := exists_subseq_tendsto_weakDual_of_isAsplundSpace hAsp
    ⟨1, fun k ↦ (hunit k).le⟩
  let ψ : ℕ → ℕ := fun j ↦ φ₁ (φ₂ j)
  have hψ_mono : StrictMono ψ := hφ₁_mono.comp hφ₂_mono
  have hu_lim : Tendsto (fun j ↦ u (ψ j)) atTop (𝓝 xBar) :=
    (tendsto_iff_norm_sub_tendsto_zero.2 <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hu_d n).le) hinv0).comp
      hψ_mono.tendsto_atTop
  have hfu_lim : Tendsto (fun j ↦ f (u (ψ j))) atTop (𝓝 (f xBar)) := by
    have hfu0 : Tendsto (fun n ↦ f (u n) - f xBar) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 <|
        squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ by simpa [Real.norm_eq_abs] using (hfu_d n).le) hinv0
    have hfu_all : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f xBar)) := by
      simpa using hfu0.add_const (f xBar)
    exact hfu_all.comp hψ_mono.tendsto_atTop
  have ht_lim : Tendsto (fun j ↦ t₀ (ψ j)) atTop (𝓝 0) := ht₀_zero.comp hψ_mono.tendsto_atTop
  have hξ_mem : ξ ∈ singularSubdiffReal f xBar := mem_singularSubdiffReal_iff.2
    ⟨fun j ↦ u (ψ j), fun _ ↦ 0, fun j ↦ t₀ (ψ j), fun j ↦ η (ψ j), fun _ ↦ le_rfl,
      fun j ↦ (ht₀_pos (ψ j)).le, tendsto_const_nhds, ht_lim, hu_lim, hfu_lim,
      fun j ↦ by rw [analyticEpsSubdiff_zero_eq_frechetSubdiff]; exact hη_mem (ψ j), hweak⟩
  have hξ0 : ξ = 0 := by rwa [hsing, mem_singleton_iff] at hξ_mem
  rw [hξ0, map_zero] at hweak
  have hnorm0 := hsnec (fun j ↦ u (ψ j)) (fun j ↦ t₀ (ψ j)) (fun j ↦ η (ψ j))
    (fun j ↦ ht₀_pos (ψ j)) (ht₁_anti.comp_strictMono hφ₂_mono).antitone ht_lim hu_lim hfu_lim
    (fun j ↦ hη_mem (ψ j)) hweak
  have hnorm1 : Tendsto (fun j ↦ ‖t₀ (ψ j) • η (ψ j)‖) atTop (𝓝 1) := by
    simp [ψ, hunit]
  linarith [tendsto_nhds_unique hnorm0 hnorm1]

private lemma exists_ereal_approx_min_aux {Y : Type*} {F : Y → EReal} {m : ℝ}
    (hF_bdd : ∀ y, (m : EReal) ≤ F y) {x₀ : Y} (hx₀_top : F x₀ ≠ ⊤) {η : ℝ} (hη : 0 < η) :
    ∃ x : Y, F x ≤ F x₀ ∧ ∀ y : Y, F x ≤ F y + (η : EReal) := by
  let infF : EReal := ⨅ y : Y, F y
  have hbot : infF ≠ ⊥ := ne_of_gt <| (EReal.bot_lt_coe m).trans_le (le_iInf hF_bdd)
  have htop : infF ≠ ⊤ := ne_of_lt <| (iInf_le F x₀).trans_lt (lt_top_iff_ne_top.mpr hx₀_top)
  by_cases hx : F x₀ ≤ infF + (η : EReal)
  · exact ⟨x₀, le_rfl, fun y ↦ hx.trans (add_le_add (iInf_le F y) le_rfl)⟩
  · push Not at hx
    have hlt : infF < infF + (η : EReal) := by
      rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith
    obtain ⟨x, hFx⟩ : ∃ x : Y, F x < infF + (η : EReal) := by
      by_contra hall; push Not at hall; exact hlt.not_ge (le_iInf hall)
    exact ⟨x, (hFx.trans hx).le, fun y ↦ hFx.le.trans (add_le_add (iInf_le F y) le_rfl)⟩

private lemma isLocallyLipschitzAt_of_singularSubdiffReal_eq_zero_and_frechetSNEC
    [CompleteSpace X] (hAsp : IsAsplundSpace X) (hSmooth : IsFrechetSmoothSpace X)
    {f : X → ℝ} {xBar : X} (hf_lsc : ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt f x)
    (hsing : singularSubdiffReal f xBar = {0})
    (hsnec : ∀ (u : ℕ → X) (t : ℕ → ℝ) (η : ℕ → StrongDual ℝ X),
      (∀ n, 0 < t n) → Antitone t → Tendsto t atTop (𝓝 0) →
      Tendsto u atTop (𝓝 xBar) → Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f xBar)) →
      (∀ n, η n ∈ frechetSubdiff (fun x ↦ (f x : EReal)) (u n)) →
      Tendsto (fun n ↦ WeakDual.toStrongDual.symm (t n • η n)) atTop (𝓝 0) →
      Tendsto (fun n ↦ ‖t n • η n‖) atTop (𝓝 0)) :
    IsLocallyLipschitzAt f xBar := by
  obtain ⟨N, c₁, c₂, hc₁, hc₂, hEq, h0, hSmul, hAdd, hDiff, hDiffSq⟩ := hSmooth
  have hN_neg : ∀ x, N (-x) = N x := fun x ↦ by simpa [neg_one_smul] using hSmul (-1) x
  have hN_cont := continuous_of_gauge_equiv hc₂ (fun x ↦ (hEq x).2) hSmul hAdd
  obtain ⟨δ₀, hδ₀, L, hL, hL_bd⟩ := exists_local_bound_frechetSubdiff hAsp hsing hsnec
  obtain ⟨R₁, hR₁, hR₁_lsc⟩ := Metric.eventually_nhds_iff.1 hf_lsc
  obtain ⟨R₂, hR₂, hR₂_lb⟩ := Metric.eventually_nhds_iff.1
    (hR₁_lsc (Metric.mem_ball_self hR₁) (f xBar - δ₀ / 8) (by linarith))
  let r₀ : ℝ := min (δ₀ / 2) (min (R₁ / 2) (R₂ / 2))
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_δ0 : r₀ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  have hr₀_R1 : r₀ < R₁ :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hR₁)
  have hr₀_R2 : r₀ < R₂ :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hR₂)
  let μ₀ : ℝ := max (2 * (L + 1) / c₁) (4 * δ₀ / (c₁ * r₀))
  have hμ₀_pos : 0 < μ₀ := by positivity
  let M : ℝ := μ₀ * c₂
  have hM_pos : 0 < M := mul_pos hμ₀_pos hc₂
  let r₁ : ℝ := min (r₀ / 8) (δ₀ / (16 * M))
  have hr₁_pos : 0 < r₁ := by positivity
  have hslope_bd : ∀ {z b : X}, z ∈ Metric.ball xBar r₁ → b ∈ Metric.ball xBar r₁ →
      |f z - f xBar| < δ₀ / 4 → f b - f z ≤ M * ‖b - z‖ := by
    intro z b hz hb hfz
    by_contra hgt; push Not at hgt
    have hbz_norm : ‖b - z‖ < 2 * r₁ := by
      have h1 : ‖b - xBar‖ < r₁ := by simpa [dist_eq_norm] using hb
      have h2 : ‖z - xBar‖ < r₁ := by simpa [dist_eq_norm] using hz
      calc ‖b - z‖ = ‖(b - xBar) - (z - xBar)‖ := by abel_nf
        _ ≤ ‖b - xBar‖ + ‖z - xBar‖ := norm_sub_le _ _
        _ < r₁ + r₁ := add_lt_add h1 h2
        _ = 2 * r₁ := by ring
    have hμN_lt : μ₀ * N (b - z) < δ₀ / 8 := by
      have h1 : μ₀ * N (b - z) ≤ M * ‖b - z‖ := by
        dsimp [M]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hEq _).2 hμ₀_pos.le
      have h2 : M * ‖b - z‖ < M * (2 * r₁) := mul_lt_mul_of_pos_left hbz_norm hM_pos
      have h3 : r₁ ≤ δ₀ / (16 * M) := min_le_right _ _
      have h4 : M * (2 * r₁) ≤ δ₀ / 8 := by
        have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * M by positivity)
        linarith [show 2 * M * (δ₀ / (16 * M)) = δ₀ / 8 by field_simp [hM_pos.ne']; ring]
      linarith
    classical
    let Φ : X → EReal := fun x ↦
      if x ∈ Metric.closedBall xBar r₀ then ((f x - f z + μ₀ * N (x - b) : ℝ) : EReal) else ⊤
    have hcont_g : Continuous (fun x ↦ -f z + μ₀ * N (x - b)) :=
      continuous_const.add
        (continuous_const.mul (hN_cont.comp (continuous_id.sub continuous_const)))
    have hΦ_lsc : LowerSemicontinuous Φ := lsc_closedBall_add_cont
      (g := fun x ↦ -f z + μ₀ * N (x - b)) Metric.isClosed_closedBall
      (fun x hx ↦ hR₁_lsc ((Metric.mem_closedBall.1 hx).trans_lt hr₀_R1)) hcont_g
      (fun x hx ↦ by
        dsimp [Φ]; rw [ite_eq_left_iff.2 (fun h ↦ False.elim (h hx))]
        exact congrArg Real.toEReal (by ring))
      (fun x hx ↦ by dsimp [Φ]; exact ite_eq_right_iff.2 (fun h ↦ False.elim (hx h)))
    have hΦ_lb : ∀ x : X, ((-δ₀ / 2 : ℝ) : EReal) ≤ Φ x := fun x ↦ by
      by_cases hx : x ∈ Metric.closedBall xBar r₀
      · dsimp [Φ]; rw [ite_eq_left_iff.2 (fun h ↦ False.elim (h hx))]
        have hfx_gt := hR₂_lb ((Metric.mem_closedBall.1 hx).trans_lt hr₀_R2)
        have hN_nn : 0 ≤ N (x - b) := (mul_nonneg hc₁.le (norm_nonneg _)).trans (hEq _).1
        exact EReal.coe_le_coe_iff.2 (by
          linarith [(abs_lt.1 hfz).2, mul_nonneg hμ₀_pos.le hN_nn])
      · dsimp [Φ]; rw [ite_eq_right_iff.2 (fun h ↦ False.elim (hx h))]; exact le_top
    have hz_cl : z ∈ Metric.closedBall xBar r₀ :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball
        ((min_le_left _ _).trans (by linarith)) hz)
    have hΦ_z : Φ z = ((μ₀ * N (b - z) : ℝ) : EReal) := by
      dsimp [Φ]; rw [ite_eq_left_iff.2 (fun h ↦ False.elim (h hz_cl))]
      exact congrArg Real.toEReal (by
        rw [show z - b = -(b - z) by abel, hN_neg]
        change (f z + -f z) + μ₀ * N (b - z) = μ₀ * N (b - z)
        ring)
    let lam_BP : ℝ := c₁ * (r₀ / 8)
    have hlam_pos : 0 < lam_BP := by dsimp [lam_BP]; positivity
    let ε_BP : ℝ := (3 * lam_BP) / (32 * c₂ + 1)
    have hε_pos : 0 < ε_BP := by dsimp [ε_BP]; positivity
    obtain ⟨y₀, hy₀_le, hy₀_min⟩ := exists_ereal_approx_min_aux hΦ_lb
      (x₀ := z) (by rw [hΦ_z]; exact EReal.coe_ne_top _) hε_pos
    obtain ⟨uHat, ψ, gBP, _, hψ_nn, hΦ_u, hmin_u, hψ_deriv, hgBP_norm⟩ :=
      exists_borwein_preiss_min hc₁ hc₂ hEq h0 hN_neg hAdd hDiffSq hΦ_lsc ⟨-δ₀ / 2, hΦ_lb⟩
        hε_pos hlam_pos (ne_of_lt (hy₀_le.trans_lt (by rw [hΦ_z]; exact EReal.coe_lt_top _)))
        hy₀_min
    have hΦ_u_le : Φ uHat ≤ ((μ₀ * N (b - z) : ℝ) : EReal) :=
      ((le_add_of_nonneg_right (EReal.coe_nonneg.2 hψ_nn)).trans hΦ_u).trans
        (hy₀_le.trans_eq hΦ_z)
    have hu_cl : uHat ∈ Metric.closedBall xBar r₀ := by
      by_contra hnot_cl
      have htop : Φ uHat = ⊤ := by
        dsimp [Φ]; exact ite_eq_right_iff.2 (fun h ↦ False.elim (hnot_cl h))
      rw [htop] at hΦ_u_le
      exact (not_le_of_gt (EReal.coe_lt_top _)) hΦ_u_le
    have hu_val : f uHat - f z + μ₀ * N (uHat - b) ≤ μ₀ * N (b - z) := by
      dsimp [Φ] at hΦ_u_le
      rw [ite_eq_left_iff.2 (fun h ↦ False.elim (h hu_cl))] at hΦ_u_le
      exact EReal.coe_le_coe_iff.1 hΦ_u_le
    have hfu_gt : f xBar - δ₀ / 8 < f uHat :=
      hR₂_lb ((Metric.mem_closedBall.1 hu_cl).trans_lt hr₀_R2)
    have hu_b_lt : ‖uHat - b‖ < r₀ / 4 := by
      have h1 : μ₀ * c₁ * ‖uHat - b‖ < δ₀ := by
        have hN1 := mul_le_mul_of_nonneg_left (hEq (uHat - b)).1 hμ₀_pos.le
        rw [← mul_assoc] at hN1
        linarith [(abs_lt.1 hfz).2]
      have h2 : (4 * δ₀ / r₀) * ‖uHat - b‖ ≤ μ₀ * c₁ * ‖uHat - b‖ := by
        have hμ2 : 4 * δ₀ / (c₁ * r₀) ≤ μ₀ := le_max_right _ _
        have h3 := mul_le_mul_of_nonneg_right hμ2 hc₁.le
        rw [show (4 * δ₀ / (c₁ * r₀)) * c₁ = 4 * δ₀ / r₀ by field_simp [hc₁.ne', hr₀_pos.ne']]
          at h3
        exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      have h4 : (4 * δ₀ / r₀) * ‖uHat - b‖ < (4 * δ₀ / r₀) * (r₀ / 4) := by
        linarith [show (4 * δ₀ / r₀) * (r₀ / 4) = δ₀ by field_simp [hr₀_pos.ne']]
      exact lt_of_mul_lt_mul_left h4 (by positivity)
    have hu_ball : ‖uHat - xBar‖ < r₀ := by
      have hb_x : ‖b - xBar‖ < r₀ / 8 :=
        (by simpa [dist_eq_norm] using hb : ‖b - xBar‖ < r₁).trans_le (min_le_left _ _)
      calc ‖uHat - xBar‖ = ‖(uHat - b) + (b - xBar)‖ := by abel_nf
        _ ≤ ‖uHat - b‖ + ‖b - xBar‖ := norm_add_le _ _
        _ < r₀ / 4 + r₀ / 8 := add_lt_add hu_b_lt hb_x
        _ < r₀ := by linarith
    have hfu_abs : |f uHat - f xBar| < δ₀ := by
      have hN_nn : 0 ≤ N (uHat - b) := (mul_nonneg hc₁.le (norm_nonneg _)).trans (hEq _).1
      exact abs_lt.2 ⟨by linarith, by linarith [(abs_lt.1 hfz).2, mul_nonneg hμ₀_pos.le hN_nn]⟩
    have hu_ne_b : uHat ≠ b := by
      intro heq
      rw [heq, sub_self, h0, mul_zero, add_zero] at hu_val
      have h1 : μ₀ * N (b - z) ≤ M * ‖b - z‖ := by
        dsimp [M]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hEq _).2 hμ₀_pos.le
      linarith
    let ν : StrongDual ℝ X := fderiv ℝ N (uHat - b)
    obtain ⟨_, _, hν_lb, _⟩ := gauge_fderiv_subgradient hc₂ hEq hSmul hAdd
      (sub_ne_zero.2 hu_ne_b) (hDiff (uHat - b) (sub_ne_zero.2 hu_ne_b))
    have hg_deriv : HasFDerivAt (fun x ↦ -f z + μ₀ * N (x - b) + ψ x)
        (μ₀ • ν + gBP) uHat := by
      have hN_d : HasFDerivAt (fun x ↦ μ₀ * N (x - b)) (μ₀ • ν) uHat :=
        (ν.comp_id ▸ (hDiff (uHat - b) (sub_ne_zero.2 hu_ne_b)).hasFDerivAt.comp uHat
          ((hasFDerivAt_id uHat).sub_const b)).const_mul μ₀
      exact (hN_d.const_add (-f z)).add hψ_deriv
    have h0_sub : (0 : StrongDual ℝ X) ∈ frechetSubdiff
        (fun x ↦ (f x : EReal) + ((-f z + μ₀ * N (x - b) + ψ x : ℝ) : EReal)) uHat := by
      refine zero_mem_frechetSubdiff_of_isLocalMin (by simp [← EReal.coe_add])
        (by simp [← EReal.coe_add]) ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (by simpa [dist_eq_norm] using hu_ball : uHat ∈ Metric.ball xBar r₀)] with y hy
      have hmin := hmin_u y
      have hy_cl : y ∈ Metric.closedBall xBar r₀ := Metric.ball_subset_closedBall hy
      dsimp [Φ] at hmin
      rw [ite_eq_left_iff.2 (fun h ↦ False.elim (h hu_cl)),
        ite_eq_left_iff.2 (fun h ↦ False.elim (h hy_cl))] at hmin
      have hmin_r : f uHat - f z + μ₀ * N (uHat - b) + ψ uHat ≤
          f y - f z + μ₀ * N (y - b) + ψ y :=
        EReal.coe_le_coe_iff.1 (by
          change ((f uHat - f z + μ₀ * N (uHat - b) : ℝ) : EReal) + (ψ uHat : EReal) ≤
            ((f y - f z + μ₀ * N (y - b) : ℝ) : EReal) + (ψ y : EReal) at hmin
          simpa only [← EReal.coe_add] using hmin)
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
    have hηHat_mem : -(μ₀ • ν + gBP) ∈ frechetSubdiff (fun x ↦ (f x : EReal)) uHat := by
      simpa using (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hg_deriv).1 h0_sub
    have hηHat_le : ‖-(μ₀ • ν + gBP)‖ ≤ L :=
      hL_bd uHat (hu_ball.trans hr₀_δ0) hfu_abs _ hηHat_mem
    have hgBP_le1 : ‖gBP‖ ≤ 1 := by
      refine hgBP_norm.trans ?_
      dsimp [ε_BP]
      have h1 : (32 * c₂ * ((3 * lam_BP) / (32 * c₂ + 1))) / (3 * lam_BP) =
          32 * c₂ / (32 * c₂ + 1) := by field_simp [hlam_pos.ne']
      rw [h1]; exact (div_le_one (by positivity)).2 (by linarith)
    have hηHat_big : 2 * L + 1 ≤ ‖-(μ₀ • ν + gBP)‖ := by
      rw [norm_neg]
      have htri : ‖μ₀ • ν‖ ≤ ‖μ₀ • ν + gBP‖ + ‖gBP‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le (μ₀ • ν + gBP) gBP
      rw [norm_smul, Real.norm_of_nonneg hμ₀_pos.le] at htri
      have hμ_lb : 2 * (L + 1) ≤ μ₀ * c₁ := by
        have h1 := mul_le_mul_of_nonneg_right (le_max_left (2 * (L + 1) / c₁)
          (4 * δ₀ / (c₁ * r₀))) hc₁.le
        rwa [div_mul_cancel₀ _ hc₁.ne'] at h1
      have hμν : 2 * (L + 1) ≤ μ₀ * ‖ν‖ :=
        hμ_lb.trans (mul_le_mul_of_nonneg_left hν_lb hμ₀_pos.le)
      linarith
    linarith
  have hval_ball : ∀ z ∈ Metric.ball xBar r₁, |f z - f xBar| < δ₀ / 4 := fun z hz ↦ by
    have hup := hslope_bd (Metric.mem_ball_self hr₁_pos) hz (by simp [hδ₀])
    have hzn : ‖z - xBar‖ < r₁ := by simpa [dist_eq_norm] using hz
    have hMr : M * ‖z - xBar‖ < δ₀ / 8 := by
      have h1 : M * ‖z - xBar‖ < M * r₁ := mul_lt_mul_of_pos_left hzn hM_pos
      have h2 : M * r₁ ≤ M * (δ₀ / (16 * M)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le
      linarith [show M * (δ₀ / (16 * M)) = δ₀ / 16 by field_simp [hM_pos.ne']]
    have hlo : f xBar - δ₀ / 8 < f z :=
      hR₂_lb ((Metric.ball_subset_ball ((min_le_left _ _).trans (by linarith)) hz).trans hr₀_R2)
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  exact ⟨M, hM_pos.le, Metric.ball xBar r₁, Metric.ball_mem_nhds xBar hr₁_pos,
    fun y hy z hz ↦ abs_le.2
      ⟨by have := hslope_bd hy hz (hval_ball y hy); rw [norm_sub_rev] at this; linarith,
       hslope_bd hz hy (hval_ball z hz)⟩⟩

/-- Mordukhovich's Lipschitz criterion (Fréchet-level SNEC form): on a complete Fréchet-smooth
renormable Asplund space `X`, a locally lower semicontinuous function `f : X → ℝ` is locally
Lipschitz at `xBar` if and only if `singularSubdiffReal f xBar = {0}` and scaled Fréchet
subgradients converging weak-$*$ to `0` along `(xBar, f xBar)` vanish in norm. -/
theorem isLocallyLipschitzAt_iff_singularSubdiffReal_eq_singleton_zero_and_frechetSNEC
    [CompleteSpace X] (hAsp : IsAsplundSpace X) (hSmooth : IsFrechetSmoothSpace X)
    {f : X → ℝ} {xBar : X} (hf_lsc : ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt f x) :
    IsLocallyLipschitzAt f xBar ↔
      singularSubdiffReal f xBar = {0} ∧
      ∀ (u : ℕ → X) (t : ℕ → ℝ) (η : ℕ → StrongDual ℝ X),
        (∀ n, 0 < t n) → Antitone t → Tendsto t atTop (𝓝 0) →
        Tendsto u atTop (𝓝 xBar) → Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f xBar)) →
        (∀ n, η n ∈ frechetSubdiff (fun x ↦ (f x : EReal)) (u n)) →
        Tendsto (fun n ↦ WeakDual.toStrongDual.symm (t n • η n)) atTop (𝓝 0) →
        Tendsto (fun n ↦ ‖t n • η n‖) atTop (𝓝 0) := by
  refine ⟨fun hLip ↦ ?_, fun ⟨hsing, hsnec⟩ ↦
    isLocallyLipschitzAt_of_singularSubdiffReal_eq_zero_and_frechetSNEC hAsp hSmooth hf_lsc
      hsing hsnec⟩
  obtain ⟨K, hK⟩ := hLip
  have hcoe : IsLocallyLipschitzWithAt ((Real.toNNReal K : ℝ≥0) : ℝ) f xBar := by
    rwa [Real.coe_toNNReal K hK.nonneg]
  obtain ⟨U, hU, hLipOn⟩ := isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.1 hcoe
  refine ⟨Subset.antisymm
    (singularSubdiffReal_subset_singleton_zero_of_lipschitzOnWith hU hLipOn)
    (singleton_subset_iff.2 (zero_mem_singularSubdiffReal_of_isFrechetSmoothSpace hSmooth hf_lsc)),
    frechetSNEC_of_isSNECAtReal (isSNECAtReal_of_lipschitzOnWith hU hLipOn)⟩

/-- Mordukhovich's Lipschitz criterion (`Theorem 3.52` in Mordukhovich, *Variational Analysis and
Generalized Differentiation I*): on a complete Fréchet-smooth renormable Asplund space `X`, a
locally lower semicontinuous function `f : X → ℝ` is locally Lipschitz at `xBar` if and only if
`singularSubdiffReal f xBar = {0}` and `IsSNECAtReal f xBar`. -/
theorem isLocallyLipschitzAt_iff_singularSubdiffReal_eq_singleton_zero_and_isSNECAtReal
    [CompleteSpace X] (hAsp : IsAsplundSpace X) (hSmooth : IsFrechetSmoothSpace X)
    {f : X → ℝ} {xBar : X} (hf_lsc : ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt f x) :
    IsLocallyLipschitzAt f xBar ↔
      singularSubdiffReal f xBar = {0} ∧ IsSNECAtReal f xBar := by
  refine ⟨fun hLip ↦ ?_, fun ⟨hsing, hSNEC⟩ ↦
    (isLocallyLipschitzAt_iff_singularSubdiffReal_eq_singleton_zero_and_frechetSNEC
      hAsp hSmooth hf_lsc).2 ⟨hsing, frechetSNEC_of_isSNECAtReal hSNEC⟩⟩
  obtain ⟨K, hK⟩ := hLip
  have hcoe : IsLocallyLipschitzWithAt ((Real.toNNReal K : ℝ≥0) : ℝ) f xBar := by
    rwa [Real.coe_toNNReal K hK.nonneg]
  obtain ⟨U, hU, hLipOn⟩ := isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.1 hcoe
  exact ⟨Subset.antisymm
    (singularSubdiffReal_subset_singleton_zero_of_lipschitzOnWith hU hLipOn)
    (singleton_subset_iff.2 (zero_mem_singularSubdiffReal_of_isFrechetSmoothSpace hSmooth hf_lsc)),
    isSNECAtReal_of_lipschitzOnWith hU hLipOn⟩

end MordukhovichLipschitzCriterion

/-! ### `[Nontrivial]` Lipschitz-Criterion and Sharpness Witnesses -/

section Witnesses

/-- Active nonsmooth witness for Mordukhovich's Lipschitz criterion: `f = abs` on `ℝ` is not
differentiable at `0`, yet satisfies `singularSubdiffReal abs 0 = {0}`, `IsSNECAtReal abs 0`, and
`IsLocallyLipschitzAt abs 0`. -/
theorem exists_nontrivial_mordukhovich_lipschitz_criterion_nonsmooth :
    ∃ (f : ℝ → ℝ) (xBar : ℝ),
      ¬ DifferentiableAt ℝ f xBar ∧
      singularSubdiffReal f xBar = {0} ∧
      IsSNECAtReal f xBar ∧
      IsLocallyLipschitzAt f xBar := by
  refine ⟨abs, 0, not_differentiableAt_abs_zero, ?_, isSNECAtReal_of_finiteDimensional abs 0, ?_⟩
  · have hLip : IsLocallyLipschitzAt (abs : ℝ → ℝ) 0 := by
      simpa [Real.norm_eq_abs] using (isLocallyLipschitzWithAt_norm (0 : ℝ)).isLocallyLipschitzAt
    exact ((isLocallyLipschitzAt_iff_singularSubdiffReal_eq_singleton_zero_and_isSNECAtReal
      isAsplundSpace_real isFrechetSmoothSpace_real
      (Eventually.of_forall fun x ↦ continuous_abs.continuousAt.lowerSemicontinuousAt)).1 hLip).1
  · simpa [Real.norm_eq_abs] using (isLocallyLipschitzWithAt_norm (0 : ℝ)).isLocallyLipschitzAt

/-- Sharpness of `singularSubdiffReal f xBar = {0}` in Mordukhovich's Lipschitz criterion:
`f(t) = √|t|` on `ℝ` is continuous everywhere and satisfies `IsSNECAtReal f 0`, yet
`singularSubdiffReal f 0 ≠ {0}` and `¬ IsLocallyLipschitzAt f 0`. -/
theorem exists_nontrivial_mordukhovich_lipschitz_sharpness_singular :
    ∃ (f : ℝ → ℝ) (xBar : ℝ),
      Continuous f ∧ IsSNECAtReal f xBar ∧
      singularSubdiffReal f xBar ≠ {0} ∧ ¬ IsLocallyLipschitzAt f xBar := by
  let f : ℝ → ℝ := fun t ↦ Real.sqrt |t|
  have hcont : Continuous f := Real.continuous_sqrt.comp continuous_abs
  have hnot_lip : ¬ IsLocallyLipschitzAt f 0 := by
    simpa [f, Real.norm_eq_abs] using not_isLocallyLipschitzAt_sqrt_norm_zero (E := ℝ)
  have hsnec : IsSNECAtReal f 0 := isSNECAtReal_of_finiteDimensional f 0
  have hsing_ne : singularSubdiffReal f 0 ≠ {0} := fun h0 ↦ hnot_lip
    ((isLocallyLipschitzAt_iff_singularSubdiffReal_eq_singleton_zero_and_isSNECAtReal
      isAsplundSpace_real isFrechetSmoothSpace_real
      (Eventually.of_forall fun _ ↦ hcont.continuousAt.lowerSemicontinuousAt)).2 ⟨h0, hsnec⟩)
  exact ⟨f, 0, hcont, hsnec, hsing_ne, hnot_lip⟩

/-- Sharpness of local lower semicontinuity in
`zero_mem_singularSubdiffReal_of_isFrechetSmoothSpace` and Mordukhovich's Lipschitz criterion:
`f(t) = if t = 0 then 0 else -1` on `ℝ` satisfies `IsSNECAtReal f 0`, yet fails lower
semicontinuity at `0` and has `singularSubdiffReal f 0 = ∅`. -/
theorem exists_nontrivial_singularSubdiffReal_empty_without_lsc :
    ∃ (f : ℝ → ℝ) (xBar : ℝ),
      IsSNECAtReal f xBar ∧ ¬ LowerSemicontinuousAt f xBar ∧
      singularSubdiffReal f xBar = ∅ := by
  let f : ℝ → ℝ := fun t ↦ if t = 0 then 0 else -1
  refine ⟨f, 0, isSNECAtReal_of_finiteDimensional f 0, ?_, ?_⟩
  · intro hlsc
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hlsc (-1 / 2) (by simp [f]; norm_num))
    have hne : δ / 2 ≠ 0 := (half_pos hδ).ne'
    have hval := hball (y := δ / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
    simp only [f, hne, ↓reduceIte] at hval; linarith
  · refine eq_empty_iff_forall_notMem.2 fun ξ hξ ↦ ?_
    obtain ⟨u, ε, _, η, hε_nn, _, _, _, _, hfu, hη, _⟩ := mem_singularSubdiffReal_iff.1 hξ
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
      (hfu.eventually (Ioi_mem_nhds (by simp [f]; norm_num : (-1 / 2 : ℝ) < f 0)))
    have hu0 : u N₀ = 0 := by
      by_contra hne
      have h := hN₀ N₀ le_rfl
      simp only [f, hne, ↓reduceIte] at h; linarith
    have hmem := hη N₀; rw [hu0, mem_analyticEpsSubdiff_coe_iff] at hmem
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hmem.2 1 zero_lt_one)
    let y : ℝ := min (δ / 2) (1 / (2 * (‖η N₀‖ + ε N₀ + 2)))
    have hy_pos : 0 < y := by
      have hden : 0 < ‖η N₀‖ + ε N₀ + 2 := by linarith [norm_nonneg (η N₀), hε_nn N₀]
      exact lt_min (half_pos hδ) (by positivity)
    have hineq := hball (y := y) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hy_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ))
    simp only [f, ↓reduceIte, hy_pos.ne', sub_zero, zero_add, Real.norm_of_nonneg hy_pos.le]
      at hineq
    have h1 : -(‖η N₀‖ * y) ≤ η N₀ y := by
      have hle := (Real.le_norm_self _).trans ((η N₀).le_opNorm (-y))
      rw [map_neg, norm_neg, Real.norm_of_nonneg hy_pos.le] at hle
      linarith
    have h2 : (‖η N₀‖ + ε N₀ + 1) * y ≤ 1 / 2 := by
      have hle : y ≤ 1 / (2 * (‖η N₀‖ + ε N₀ + 2)) := min_le_right _ _
      have hpos : 0 < ‖η N₀‖ + ε N₀ + 2 := by linarith [norm_nonneg (η N₀), hε_nn N₀]
      have h3 := mul_le_mul_of_nonneg_left hle hpos.le
      rw [show (‖η N₀‖ + ε N₀ + 2) * (1 / (2 * (‖η N₀‖ + ε N₀ + 2))) = 1 / 2 by
        field_simp [hpos.ne']] at h3
      nlinarith
    linarith

end Witnesses

end VariationalAnalysis
