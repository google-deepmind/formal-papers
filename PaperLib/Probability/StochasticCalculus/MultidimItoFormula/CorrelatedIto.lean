module

public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Algebra.BigOperators.Fin

/-!
# Global Correlated Two-Dimensional `C²` Itô Formula

Two-dimensional stochastic calculus for continuous Brownian semimartingales `X, Y` driven by a
**single** filtered pre-Brownian motion `hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P`
on a raw filtration `ℱ` (requiring neither right-continuity nor null-completion), where the
quadratic covariation `d⟨X, Y⟩_s = σX_s σY_s ds` contributes a mixed partial-derivative term:

1. **Pathwise bivariate Föllmer–Itô formula**: combines bivariate second-order Taylor bounds with
   polarized pathwise quadratic variation along refining partitions for `X`, `Y`, `X + Y`, `X - Y`.
2. **Global `C²(ℝ × ℝ)` correlated Itô formula and zero-diffusion base case**:
   `ito_formula_contDiff_correlated` and `ito_formula_contDiff_correlated_zero_diffusion`.

## Main declarations

* `TauCeti.Probability.IsFilteredPreBrownianReal`:
  `ito_formula_contDiff_correlated`, `ito_formula_contDiff_correlated_zero_diffusion`.

## References

* Dimitra C. Antonopoulou, Marina Bitsaki, Georgia Karali, *The multi-dimensional Stochastic
  Stefan Financial Model for a portfolio of assets*, arXiv:2012.13432 (2020) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### Section 1: Pathwise bivariate Föllmer–Itô formula with nonvanishing cross-variation -/

section PathwiseCorrelatedIto

private lemma nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma integral_Iic_eq_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ s in Ioc 0 t, f s ∂nnvolume := by
  rw [nnvolume_restrict_Iic_eq_Ioc]

private lemma integrableOn_Iic_iff_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    IntegrableOn f (Iic t) nnvolume ↔ IntegrableOn f (Ioc 0 t) nnvolume := by
  simp only [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc]

private def bivarPartial1 (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun u ↦ F (u, p.2)) p.1

private def bivarPartial2 (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun v ↦ F (p.1, v)) p.2

private def bivarPartial11 (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun u ↦ bivarPartial1 F (u, p.2)) p.1

private def bivarPartial12 (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun v ↦ bivarPartial1 F (p.1, v)) p.2

private def bivarPartial22 (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun v ↦ bivarPartial2 F (p.1, v)) p.2

private def corrDrift (F : ℝ × ℝ → ℝ) (x y bX bY σX σY : ℝ) : ℝ :=
  bivarPartial1 F (x, y) * bX + bivarPartial2 F (x, y) * bY +
    (1 / 2) * bivarPartial11 F (x, y) * σX ^ 2 + (1 / 2) * bivarPartial22 F (x, y) * σY ^ 2 +
    bivarPartial12 F (x, y) * (σX * σY)

private lemma continuous_bivarPartials {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ ((0 : ℕ) + 1) (bivarPartial1 F) ∧ ContDiff ℝ ((0 : ℕ) + 1) (bivarPartial2 F) ∧
      Continuous (bivarPartial11 F) ∧ Continuous (bivarPartial12 F) ∧
      Continuous (bivarPartial22 F) := by
  have h1 : ContDiff ℝ ((0 : ℕ) + 1) (bivarPartial1 F) := contDiff_partial1 (n := 1) hF
  have h2 : ContDiff ℝ ((0 : ℕ) + 1) (bivarPartial2 F) := contDiff_partial2 (n := 1) hF
  exact ⟨h1, h2, (contDiff_partial1 h1).continuous, (contDiff_partial2 h1).continuous,
    (contDiff_partial2 h2).continuous⟩

private lemma second_order_lagrange_step {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {x y : ℝ} (hne : x ≠ y) :
    ∃ ξ ∈ uIoo x y,
      f y - f x - deriv f x * (y - x) - (1 / 2) * deriv (deriv f) x * (y - x) ^ 2 =
        (1 / 2) * (deriv (deriv f) ξ - deriv (deriv f) x) * (y - x) ^ 2 := by
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne
    (hf.contDiffOn : ContDiffOn ℝ ((1 : ℕ) + 1) f (Set.uIcc x y))
  have htaylor : taylorWithinEval f 1 (Set.uIcc x y) x y = f x + deriv f x * (y - x) := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval]
    simp only [zero_add, Nat.factorial_zero, Nat.cast_one, mul_one, pow_one,
      iteratedDerivWithin_one, smul_eq_mul]
    rw [((hf.differentiable two_ne_zero) x).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_uIcc hne x left_mem_uIcc)]; ring
  rw [htaylor] at hrem
  change f y - (f x + deriv f x * (y - x)) =
    iteratedDeriv 2 f ξ * (y - x) ^ 2 / ↑(2 : ℕ).factorial at hrem
  rw [iteratedDeriv_succ, iteratedDeriv_one, show ((2 : ℕ).factorial : ℝ) = 2 by norm_num] at hrem
  exact ⟨ξ, hξ, by linarith⟩

private lemma second_order_slice_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {x x' d2 ε : ℝ}
    (hosc : ∀ ξ ∈ uIoo x x', |deriv (deriv f) ξ - d2| ≤ ε) :
    |f x' - f x - deriv f x * (x' - x) - (1 / 2) * d2 * (x' - x) ^ 2| ≤
      (ε / 2) * (x' - x) ^ 2 := by
  rcases eq_or_ne x x' with rfl | hne; · simp
  obtain ⟨ξ, hξ, hrem⟩ := second_order_lagrange_step hf hne
  have ho := hosc ξ hξ
  rw [show f x' - f x - deriv f x * (x' - x) - (1 / 2) * d2 * (x' - x) ^ 2 =
      (1 / 2) * (deriv (deriv f) ξ - d2) * (x' - x) ^ 2 by linarith, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg (sq_nonneg (x' - x))]
  nlinarith [sq_nonneg (x' - x)]

private lemma exists_pos_bivariate_taylor_bound {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    {a b c d ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Icc a b, ∀ x' ∈ Icc a b, ∀ y ∈ Icc c d, ∀ y' ∈ Icc c d,
      |x' - x| ≤ δ → |y' - y| ≤ δ →
      |F (x', y') - F (x, y) - bivarPartial1 F (x, y) * (x' - x) -
        bivarPartial2 F (x, y) * (y' - y) -
        (1 / 2) * bivarPartial11 F (x, y) * (x' - x) ^ 2 -
        bivarPartial12 F (x, y) * (x' - x) * (y' - y) -
        (1 / 2) * bivarPartial22 F (x, y) * (y' - y) ^ 2| ≤
        ε * ((x' - x) ^ 2 + (y' - y) ^ 2) := by
  obtain ⟨hFx1, _, hFxx_c, hFxy_c, hFyy_c⟩ := continuous_bivarPartials hF
  have hK : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ₁, hδ₁, hosc_xx⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hK.uniformContinuousOn_of_continuous hFxx_c.continuousOn) ε hε
  obtain ⟨δ₂, hδ₂, hosc_xy⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hK.uniformContinuousOn_of_continuous hFxy_c.continuousOn) ε hε
  obtain ⟨δ₃, hδ₃, hosc_yy⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hK.uniformContinuousOn_of_continuous hFyy_c.continuousOn) ε hε
  have hu {p q u v ξ δ : ℝ} (hp : p ∈ Icc u v) (hq : q ∈ Icc u v) (hξ : ξ ∈ uIoo p q)
      (hd : |q - p| ≤ δ) : ξ ∈ Icc u v ∧ |ξ - p| ≤ δ :=
    ⟨⟨le_trans (by grind [Set.uIcc]) hξ.1.le, le_trans hξ.2.le (by grind [Set.uIcc])⟩,
      by rw [uIoo] at hξ; cases le_total p q <;> grind [abs_le]⟩
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃),
    fun x hx x' hx' y hy y' hy' hdx hdy ↦ ?_⟩
  have hdx₁ : |x' - x| ≤ δ₁ := hdx.trans (min_le_left _ _)
  have hdy₁ : |y' - y| ≤ δ₁ := hdy.trans (min_le_left _ _)
  have hdy₂ : |y' - y| ≤ δ₂ := hdy.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdy₃ : |y' - y| ≤ δ₃ := hdy.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h1 := second_order_slice_bound (f := fun u ↦ F (u, y')) (d2 := bivarPartial11 F (x, y))
    (hF.comp (contDiff_id.prodMk contDiff_const)) fun ξ hξ ↦ by
      obtain ⟨hξ_mem, hξx⟩ := hu hx hx' hξ hdx₁
      have ho : |bivarPartial11 F (ξ, y') - bivarPartial11 F (x, y)| ≤ ε := by
        simpa [Real.dist_eq] using hosc_xx (ξ, y') ⟨hξ_mem, hy'⟩ (x, y) ⟨hx, hy⟩
          (Prod.dist_eq.trans_le <| max_le (by simpa [Real.dist_eq] using hξx)
            (by simpa [Real.dist_eq] using hdy₁))
      exact ho
  have h2 : |(bivarPartial1 F (x, y') - bivarPartial1 F (x, y)) * (x' - x) -
      bivarPartial12 F (x, y) * (x' - x) * (y' - y)| ≤ ε * (|x' - x| * |y' - y|) := by
    rcases eq_or_ne y y' with rfl | hne; · simp
    have hg : Differentiable ℝ (fun v ↦ bivarPartial1 F (x, v)) :=
      (hFx1.comp ((contDiff_const (c := x)).prodMk contDiff_id)).differentiable one_ne_zero
    obtain ⟨η, hη, hslope⟩ : ∃ η ∈ uIoo y y', bivarPartial12 F (x, η) =
        (bivarPartial1 F (x, y') - bivarPartial1 F (x, y)) / (y' - y) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨η, hη, hm⟩ := exists_deriv_eq_slope _ hlt hg.continuous.continuousOn
          hg.differentiableOn
        exact ⟨η, by simpa [uIoo_of_lt hlt] using hη, hm⟩
      · obtain ⟨η, hη, hm⟩ := exists_deriv_eq_slope _ hgt hg.continuous.continuousOn
          hg.differentiableOn
        exact ⟨η, by simpa [uIoo_of_gt hgt] using hη,
          by dsimp [bivarPartial12]; rw [hm]; field_simp; ring⟩
    obtain ⟨hη_mem, hηy⟩ := hu hy hy' hη hdy₂
    have ho : |bivarPartial12 F (x, η) - bivarPartial12 F (x, y)| ≤ ε := by
      simpa [Real.dist_eq] using hosc_xy (x, η) ⟨hx, hη_mem⟩ (x, y) ⟨hx, hy⟩
        (Prod.dist_eq.trans_le <| max_le (by simp [hδ₂.le]) (by simpa [Real.dist_eq] using hηy))
    rw [show bivarPartial1 F (x, y') - bivarPartial1 F (x, y) = bivarPartial12 F (x, η) * (y' - y)
          by rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm)],
      show bivarPartial12 F (x, η) * (y' - y) * (x' - x) -
          bivarPartial12 F (x, y) * (x' - x) * (y' - y) =
          (bivarPartial12 F (x, η) - bivarPartial12 F (x, y)) * ((x' - x) * (y' - y)) by ring,
      abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right ho (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have h3 := second_order_slice_bound (f := fun v ↦ F (x, v)) (d2 := bivarPartial22 F (x, y))
    (hF.comp (contDiff_const.prodMk contDiff_id)) fun ζ hζ ↦ by
      obtain ⟨hζ_mem, hζy⟩ := hu hy hy' hζ hdy₃
      have ho : |bivarPartial22 F (x, ζ) - bivarPartial22 F (x, y)| ≤ ε := by
        simpa [Real.dist_eq] using hosc_yy (x, ζ) ⟨hx, hζ_mem⟩ (x, y) ⟨hx, hy⟩
          (Prod.dist_eq.trans_le <| max_le (by simp [hδ₃.le]) (by simpa [Real.dist_eq] using hζy))
      exact ho
  have h_amgm : 2 * (|x' - x| * |y' - y|) ≤ (x' - x) ^ 2 + (y' - y) ^ 2 := by
    nlinarith [sq_nonneg (|x' - x| - |y' - y|), sq_abs (x' - x), sq_abs (y' - y)]
  rw [show F (x', y') - F (x, y) - bivarPartial1 F (x, y) * (x' - x) -
      bivarPartial2 F (x, y) * (y' - y) - (1 / 2) * bivarPartial11 F (x, y) * (x' - x) ^ 2 -
      bivarPartial12 F (x, y) * (x' - x) * (y' - y) -
      (1 / 2) * bivarPartial22 F (x, y) * (y' - y) ^ 2 =
      ((F (x', y') - F (x, y') - bivarPartial1 F (x, y') * (x' - x) -
          (1 / 2) * bivarPartial11 F (x, y) * (x' - x) ^ 2) +
        ((bivarPartial1 F (x, y') - bivarPartial1 F (x, y)) * (x' - x) -
          bivarPartial12 F (x, y) * (x' - x) * (y' - y))) +
      (F (x, y') - F (x, y) - bivarPartial2 F (x, y) * (y' - y) -
        (1 / 2) * bivarPartial22 F (x, y) * (y' - y) ^ 2) by ring]
  refine ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans ?_
  dsimp only [bivarPartial1, bivarPartial2] at h2 ⊢; nlinarith [h1, h2, h3, h_amgm]

private lemma tendsto_leftItoSum_bivariate_comp_polarized
    {X Y : ℝ → ℝ} {VX VY VP VM : StieltjesFunction ℝ} {a b : ℝ} (hab : a ≤ b)
    {κ : Type*} {l : Filter κ} {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hX : HasPathwiseQuadVarAlong X VX a b l τ) (hY : HasPathwiseQuadVarAlong Y VY a b l τ)
    (hP : HasPathwiseQuadVarAlong (fun s ↦ X s + Y s) VP a b l τ)
    (hM : HasPathwiseQuadVarAlong (fun s ↦ X s - Y s) VM a b l τ)
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    Tendsto (fun k ↦
        leftItoSum (fun s ↦ bivarPartial1 F (X s, Y s)) X (τ k) +
        leftItoSum (fun s ↦ bivarPartial2 F (X s, Y s)) Y (τ k)) l
      (𝓝 (F (X b, Y b) - F (X a, Y a) -
        (1 / 2) * (∫ s in Ioc a b, bivarPartial11 F (X s, Y s) ∂VX.measure) -
        ((∫ s in Ioc a b, bivarPartial12 F (X s, Y s) ∂VP.measure) -
         (∫ s in Ioc a b, bivarPartial12 F (X s, Y s) ∂VM.measure)) / 4 -
        (1 / 2) * (∫ s in Ioc a b, bivarPartial22 F (X s, Y s) ∂VY.measure))) := by
  obtain ⟨_, _, hFxx_c, hFxy_c, hFyy_c⟩ := continuous_bivarPartials hF
  have htotX := hX.tendsto_covariationSum_self hab
  have htotY := hY.tendsto_covariationSum_self hab
  obtain ⟨hX_cont, -, ⟨hτ_mono, hτ_zero, hτ_last⟩, ⟨δ, hmesh, hδ⟩, hqvX⟩ :=
    hasPathwiseQuadVarAlong_iff.mp hX
  obtain ⟨hY_cont, -, -, -, hqvY⟩ := hasPathwiseQuadVarAlong_iff.mp hY
  have hqvP := (hasPathwiseQuadVarAlong_iff.mp hP).2.2.2.2
  have hqvM := (hasPathwiseQuadVarAlong_iff.mp hM).2.2.2.2
  have hmem (k : κ) (j : Fin (N k + 1)) : τ k j ∈ Icc a b :=
    ⟨hτ_zero k ▸ hτ_mono k (Fin.zero_le j), hτ_last k ▸ hτ_mono k (Fin.le_last j)⟩
  obtain ⟨CX, hCX⟩ := isCompact_Icc.exists_bound_of_continuousOn hX_cont
  obtain ⟨CY, hCY⟩ := isCompact_Icc.exists_bound_of_continuousOn hY_cont
  have hXY_cont : ContinuousOn (fun s ↦ (X s, Y s)) (Icc a b) := hX_cont.prodMk hY_cont
  let dX (k : κ) (i : Fin (N k)) : ℝ := X (τ k i.succ) - X (τ k i.castSucc)
  let dY (k : κ) (i : Fin (N k)) : ℝ := Y (τ k i.succ) - Y (τ k i.castSucc)
  let Z (k : κ) (i : Fin (N k)) : ℝ × ℝ := (X (τ k i.castSucc), Y (τ k i.castSucc))
  have hxx_lim : Tendsto (fun k ↦ ∑ i : Fin (N k), bivarPartial11 F (Z k i) * dX k i ^ 2) l
      (𝓝 (∫ s in Ioc a b, bivarPartial11 F (X s, Y s) ∂VX.measure)) :=
    hqvX _ (hFxx_c.comp_continuousOn hXY_cont)
  have hFxy_cont : ContinuousOn (fun s ↦ bivarPartial12 F (X s, Y s)) (Icc a b) :=
    hFxy_c.comp_continuousOn hXY_cont
  have hxy_lim : Tendsto (fun k ↦ ∑ i : Fin (N k), bivarPartial12 F (Z k i) * (dX k i * dY k i)) l
      (𝓝 (((∫ s in Ioc a b, bivarPartial12 F (X s, Y s) ∂VP.measure) -
        (∫ s in Ioc a b, bivarPartial12 F (X s, Y s) ∂VM.measure)) / 4)) := by
    refine ((hqvP _ hFxy_cont).sub (hqvM _ hFxy_cont)).div_const 4 |>.congr fun k ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [dX, dY, Z]; ring
  have hyy_lim : Tendsto (fun k ↦ ∑ i : Fin (N k), bivarPartial22 F (Z k i) * dY k i ^ 2) l
      (𝓝 (∫ s in Ioc a b, bivarPartial22 F (X s, Y s) ∂VY.measure)) :=
    hqvY _ (hFyy_c.comp_continuousOn hXY_cont)
  let R (k : κ) : ℝ := ∑ i : Fin (N k),
    (F (X (τ k i.succ), Y (τ k i.succ)) - F (Z k i) - bivarPartial1 F (Z k i) * dX k i -
      bivarPartial2 F (Z k i) * dY k i - (1 / 2) * bivarPartial11 F (Z k i) * dX k i ^ 2 -
      bivarPartial12 F (Z k i) * dX k i * dY k i - (1 / 2) * bivarPartial22 F (Z k i) * dY k i ^ 2)
  have hR_zero : Tendsto R l (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let L : ℝ := (VX b - VX a + 1) + (VY b - VY a + 1)
    have hL_pos : 0 < L := by linarith [VX.mono hab, VY.mono hab]
    obtain ⟨η_F, hη_F, hrem⟩ := exists_pos_bivariate_taylor_bound hF
      (a := -CX) (b := CX) (c := -CY) (d := CY) (ε := ε / (2 * L)) (div_pos hε (by positivity))
    obtain ⟨η_X, hη_X, hosc_X⟩ := Metric.uniformContinuousOn_iff_le.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hX_cont) η_F hη_F
    obtain ⟨η_Y, hη_Y, hosc_Y⟩ := Metric.uniformContinuousOn_iff_le.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hY_cont) η_F hη_F
    filter_upwards [hδ.eventually (Iio_mem_nhds (lt_min hη_X hη_Y)),
      htotX.eventually (Iio_mem_nhds (lt_add_one (VX b - VX a))),
      htotY.eventually (Iio_mem_nhds (lt_add_one (VY b - VY a)))] with k hk htotX_k htotY_k
    rw [Real.dist_eq, sub_zero]
    calc |R k|
        ≤ ∑ i : Fin (N k), (ε / (2 * L)) * (dX k i ^ 2 + dY k i ^ 2) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
          have hd : dist (τ k i.succ) (τ k i.castSucc) ≤ δ k := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hτ_mono k (Fin.castSucc_le_succ i)))]
            exact hmesh k i
          exact hrem _ (abs_le.mp (by simpa [Real.norm_eq_abs] using hCX _ (hmem k i.castSucc)))
            _ (abs_le.mp (by simpa [Real.norm_eq_abs] using hCX _ (hmem k i.succ)))
            _ (abs_le.mp (by simpa [Real.norm_eq_abs] using hCY _ (hmem k i.castSucc)))
            _ (abs_le.mp (by simpa [Real.norm_eq_abs] using hCY _ (hmem k i.succ)))
            (by simpa [Real.dist_eq] using hosc_X _ (hmem k i.succ) _ (hmem k i.castSucc) <|
              hd.trans (hk.le.trans (min_le_left _ _)))
            (by simpa [Real.dist_eq] using hosc_Y _ (hmem k i.succ) _ (hmem k i.castSucc) <|
              hd.trans (hk.le.trans (min_le_right _ _)))
      _ = (ε / (2 * L)) * (covariationSum X X (τ k) + covariationSum Y Y (τ k)) := by
          rw [← mul_sum, sum_add_distrib, covariationSum_self, covariationSum_self]
      _ ≤ (ε / (2 * L)) * L :=
          mul_le_mul_of_nonneg_left (by dsimp [L]; linarith) (div_nonneg hε.le (by positivity))
      _ < ε := by rw [show ε / (2 * L) * L = ε / 2 by field_simp]; exact half_lt_self hε
  have htel (k : κ) :
      leftItoSum (fun s ↦ bivarPartial1 F (X s, Y s)) X (τ k) +
        leftItoSum (fun s ↦ bivarPartial2 F (X s, Y s)) Y (τ k) =
      F (X b, Y b) - F (X a, Y a) -
        (1 / 2) * (∑ i : Fin (N k), bivarPartial11 F (Z k i) * dX k i ^ 2) -
        (∑ i : Fin (N k), bivarPartial12 F (Z k i) * (dX k i * dY k i)) -
        (1 / 2) * (∑ i : Fin (N k), bivarPartial22 F (Z k i) * dY k i ^ 2) - R k := by
    have hsum_F : ∑ i : Fin (N k), (F (X (τ k i.succ), Y (τ k i.succ)) - F (Z k i)) =
        F (X b, Y b) - F (X a, Y a) := by
      simpa only [hτ_last k, hτ_zero k] using
        Fin.sum_univ_succ_sub_castSucc (fun j : Fin (N k + 1) ↦ F (X (τ k j), Y (τ k j)))
    rw [← hsum_F, leftItoSum_def, leftItoSum_def]; dsimp only [R, Z, dX, dY]
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib,
      ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  simp_rw [htel]
  simpa only [sub_zero] using (((tendsto_const_nhds.sub (hxx_lim.const_mul (1 / 2))).sub
    hxy_lim).sub (hyy_lim.const_mul (1 / 2))).sub hR_zero

end PathwiseCorrelatedIto

/-! ### Section 2: Global `C²(ℝ × ℝ)` correlated two-dimensional Itô formula -/

section GlobalCorrelatedIto

private lemma exists_joint_localizing_stopping {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {σX σY : ℝ≥0 → Ω → ℝ}
    (hσX : LocallyBrownianIntegrable ℱ P σX) (hσY : LocallyBrownianIntegrable ℱ P σY) :
    ∃ ν : ℕ → Ω → WithTop ℝ≥0, (∀ R, IsStoppingTime ℱ (ν R)) ∧
      (∀ u : ℝ≥0, ∀ᵐ ω ∂P, ∃ R, (u : WithTop ℝ≥0) < ν R ω) ∧
      (∀ R, BrownianIntegrable ℱ P
        (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ ν R ω then σX s ω else 0)) ∧
      (∀ R, BrownianIntegrable ℱ P
        (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ ν R ω then σY s ω else 0)) := by
  classical
  obtain ⟨τX, hτX_loc, -, -, hτX_bi⟩ := hσX.exists_isLocalizingSequence_brownianIntegrable
  obtain ⟨τY, hτY_loc, -, -, hτY_bi⟩ := hσY.exists_isLocalizingSequence_brownianIntegrable
  have hite {A : ℝ≥0 → Ω → ℝ} {α β : Ω → WithTop ℝ≥0}
      (hA : BrownianIntegrable ℱ P (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ α ω then A s ω else 0))
      (hβ : IsStoppingTime ℱ β) :
      BrownianIntegrable ℱ P (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ (α ⊓ β) ω then A s ω else 0) := by
    convert hA.ite_le hβ using 1; ext s ω; dsimp only [Pi.inf_apply]; split_ifs <;> grind
  refine ⟨fun R ↦ τX R ⊓ τY R,
    fun R ↦ (hτX_loc.isStoppingTime R).min (hτY_loc.isStoppingTime R), fun u ↦ ?_,
    fun R ↦ hite (hτX_bi R) (hτY_loc.isStoppingTime R),
    fun R ↦ by simpa only [inf_comm] using hite (hτY_bi R) (hτX_loc.isStoppingTime R)⟩
  filter_upwards [hτX_loc.tendsto_top, hτY_loc.tendsto_top] with _ hXtop hYtop
  obtain ⟨R, hRX, hRY⟩ := ((hXtop.eventually (eventually_gt_nhds (WithTop.coe_lt_top u))).and
    (hYtop.eventually (eventually_gt_nhds (WithTop.coe_lt_top u)))).exists
  exact ⟨R, lt_inf_iff.mpr ⟨hRX, hRY⟩⟩

private lemma exists_strictMono_ae_quadVar_correlated
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W σX σY : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hσX : BrownianIntegrable ℱ P σX) (hσY : BrownianIntegrable ℱ P σY)
    {T : ℝ≥0} {N : ℕ → ℕ} {grid : ∀ m : ℕ, Fin (N m + 1) → ℝ≥0}
    (hgrid : ∀ m, IsGridPartition T (grid m))
    (hmesh : Tendsto (fun m ↦ (partitionMesh (grid m) : ℝ)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P,
      ∃ (hgX : ∀ S : ℝ≥0, IntegrableOn (fun s ↦ (σX s ω) ^ 2) (Ioc 0 S) nnvolume)
        (hgY : ∀ S : ℝ≥0, IntegrableOn (fun s ↦ (σY s ω) ^ 2) (Ioc 0 S) nnvolume)
        (hgP : ∀ S : ℝ≥0, IntegrableOn (fun s ↦ (σX s ω + σY s ω) ^ 2) (Ioc 0 S) nnvolume)
        (hgM : ∀ S : ℝ≥0, IntegrableOn (fun s ↦ (σX s ω - σY s ω) ^ 2) (Ioc 0 S) nnvolume),
        HasPathwiseQuadVarAlong (fun r ↦ hW.itoIntegral σX r.toNNReal ω)
          (densityStieltjes (fun _ ↦ sq_nonneg _) hgX) 0 T atTop
          (fun m k ↦ (grid (φ m) k : ℝ)) ∧
        HasPathwiseQuadVarAlong (fun r ↦ hW.itoIntegral σY r.toNNReal ω)
          (densityStieltjes (fun _ ↦ sq_nonneg _) hgY) 0 T atTop
          (fun m k ↦ (grid (φ m) k : ℝ)) ∧
        HasPathwiseQuadVarAlong
          (fun r ↦ hW.itoIntegral σX r.toNNReal ω + hW.itoIntegral σY r.toNNReal ω)
          (densityStieltjes (fun _ ↦ sq_nonneg _) hgP) 0 T atTop
          (fun m k ↦ (grid (φ m) k : ℝ)) ∧
        HasPathwiseQuadVarAlong
          (fun r ↦ hW.itoIntegral σX r.toNNReal ω - hW.itoIntegral σY r.toNNReal ω)
          (densityStieltjes (fun _ ↦ sq_nonneg _) hgM) 0 T atTop
          (fun m k ↦ (grid (φ m) k : ℝ)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let σP : ℝ≥0 → Ω → ℝ := fun s ω ↦ σX s ω + σY s ω
  let σM : ℝ≥0 → Ω → ℝ := fun s ω ↦ σX s ω - σY s ω
  have hσP : BrownianIntegrable ℱ P σP := hσX.add hσY
  have hσM : BrownianIntegrable ℱ P σM := by
    have h := hσX.add (hσY.const_mul (-1))
    rwa [show (fun s ω ↦ σX s ω + (-1 : ℝ) * σY s ω) = σM by ext s ω; dsimp [σM]; ring] at h
  have hmesh_min {M : ℕ → ℕ} {ρ : ∀ m, Fin (M m + 1) → ℝ≥0} (hρ : ∀ m, IsGridPartition T (ρ m))
      (hm : Tendsto (fun m ↦ (partitionMesh (ρ m) : ℝ)) atTop (𝓝 0)) (u : ℝ≥0) :
      Tendsto (fun m ↦ (partitionMesh (fun k ↦ min (ρ m k) u) : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ NNReal.coe_nonneg _)
      (fun m ↦ NNReal.coe_le_coe.mpr (partitionMesh_min_le (hρ m).monotone u)) hm
  have hqv_step {M : ℕ → ℕ} {ρ : ∀ m, Fin (M m + 1) → ℝ≥0} (hρ : ∀ m, IsGridPartition T (ρ m))
      (hm : Tendsto (fun m ↦ (partitionMesh (ρ m) : ℝ)) atTop (𝓝 0)) {H : ℝ≥0 → Ω → ℝ}
      (hH : BrownianIntegrable ℱ P H) :=
    exists_strictMono_ae_hasPathwiseQuadVarAlong_of_tendstoInMeasure
      (hW.ae_continuous_itoIntegral hc hH) (fun _ _ ↦ sq_nonneg _)
      hH.locallyBrownianIntegrable.ae_integrableOn_sq hρ hm fun u hu ↦ by
        simpa only [itoQuadVar_def] using hW.tendstoInMeasure_covariationSum_itoIntegral hc hH
          (fun m ↦ isGridPartition_min hu (hρ m)) (hmesh_min hρ hm u)
  obtain ⟨φ₁, hφ₁, hqvX⟩ := hqv_step hgrid hmesh hσX
  obtain ⟨φ₂, hφ₂, hqvY⟩ := hqv_step (fun m ↦ hgrid (φ₁ m)) (hmesh.comp hφ₁.tendsto_atTop) hσY
  have hg₂ (m : ℕ) := hgrid (φ₁ (φ₂ m))
  have hm₂ := (hmesh.comp hφ₁.tendsto_atTop).comp hφ₂.tendsto_atTop
  obtain ⟨φ₃, hφ₃, hqvP⟩ := hqv_step hg₂ hm₂ hσP
  obtain ⟨φ₄, hφ₄, hqvM⟩ := hqv_step (fun m ↦ hg₂ (φ₃ m)) (hm₂.comp hφ₃.tendsto_atTop) hσM
  refine ⟨fun m ↦ φ₁ (φ₂ (φ₃ (φ₄ m))), hφ₁.comp (hφ₂.comp (hφ₃.comp hφ₄)), ?_⟩
  filter_upwards [hqvX, hqvY, hqvP, hqvM, hW.itoIntegral_add_indist hc hσX hσY,
    hW.itoIntegral_sub_indist hc hσX hσY] with
    ω ⟨hgX, h1⟩ ⟨hgY, h2⟩ ⟨hgP, h3⟩ ⟨hgM, h4⟩ hadd hsub
  exact ⟨hgX, hgY, hgP, hgM,
    hasPathwiseQuadVarAlong_comp_nat h1 (hφ₂.comp (hφ₃.comp hφ₄)),
    hasPathwiseQuadVarAlong_comp_nat h2 (hφ₃.comp hφ₄),
    hasPathwiseQuadVarAlong_congr_Icc (hasPathwiseQuadVarAlong_comp_nat h3 hφ₄)
      (fun r _ ↦ hadd r.toNNReal),
    hasPathwiseQuadVarAlong_congr_Icc h4 (fun r _ ↦ hsub r.toNNReal)⟩

private lemma integrableOn_continuousOn_mul_Iic {g h : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hg : ContinuousOn g (Icc 0 t)) (hh : IntegrableOn h (Iic t) nnvolume) :
    IntegrableOn (fun s ↦ g s * h s) (Iic t) nnvolume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine (hh.norm.const_mul C).mono'
    (((hg.mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable measurableSet_Iic).mul
      hh.aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs⟩) (abs_nonneg _))

private lemma integrableOn_ito_2d_corr_drift {gx gy gxx gxy gyy bX bY σX σY : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hgx : ContinuousOn gx (Icc 0 t)) (hgy : ContinuousOn gy (Icc 0 t))
    (hgxx : ContinuousOn gxx (Icc 0 t)) (hgxy : ContinuousOn gxy (Icc 0 t))
    (hgyy : ContinuousOn gyy (Icc 0 t))
    (hbX : IntegrableOn bX (Iic t) nnvolume) (hbY : IntegrableOn bY (Iic t) nnvolume)
    (hσX : IntegrableOn (fun s ↦ (σX s) ^ 2) (Ioc 0 t) nnvolume)
    (hσY : IntegrableOn (fun s ↦ (σY s) ^ 2) (Ioc 0 t) nnvolume)
    (hσXY : IntegrableOn (fun s ↦ σX s * σY s) (Ioc 0 t) nnvolume) :
    IntegrableOn (fun s ↦ gx s * bX s) (Iic t) nnvolume ∧
      IntegrableOn (fun s ↦ gy s * bY s) (Iic t) nnvolume ∧
      IntegrableOn (fun s ↦ (1 / 2) * gxx s * (σX s) ^ 2) (Iic t) nnvolume ∧
      IntegrableOn (fun s ↦ (1 / 2) * gyy s * (σY s) ^ 2) (Iic t) nnvolume ∧
      IntegrableOn (fun s ↦ gxy s * (σX s * σY s)) (Iic t) nnvolume := by
  refine ⟨integrableOn_continuousOn_mul_Iic hgx hbX, integrableOn_continuousOn_mul_Iic hgy hbY,
    ?_, ?_, integrableOn_continuousOn_mul_Iic hgxy ((integrableOn_Iic_iff_Ioc t).mpr hσXY)⟩
  · simpa only [IntegrableOn, mul_assoc] using
      ((integrableOn_continuousOn_mul_Iic hgxx ((integrableOn_Iic_iff_Ioc t).mpr hσX)) :
        Integrable _ _).const_mul (1 / 2 : ℝ)
  · simpa only [IntegrableOn, mul_assoc] using
      ((integrableOn_continuousOn_mul_Iic hgyy ((integrableOn_Iic_iff_Ioc t).mpr hσY)) :
        Integrable _ _).const_mul (1 / 2 : ℝ)

private lemma ae_continuousOn_ito_rhs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M d : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (hd : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ d s ω) (Iic T) nnvolume) :
    ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ M t ω + ∫ s in Iic t, d s ω ∂nnvolume) (Icc 0 T) := by
  filter_upwards [hMc, hd] with ω hcM hdω
  have h := (continuousOn_and_boundedVariationOn_integral_Ioc
    ((integrableOn_Iic_iff_Ioc T).mp hdω)).1
  exact hcM.continuousOn.add (h.congr fun t ht ↦ by
    dsimp only; rw [min_eq_left ht.2, integral_Iic_eq_Ioc])

private lemma localItoIntegral_predictableLeftSample_bivariate_congr
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X Y σ : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Y s ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    hW.localItoIntegral
      (fun s ω' ↦ predictableLeftSample (fun u ω'' ↦ g (X u ω'', Y u ω'')) s ω' * σ s ω') ≡ᵐ[P]
    hW.localItoIntegral
      (fun s ω' ↦ g (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σ s ω') := by
  have hpredX := isStronglyPredictable_predictableLeftSample fun t ↦ (hX_ad t).stronglyMeasurable
  have hpredY := isStronglyPredictable_predictableLeftSample fun t ↦ (hY_ad t).stronglyMeasurable
  have hg_pred : IsStronglyPredictable ℱ
      (fun s ω ↦ g (predictableLeftSample X s ω, predictableLeftSample Y s ω)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact hg.stronglyMeasurable.comp_measurable (hpredX.measurable.prodMk hpredY.measurable)
  exact hW.localItoIntegral_congr_indist hc
    (hσ.mul_continuous_predictable
      (isStronglyPredictable_predictableLeftSample (X := fun u ω ↦ g (X u ω, Y u ω))
        fun u ↦ (hg.measurable.comp ((hX_ad u).prodMk (hY_ad u))).stronglyMeasurable)
      (by
        filter_upwards [hX_cont, hY_cont] with _ hcX hcY
        exact (hg.comp (hcX.prodMk hcY)).congr fun s ↦
          (predictableLeftSample_eq_of_continuous
            (X := fun u ω' ↦ g (X u ω', Y u ω')) (hg.comp (hcX.prodMk hcY)) s).symm))
    (hg_pred.mul hσ.isStronglyPredictable) fun _ ↦ by
      filter_upwards [hX_cont, hY_cont] with _ hcX hcY
      refine .of_forall fun s ↦ ?_
      rw [predictableLeftSample_eq_of_continuous (X := fun u ω' ↦ g (X u ω', Y u ω'))
        (hg.comp (hcX.prodMk hcY)) s, predictableLeftSample_eq_of_continuous hcX s,
        predictableLeftSample_eq_of_continuous hcY s]

private lemma locallyBrownianIntegrable_bivariate_continuous_mul
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X Y σ : ℝ≥0 → Ω → ℝ} {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ g (predictableLeftSample X s ω, predictableLeftSample Y s ω) * σ s ω) := by
  have hpredX := isStronglyPredictable_predictableLeftSample fun t ↦ (hX_ad t).stronglyMeasurable
  have hpredY := isStronglyPredictable_predictableLeftSample fun t ↦ (hY_ad t).stronglyMeasurable
  have hg_pred : IsStronglyPredictable ℱ
      (fun s ω ↦ g (predictableLeftSample X s ω, predictableLeftSample Y s ω)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact hg.stronglyMeasurable.comp_measurable (hpredX.measurable.prodMk hpredY.measurable)
  exact hσ.mul_continuous_predictable hg_pred (by
    filter_upwards [hX_cont, hY_cont] with ω hcX hcY
    exact (hg.comp (hcX.prodMk hcY)).congr fun s ↦ by
      dsimp only [Function.comp_apply]
      rw [predictableLeftSample_eq_of_continuous hcX s,
        predictableLeftSample_eq_of_continuous hcY s])

private lemma locallyBrownianIntegrable_partial_fst_comp_mul
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X Y σ : ℝ≥0 → Ω → ℝ} {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ deriv (fun u ↦ F (u, predictableLeftSample Y s ω))
        (predictableLeftSample X s ω) * σ s ω) :=
  locallyBrownianIntegrable_bivariate_continuous_mul
    (contDiff_partial1 (n := 1) hF).continuous hX_ad hX_cont hY_ad hY_cont hσ

private lemma locallyBrownianIntegrable_partial_snd_comp_mul
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X Y σ : ℝ≥0 → Ω → ℝ} {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ deriv (fun v ↦ F (predictableLeftSample X s ω, v))
        (predictableLeftSample Y s ω) * σ s ω) :=
  locallyBrownianIntegrable_bivariate_continuous_mul
    (contDiff_partial2 (n := 1) hF).continuous hX_ad hX_cont hY_ad hY_cont hσ

private lemma pathwise_ito_2d_correlated_stopped {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) {t : ℝ≥0}
    {X Y MX MY σX σY σX_R σY_R bX bY : ℝ≥0 → ℝ} (IX IY : ℝ)
    {M : ℕ → ℕ} {τ : ∀ k, Fin (M k + 1) → ℝ} (hcX : Continuous X) (hcY : Continuous Y)
    (hbX : IntegrableOn bX (Iic t) nnvolume) (hbY : IntegrableOn bY (Iic t) nnvolume)
    (hσXsq : IntegrableOn (fun s ↦ (σX s) ^ 2) (Ioc 0 t) nnvolume)
    (hσYsq : IntegrableOn (fun s ↦ (σY s) ^ 2) (Ioc 0 t) nnvolume)
    (hσXY : IntegrableOn (fun s ↦ σX s * σY s) (Ioc 0 t) nnvolume)
    (hσX_eq : ∀ s ∈ Ioc 0 t, σX_R s = σX s) (hσY_eq : ∀ s ∈ Ioc 0 t, σY_R s = σY s)
    (hX_eq : ∀ s ≤ t, X s = X 0 + MX s + ∫ u in Iic s, bX u ∂nnvolume)
    (hY_eq : ∀ s ≤ t, Y s = Y 0 + MY s + ∫ u in Iic s, bY u ∂nnvolume)
    (hgX : ∀ S : ℝ≥0, IntegrableOn (fun s ↦ (σX_R s) ^ 2) (Ioc 0 S) nnvolume)
    (hgY : ∀ S : ℝ≥0, IntegrableOn (fun s ↦ (σY_R s) ^ 2) (Ioc 0 S) nnvolume)
    (hgP : ∀ S : ℝ≥0, IntegrableOn (fun s ↦ (σX_R s + σY_R s) ^ 2) (Ioc 0 S) nnvolume)
    (hgM : ∀ S : ℝ≥0, IntegrableOn (fun s ↦ (σX_R s - σY_R s) ^ 2) (Ioc 0 S) nnvolume)
    (hqvX : HasPathwiseQuadVarAlong (fun r ↦ MX r.toNNReal)
      (densityStieltjes (fun _ ↦ sq_nonneg _) hgX) 0 (t : ℝ) atTop τ)
    (hqvY : HasPathwiseQuadVarAlong (fun r ↦ MY r.toNNReal)
      (densityStieltjes (fun _ ↦ sq_nonneg _) hgY) 0 (t : ℝ) atTop τ)
    (hqvP : HasPathwiseQuadVarAlong (fun r ↦ MX r.toNNReal + MY r.toNNReal)
      (densityStieltjes (fun _ ↦ sq_nonneg _) hgP) 0 (t : ℝ) atTop τ)
    (hqvM : HasPathwiseQuadVarAlong (fun r ↦ MX r.toNNReal - MY r.toNNReal)
      (densityStieltjes (fun _ ↦ sq_nonneg _) hgM) 0 (t : ℝ) atTop τ)
    (hS : Tendsto (fun k ↦
      leftItoSum (fun r ↦ bivarPartial1 F (X r.toNNReal, Y r.toNNReal))
        (fun r ↦ X r.toNNReal) (τ k) +
      leftItoSum (fun r ↦ bivarPartial2 F (X r.toNNReal, Y r.toNNReal))
        (fun r ↦ Y r.toNNReal) (τ k)) atTop
      (𝓝 ((IX + ∫ s in Iic t, bivarPartial1 F (X s, Y s) * bX s ∂nnvolume) +
        (IY + ∫ s in Iic t, bivarPartial2 F (X s, Y s) * bY s ∂nnvolume)))) :
    F (X t, Y t) - F (X 0, Y 0) = IX + IY +
      ∫ s in Iic t, corrDrift F (X s) (Y s) (bX s) (bY s) (σX s) (σY s) ∂nnvolume := by
  obtain ⟨hFx1, hFy1, hFxx_cont, hFxy_cont, hFyy_cont⟩ := continuous_bivarPartials hF
  have hbX_ioc := (integrableOn_Iic_iff_Ioc t).mp hbX
  have hbY_ioc := (integrableOn_Iic_iff_Ioc t).mp hbY
  have hsemi {Z MZ bZ : ℝ≥0 → ℝ} {V : StieltjesFunction ℝ}
      (hbZ : IntegrableOn bZ (Ioc 0 t) nnvolume)
      (hZ_eq : ∀ s ≤ t, Z s = Z 0 + MZ s + ∫ u in Iic s, bZ u ∂nnvolume)
      (hqv : HasPathwiseQuadVarAlong (fun r ↦ MZ r.toNNReal) V 0 (t : ℝ) atTop τ) :
      HasPathwiseQuadVarAlong (fun r ↦ Z r.toNNReal) V 0 (t : ℝ) atTop τ := by
    have hAZ := continuousOn_and_bv_real_integral (Z 0) hbZ
    refine hasPathwiseQuadVarAlong_congr_Icc
      (hqv.add_of_boundedVariationOn t.coe_nonneg hAZ.1 hAZ.2) fun r hr ↦ ?_
    have hr_le := Real.toNNReal_le_iff_le_coe.mpr hr.2
    dsimp only [Pi.add_apply]; rw [hZ_eq r.toNNReal hr_le, min_eq_left hr_le, integral_Iic_eq_Ioc]
    ring
  have hqv_X := hsemi hbX_ioc hX_eq hqvX
  have hqv_Y := hsemi hbY_ioc hY_eq hqvY
  have hqv_P := hsemi (Z := X + Y) (MZ := MX + MY) (hbX_ioc.add hbY_ioc) (fun s hs ↦ by
    dsimp only [Pi.add_apply]; rw [hX_eq s hs, hY_eq s hs, integral_add
      (hbX.mono_set (Iic_subset_Iic.mpr hs)) (hbY.mono_set (Iic_subset_Iic.mpr hs))]; ring) hqvP
  have hqv_M := hsemi (Z := X - Y) (MZ := MX - MY) (hbX_ioc.sub hbY_ioc) (fun s hs ↦ by
    dsimp only [Pi.sub_apply]; rw [hX_eq s hs, hY_eq s hs, integral_sub
      (hbX.mono_set (Iic_subset_Iic.mpr hs)) (hbY.mono_set (Iic_subset_Iic.mpr hs))]; ring) hqvM
  have hpath := tendsto_leftItoSum_bivariate_comp_polarized t.coe_nonneg hqv_X hqv_Y hqv_P hqv_M hF
  have hcont_xy : ContinuousOn (fun r : ℝ ↦ bivarPartial12 F (X r.toNNReal, Y r.toNNReal))
      (Icc 0 (t : ℝ)) :=
    (hFxy_cont.comp ((hcX.prodMk hcY).comp continuous_real_toNNReal)).continuousOn
  rw [Real.toNNReal_coe, Real.toNNReal_zero,
    setIntegral_densityStieltjes_eq _ hgX t
      (h := fun r ↦ bivarPartial11 F (X r.toNNReal, Y r.toNNReal))
      (hFxx_cont.comp ((hcX.prodMk hcY).comp continuous_real_toNNReal)).continuousOn,
    setIntegral_densityStieltjes_eq _ hgP t hcont_xy,
    setIntegral_densityStieltjes_eq _ hgM t hcont_xy,
    setIntegral_densityStieltjes_eq _ hgY t
      (h := fun r ↦ bivarPartial22 F (X r.toNNReal, Y r.toNNReal))
      (hFyy_cont.comp ((hcX.prodMk hcY).comp continuous_real_toNNReal)).continuousOn] at hpath
  have heq := tendsto_nhds_unique hS hpath
  simp_rw [Real.toNNReal_coe] at heq
  have hmul_cont {h : ℝ≥0 → ℝ} (hh : IntegrableOn h (Ioc 0 t) nnvolume) :
      IntegrableOn (fun s ↦ bivarPartial12 F (X s, Y s) * h s) (Ioc 0 t) nnvolume :=
    (integrableOn_Iic_iff_Ioc t).mp <| integrableOn_continuousOn_mul_Iic
      (hFxy_cont.comp (hcX.prodMk hcY)).continuousOn ((integrableOn_Iic_iff_Ioc t).mpr hh)
  have hsqX : ∫ s in Ioc 0 t, bivarPartial11 F (X s, Y s) * (σX_R s) ^ 2 ∂nnvolume =
      ∫ s in Iic t, bivarPartial11 F (X s, Y s) * (σX s) ^ 2 ∂nnvolume :=
    (integral_Iic_eq_Ioc t).symm ▸ setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      rw [hσX_eq s hs]
  have hsqY : ∫ s in Ioc 0 t, bivarPartial22 F (X s, Y s) * (σY_R s) ^ 2 ∂nnvolume =
      ∫ s in Iic t, bivarPartial22 F (X s, Y s) * (σY s) ^ 2 ∂nnvolume :=
    (integral_Iic_eq_Ioc t).symm ▸ setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      rw [hσY_eq s hs]
  have hcross :
      ((∫ s in Ioc 0 t, bivarPartial12 F (X s, Y s) * (σX_R s + σY_R s) ^ 2 ∂nnvolume) -
       (∫ s in Ioc 0 t, bivarPartial12 F (X s, Y s) * (σX_R s - σY_R s) ^ 2 ∂nnvolume)) / 4 =
      ∫ s in Iic t, bivarPartial12 F (X s, Y s) * (σX s * σY s) ∂nnvolume := by
    rw [← integral_sub (hmul_cont (hgP t)) (hmul_cont (hgM t)), ← integral_div,
      integral_Iic_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [hσX_eq s hs, hσY_eq s hs]; ring
  obtain ⟨hI1, hI2, hI3, hI4, hI5⟩ := integrableOn_ito_2d_corr_drift
    (gx := fun s ↦ bivarPartial1 F (X s, Y s)) (gy := fun s ↦ bivarPartial2 F (X s, Y s))
    (gxx := fun s ↦ bivarPartial11 F (X s, Y s)) (gxy := fun s ↦ bivarPartial12 F (X s, Y s))
    (gyy := fun s ↦ bivarPartial22 F (X s, Y s))
    (hFx1.continuous.comp (hcX.prodMk hcY)).continuousOn
    (hFy1.continuous.comp (hcX.prodMk hcY)).continuousOn
    (hFxx_cont.comp (hcX.prodMk hcY)).continuousOn
    (hFxy_cont.comp (hcX.prodMk hcY)).continuousOn
    (hFyy_cont.comp (hcX.prodMk hcY)).continuousOn hbX hbY hσXsq hσYsq hσXY
  rw [hsqX, hcross, hsqY] at heq
  have ha1 := integral_add (((hI1.add hI2).add hI3).add hI4) hI5
  have ha2 := integral_add ((hI1.add hI2).add hI3) hI4
  have ha3 := integral_add (hI1.add hI2) hI3
  have ha4 := integral_add hI1 hI2
  dsimp only [Pi.add_apply] at ha1 ha2 ha3 ha4; dsimp only [corrDrift]
  rw [ha1, ha2, ha3, ha4,
    show ∫ s in Iic t, (1 / 2) * bivarPartial11 F (X s, Y s) * (σX s) ^ 2 ∂nnvolume =
      (1 / 2) * ∫ s in Iic t, bivarPartial11 F (X s, Y s) * (σX s) ^ 2 ∂nnvolume by
      simp_rw [mul_assoc]; exact integral_const_mul _ _,
    show ∫ s in Iic t, (1 / 2) * bivarPartial22 F (X s, Y s) * (σY s) ^ 2 ∂nnvolume =
      (1 / 2) * ∫ s in Iic t, bivarPartial22 F (X s, Y s) * (σY s) ^ 2 ∂nnvolume by
      simp_rw [mul_assoc]; exact integral_const_mul _ _]
  linarith

private lemma ito_formula_contDiff_correlated_fixed_time
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X Y σX σY bX bY : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (t : ℝ≥0)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Y s ω))
    (hσX : LocallyBrownianIntegrable ℱ P σX) (hσY : LocallyBrownianIntegrable ℱ P σY)
    (hbX : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bX s ω) (Iic t) nnvolume)
    (hbY : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bY s ω) (Iic t) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ s ≤ t,
      X s ω = X 0 ω + hW.localItoIntegral σX s ω + ∫ u in Iic s, bX u ω ∂nnvolume)
    (hY : ∀ᵐ ω ∂P, ∀ s ≤ t,
      Y s ω = Y 0 ω + hW.localItoIntegral σY s ω + ∫ u in Iic s, bY u ω ∂nnvolume) :
    (fun ω ↦ F (X t ω, Y t ω) - F (X 0 ω, Y 0 ω)) =ᵐ[P] fun ω ↦
      hW.localItoIntegral (fun s ω' ↦
        bivarPartial1 F (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σX s ω' +
        bivarPartial2 F (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σY s ω')
        t ω +
      ∫ s in Iic t, corrDrift F (X s ω) (Y s ω) (bX s ω) (bY s ω) (σX s ω) (σY s ω) ∂nnvolume := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨hFx1, hFy1, _, _, _⟩ := continuous_bivarPartials hF
  have hFx_cont := hFx1.continuous; have hFy_cont := hFy1.continuous
  have hGX_loc := locallyBrownianIntegrable_partial_fst_comp_mul hF hX_ad hX_cont hY_ad hY_cont hσX
  have hGY_loc := locallyBrownianIntegrable_partial_snd_comp_mul hF hX_ad hX_cont hY_ad hY_cont hσY
  have hSX := hW.tendstoInMeasure_dyadic_riemannIto_local hc
    (G := fun s ω ↦ bivarPartial1 F (X s ω, Y s ω))
    (fun s ↦ hFx_cont.measurable.comp ((hX_ad s).prodMk (hY_ad s)))
    (by filter_upwards [hX_cont, hY_cont] with _ hcX hcY; exact hFx_cont.comp (hcX.prodMk hcY))
    hX_ad hσX hbX hX
  have hSY := hW.tendstoInMeasure_dyadic_riemannIto_local hc
    (G := fun s ω ↦ bivarPartial2 F (X s ω, Y s ω))
    (fun s ↦ hFy_cont.measurable.comp ((hX_ad s).prodMk (hY_ad s)))
    (by filter_upwards [hX_cont, hY_cont] with _ hcX hcY; exact hFy_cont.comp (hcX.prodMk hcY))
    hY_ad hσY hbY hY
  have hS := tendstoInMeasure_add_real hSX hSY
  have hGX_eq := localItoIntegral_predictableLeftSample_bivariate_congr hW hc hFx_cont
    hX_ad hX_cont hY_ad hY_cont hσX
  have hGY_eq := localItoIntegral_predictableLeftSample_bivariate_congr hW hc hFy_cont
    hX_ad hX_cont hY_ad hY_cont hσY
  have hsum_ito := (hW.localItoIntegral_add_indist hc hGX_loc hGY_loc).ae_eq_eval t
  obtain ⟨ν, hν_st, hν_ev, hσX_bi, hσY_bi⟩ := exists_joint_localizing_stopping hσX hσY
  have hπ (m : ℕ) := isGridPartition_uniformNNRealGrid t m
  have hmesh : Tendsto (fun m ↦ (partitionMesh (uniformNNRealGrid t m) : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_zero] using
      NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid t)
  have hon_R (R : ℕ) : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < ν R ω →
      F (X t ω, Y t ω) - F (X 0 ω, Y 0 ω) =
        hW.localItoIntegral (fun s ω' ↦
          bivarPartial1 F (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σX s ω' +
          bivarPartial2 F (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σY s ω')
          t ω +
        ∫ s in Iic t, corrDrift F (X s ω) (Y s ω) (bX s ω) (bY s ω) (σX s ω) (σY s ω)
          ∂nnvolume := by
    obtain ⟨φ, hφ, hqv⟩ := exists_strictMono_ae_quadVar_correlated hW hc
      (hσX_bi R) (hσY_bi R) hπ hmesh
    obtain ⟨ψ, hψ, hS_ae⟩ := (hS.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
    filter_upwards [hX_cont, hY_cont, hbX, hbY, hX, hY, hσX.ae_integrableOn_sq,
      hσY.ae_integrableOn_sq, hσX.ae_integrableOn_mul hσY, hqv, hS_ae,
      hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hσX (hν_st R) (hσX_bi R),
      hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hσY (hν_st R) (hσY_bi R),
      hGX_eq.ae_eq_eval t, hGY_eq.ae_eq_eval t, hsum_ito] with
      ω hcX hcY hbXω hbYω hXω hYω hσXsq hσYsq hσXY ⟨hgX, hgY, hgP, hgM, hqvX, hqvY, hqvP, hqvM⟩
      hSω hstopX hstopY hGXeq hGYeq haddω htν
    have hres := pathwise_ito_2d_correlated_stopped hF
      (hW.localItoIntegral (fun s ω' ↦
        bivarPartial1 F (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σX s ω') t ω)
      (hW.localItoIntegral (fun s ω' ↦
        bivarPartial2 F (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σY s ω') t ω)
      (τ := fun k l ↦ (uniformNNRealGrid t (φ (ψ k)) l : ℝ))
      hcX hcY hbXω hbYω (hσXsq t) (hσYsq t) (hσXY t)
      (fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd ((WithTop.coe_le_coe.mpr hs.2).trans htν.le) h)
      (fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd ((WithTop.coe_le_coe.mpr hs.2).trans htν.le) h)
      (fun s hs ↦ by
        have hst := hstopX s
        rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hs).trans htν.le)] at hst
        exact (hXω s hs).trans (by rw [hst]))
      (fun s hs ↦ by
        have hst := hstopY s
        rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hs).trans htν.le)] at hst
        exact (hYω s hs).trans (by rw [hst]))
      hgX hgY hgP hgM
      (hasPathwiseQuadVarAlong_comp_nat hqvX hψ) (hasPathwiseQuadVarAlong_comp_nat hqvY hψ)
      (hasPathwiseQuadVarAlong_comp_nat hqvP hψ) (hasPathwiseQuadVarAlong_comp_nat hqvM hψ) (by
        rw [← hGXeq, ← hGYeq]; refine hSω.congr fun k ↦ ?_; dsimp only [Function.comp_apply]
        rw [leftItoSum_def, leftItoSum_def,
          ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
        congr 1 <;> refine Finset.sum_congr rfl fun l _ ↦ ?_ <;>
          simp only [bivarPartial1, bivarPartial2, Real.toNNReal_coe, uniformNNRealGrid_apply,
            Fin.val_castSucc, Fin.val_succ])
    rw [hres]; dsimp only [bivarPartial1, bivarPartial2]
    dsimp only [Pi.add_apply] at haddω; rw [← haddω]; rfl
  filter_upwards [hν_ev t, ae_all_iff.mpr hon_R] with _ ⟨R, hR⟩ hon; exact hon R hR

namespace TauCeti.Probability.IsFilteredPreBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- **Global correlated 2D `C²(ℝ × ℝ)` Itô formula** for two continuous Brownian semimartingales
`X, Y` driven by a single filtered pre-Brownian motion `W` on a raw filtration `ℱ`: simultaneous
`P`-almost-sure identity for all `t ≤ T`, including `∂₂∂₁ F(X_s, Y_s) σX_s σY_s`. -/
theorem ito_formula_contDiff_correlated (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) {T : ℝ≥0} {X Y σX σY bX bY : ℝ≥0 → Ω → ℝ}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hσX : LocallyBrownianIntegrable ℱ P σX) (hσY : LocallyBrownianIntegrable ℱ P σY)
    (hbX : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bX s ω) (Iic T) nnvolume)
    (hbY : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bY s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + hW.localItoIntegral σX t ω + ∫ s in Iic t, bX s ω ∂nnvolume)
    (hY : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Y t ω = Y 0 ω + hW.localItoIntegral σY t ω + ∫ s in Iic t, bY s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (X t ω, Y t ω) - F (X 0 ω, Y 0 ω) =
      hW.localItoIntegral (fun s ω' ↦
        deriv (fun u ↦ F (u, predictableLeftSample Y s ω'))
          (predictableLeftSample X s ω') * σX s ω' +
        deriv (fun v ↦ F (predictableLeftSample X s ω', v))
          (predictableLeftSample Y s ω') * σY s ω') t ω +
      ∫ s in Iic t,
        (deriv (fun u ↦ F (u, Y s ω)) (X s ω) * bX s ω +
         deriv (fun v ↦ F (X s ω, v)) (Y s ω) * bY s ω +
         (1 / 2) * deriv (fun u ↦ deriv (fun u' ↦ F (u', Y s ω)) u) (X s ω) * (σX s ω) ^ 2 +
         (1 / 2) * deriv (fun v ↦ deriv (fun v' ↦ F (X s ω, v')) v) (Y s ω) * (σY s ω) ^ 2 +
         deriv (fun v ↦ deriv (fun u ↦ F (u, v)) (X s ω)) (Y s ω) * (σX s ω * σY s ω))
        ∂nnvolume := by
  obtain ⟨hFx1, hFy1, hFxx_c, hFxy_c, hFyy_c⟩ := continuous_bivarPartials hF
  have hG_loc :=
    (locallyBrownianIntegrable_partial_fst_comp_mul hF hX_ad hX_cont hY_ad hY_cont hσX).add
      (locallyBrownianIntegrable_partial_snd_comp_mul hF hX_ad hX_cont hY_ad hY_cont hσY)
  have hd_int : ∀ᵐ ω ∂P, IntegrableOn
      (fun s ↦ corrDrift F (X s ω) (Y s ω) (bX s ω) (bY s ω) (σX s ω) (σY s ω))
      (Iic T) nnvolume := by
    filter_upwards [hX_cont, hY_cont, hbX, hbY, hσX.ae_integrableOn_sq, hσY.ae_integrableOn_sq,
      hσX.ae_integrableOn_mul hσY] with ω hcX hcY hbXω hbYω hσXsq hσYsq hσXY
    obtain ⟨h1, h2, h3, h4, h5⟩ := integrableOn_ito_2d_corr_drift
      (hFx1.continuous.comp (hcX.prodMk hcY)).continuousOn
      (hFy1.continuous.comp (hcX.prodMk hcY)).continuousOn
      (hFxx_c.comp (hcX.prodMk hcY)).continuousOn (hFxy_c.comp (hcX.prodMk hcY)).continuousOn
      (hFyy_c.comp (hcX.prodMk hcY)).continuousOn hbXω hbYω (hσXsq T) (hσYsq T) (hσXY T)
    exact (((h1.add h2).add h3).add h4).add h5
  have hfix (t : ℝ≥0) (ht : t ≤ T) :=
    ito_formula_contDiff_correlated_fixed_time hW hc hF t hX_ad hX_cont hY_ad hY_cont hσX hσY
      (hbX.mono fun _ h ↦ h.mono_set (Iic_subset_Iic.mpr ht))
      (hbY.mono fun _ h ↦ h.mono_set (Iic_subset_Iic.mpr ht))
      (hX.mono fun _ h s hs ↦ h s (hs.trans ht)) (hY.mono fun _ h s hs ↦ h s (hs.trans ht))
  exact ae_forall_Iic_of_rat_and_T
    (by filter_upwards [hX_cont, hY_cont] with _ hcX hcY
        exact ((hF.continuous.comp (hcX.prodMk hcY)).sub continuous_const).continuousOn)
    (ae_continuousOn_ito_rhs (hW.ae_continuous_localItoIntegral hc hG_loc) hd_int)
    (hfix T le_rfl) (hfix 0 zero_le) fun q hq ↦ hfix ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)

/-- **Zero-diffusion base case (classical chain rule reduction)**: when `σX = 0` and `σY = 0`,
`ito_formula_contDiff_correlated` reduces to the deterministic bivariate chain rule. -/
theorem ito_formula_contDiff_correlated_zero_diffusion (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) {T : ℝ≥0} {X Y bX bY : ℝ≥0 → Ω → ℝ}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hbX : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bX s ω) (Iic T) nnvolume)
    (hbY : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bY s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω = X 0 ω + ∫ s in Iic t, bX s ω ∂nnvolume)
    (hY : ∀ᵐ ω ∂P, ∀ t ≤ T, Y t ω = Y 0 ω + ∫ s in Iic t, bY s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (X t ω, Y t ω) - F (X 0 ω, Y 0 ω) =
      ∫ s in Iic t,
        (deriv (fun u ↦ F (u, Y s ω)) (X s ω) * bX s ω +
         deriv (fun v ↦ F (X s ω, v)) (Y s ω) * bY s ω) ∂nnvolume := by
  have hσ0 : LocallyBrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) :=
    locallyBrownianIntegrable_const_iff.mpr stronglyMeasurable_const
  have hX' : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + hW.localItoIntegral 0 t ω + ∫ s in Iic t, bX s ω ∂nnvolume := by
    filter_upwards [hX, hW.localItoIntegral_zero_indist hc] with ω hx h0 t ht; simp [h0 t, hx t ht]
  have hY' : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Y t ω = Y 0 ω + hW.localItoIntegral 0 t ω + ∫ s in Iic t, bY s ω ∂nnvolume := by
    filter_upwards [hY, hW.localItoIntegral_zero_indist hc] with ω hy h0 t ht; simp [h0 t, hy t ht]
  filter_upwards [hW.ito_formula_contDiff_correlated hc hF hX_ad hX_cont hY_ad hY_cont
      hσ0 hσ0 hbX hbY hX' hY', hW.localItoIntegral_zero_indist hc] with ω hito h0 t ht
  have h1 := hito t ht
  have hzero_fn : (fun s ω' ↦
      deriv (fun u ↦ F (u, predictableLeftSample Y s ω')) (predictableLeftSample X s ω') *
        (0 : ℝ≥0 → Ω → ℝ) s ω' +
      deriv (fun v ↦ F (predictableLeftSample X s ω', v)) (predictableLeftSample Y s ω') *
        (0 : ℝ≥0 → Ω → ℝ) s ω') = 0 := by ext s ω'; simp
  rw [hzero_fn, h0 t] at h1
  simpa only [Pi.zero_apply, zero_add, zero_pow two_ne_zero, mul_zero, add_zero] using h1

end TauCeti.Probability.IsFilteredPreBrownianReal

end GlobalCorrelatedIto
end
end
