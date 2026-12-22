module

public import PaperLib.Probability.StochasticCalculus.ItoFormula.Pathwise
public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.PathwiseStieltjes
public import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
public import TauCeti.Probability.BrownianMotion.UsualFiltration

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.StieltjesIntegral.PrefixSum
import PaperLib.Probability.StochasticCalculus.StieltjesIntegral.ProcessIntegral
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Probability.Finance.SimpleStrategy.Approximation

/-!
# Analytic and Dyadic Approximation Infrastructure for Multidimensional Itô Formulas

Supporting analytic, Stieltjes, predictable-regularization, ambient null-augmentation, and dyadic
Riemann–Itô approximation infrastructure for
`PaperLib.Probability.StochasticCalculus.MultidimItoFormula`:

1. **Smooth compact-neighborhood extension and open exhaustions**:
   `exists_contDiff_two_eq_on_open_nhds_of_isCompact`, `openExhaustion`, and its basic properties.
2. **Bivariate second-order Taylor and deterministic Föllmer–Itô convergence**:
   `contDiff_partial1`, `contDiff_partial2`, and
   `tendsto_leftItoSum_bivariate_comp_of_cross_zero`.
3. **Stieltjes density bridge & bounded variation of Lebesgue integrals**:
   `densityStieltjes`, `setIntegral_densityStieltjes_eq`, and
   `continuousOn_and_boundedVariationOn_integral_Ioc`.
4. **Predictable left-sample regularization and ambient null-augmentation invariance**:
   `predictableLeftSample`, `TauCeti.LocallyBrownianIntegrable.mul_continuous_predictable`,
   `itoIntegral_ambientNullAugmentation_indist`,
   `localItoIntegral_ambientNullAugmentation_indist`, and
   `exists_continuous_adapted_ambientNullAugmentation`.
5. **Riemann–Itô `L²` convergence and pathwise QV subsequence extraction**:
   `TauCeti.Probability.IsFilteredPreBrownianReal.tendsto_eLpNorm_leftItoSum_itoIntegral`,
   `exists_strictMono_ae_forall_countable`, `tendstoInMeasure_of_increasing_events`,
   `hasPathwiseQuadVarAlong_of_clipped_covariationSum`, and
   `exists_strictMono_ae_hasPathwiseQuadVarAlong_of_tendstoInMeasure`.

## Main declarations

* `ProbabilityTheory.exists_contDiff_two_eq_on_open_nhds_of_isCompact`,
  `ProbabilityTheory.openExhaustion`,
  `ProbabilityTheory.tendsto_leftItoSum_bivariate_comp_of_cross_zero`.
* `ProbabilityTheory.densityStieltjes`, `ProbabilityTheory.setIntegral_densityStieltjes_eq`.
* `ProbabilityTheory.predictableLeftSample`,
  `TauCeti.LocallyBrownianIntegrable.mul_continuous_predictable`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.itoIntegral_ambientNullAugmentation_indist`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.localItoIntegral_ambientNullAugmentation_indist`,
  `ProbabilityTheory.exists_continuous_adapted_ambientNullAugmentation`.
* `TauCeti.Probability.IsFilteredPreBrownianReal.tendsto_eLpNorm_leftItoSum_itoIntegral`,
  `ProbabilityTheory.exists_strictMono_ae_forall_countable`,
  `ProbabilityTheory.tendstoInMeasure_of_increasing_events`,
  `ProbabilityTheory.hasPathwiseQuadVarAlong_of_clipped_covariationSum`,
  `ProbabilityTheory.exists_strictMono_ae_hasPathwiseQuadVarAlong_of_tendstoInMeasure`.

## References

* Chiara Amorino, Jacek Malecki, Radomyra Shevchenko, *Drift parameter estimation for
  interacting particle systems with singular repulsion*, arXiv:2610.20090 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Smooth compact-neighborhood extension and bivariate second-order Taylor bounds -/

section SmoothExtensionAndTaylor

/-- For any open set `U` in a finite-dimensional real normed space `E` and any compact subset
`K ⊆ U`, every `C²` function `f` on `U` admits a globally `C²` function `g : E → ℝ` that agrees
with `f` on an open neighborhood `W ⊆ U` of `K`. -/
theorem exists_contDiff_two_eq_on_open_nhds_of_isCompact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f : E → ℝ} (hf : ContDiffOn ℝ 2 f U) :
    ∃ (W : Set E) (g : E → ℝ), IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧
      ContDiff ℝ 2 g ∧ ∀ x ∈ W, g x = f x := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨W, hW_open, hKW, hW_cl, hW_cpct⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨V, hV_open, hWV, hV_cl, -⟩ :=
    exists_open_between_and_isCompact_closure hW_cpct hU hW_cl
  obtain ⟨χ, hχ_smooth, -, hχ0, hχ1⟩ :=
    exists_contDiff_zero_iff_one_iff_of_isClosed (n := 2) hV_open.isClosed_compl
      isClosed_closure (disjoint_compl_left_iff_subset.mpr hWV)
  let g : E → ℝ := fun x ↦ if x ∈ U then χ x * f x else 0
  have hg_c2 : ContDiff ℝ 2 g := contDiff_iff_contDiffAt.mpr fun x ↦ by
    by_cases hxU : x ∈ U
    · exact ((hχ_smooth.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hxU)))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU.mem_nhds hxU) fun y hy ↦ ite_eq_left hy)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds fun hxV ↦ hxU (hV_cl hxV))
          fun y hy ↦ ?_)
      have h0 : χ y = 0 := (hχ0 y).mp fun hy' ↦ hy (subset_closure hy')
      by_cases hyU : y ∈ U <;> simp [g, hyU, h0]
  refine ⟨W, g, hW_open, hKW, subset_closure.trans hW_cl, hg_c2, fun x hxW ↦ ?_⟩
  simp [g, hW_cl (subset_closure hxW), (hχ1 x).mp (subset_closure hxW)]

/-- Exhaustion of an open set `U` by open sets `W n` with `closure (W n)` compact inside `U`. -/
def openExhaustion {E : Type*} [NormedAddCommGroup E] (U : Set E) (n : ℕ) : Set E := by
  classical
  exact if Uᶜ.Nonempty then
    Metric.ball 0 ((n : ℝ) + 1) ∩ {x | ((n : ℝ) + 1)⁻¹ < Metric.infDist x Uᶜ}
  else Metric.ball 0 ((n : ℝ) + 1)

/-- Definitional unfolding of `openExhaustion`. -/
theorem openExhaustion_def {E : Type*} [NormedAddCommGroup E] (U : Set E) (n : ℕ) :
    openExhaustion U n = by
      classical
      exact if Uᶜ.Nonempty then
        Metric.ball 0 ((n : ℝ) + 1) ∩ {x | ((n : ℝ) + 1)⁻¹ < Metric.infDist x Uᶜ}
      else Metric.ball 0 ((n : ℝ) + 1) := by classical rfl

/-- Each set in `openExhaustion U` is open. -/
theorem isOpen_openExhaustion {E : Type*} [NormedAddCommGroup E] (U : Set E) (n : ℕ) :
    IsOpen (openExhaustion U n) := by
  classical rw [openExhaustion_def]; split_ifs
  · exact Metric.isOpen_ball.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt Uᶜ))
  · exact Metric.isOpen_ball

/-- `openExhaustion U` is monotone in the exhaustion index `n`. -/
theorem monotone_openExhaustion {E : Type*} [NormedAddCommGroup E] (U : Set E) :
    Monotone (openExhaustion U) := by
  classical intro m n hmn x hx
  have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmn
  rw [openExhaustion_def] at hx ⊢; split_ifs at hx ⊢
  · exact ⟨Metric.ball_subset_ball hle hx.1, (inv_anti₀ (by positivity) hle).trans_lt hx.2⟩
  · exact Metric.ball_subset_ball hle hx

/-- In a finite-dimensional real normed space, `closure (openExhaustion U n)` is compact. -/
theorem isCompact_closure_openExhaustion {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (U : Set E) (n : ℕ) :
    IsCompact (closure (openExhaustion U n)) := by
  classical have : ProperSpace E := FiniteDimensional.proper ℝ E
  refine (isCompact_closedBall (0 : E) ((n : ℝ) + 1)).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ Metric.isClosed_closedBall)
  rw [openExhaustion_def]; split_ifs
  · exact fun _ hx ↦ Metric.ball_subset_closedBall hx.1
  · exact Metric.ball_subset_closedBall

/-- For an open set `U`, `closure (openExhaustion U n)` is contained in `U`. -/
theorem closure_openExhaustion_subset {E : Type*} [NormedAddCommGroup E] {U : Set E}
    (hU : IsOpen U) (n : ℕ) : closure (openExhaustion U n) ⊆ U := by
  classical rw [openExhaustion_def]; split_ifs with hne
  · intro x hx
    have hclosed : IsClosed (Metric.closedBall (0 : E) ((n : ℝ) + 1) ∩
        {y | ((n : ℝ) + 1)⁻¹ ≤ Metric.infDist y Uᶜ}) :=
      Metric.isClosed_closedBall.inter
        (isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ))
    have hsub : Metric.ball (0 : E) ((n : ℝ) + 1) ∩ {y | ((n : ℝ) + 1)⁻¹ < Metric.infDist y Uᶜ} ⊆
        Metric.closedBall (0 : E) ((n : ℝ) + 1) ∩ {y | ((n : ℝ) + 1)⁻¹ ≤ Metric.infDist y Uᶜ} :=
      fun _ hy ↦ ⟨Metric.ball_subset_closedBall hy.1, le_of_lt (α := ℝ) hy.2⟩
    have hx' := closure_minimal hsub hclosed hx
    exact not_not.mp ((hU.isClosed_compl.notMem_iff_infDist_pos hne).mpr
      (lt_of_lt_of_le (by positivity) hx'.2))
  · rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hne; rw [hne]; exact subset_univ _

/-- Every point of an open set `U` belongs to `openExhaustion U n` for some `n : ℕ`. -/
theorem mem_openExhaustion_eventually {E : Type*} [NormedAddCommGroup E] {U : Set E}
    (hU : IsOpen U) {x : E} (hx : x ∈ U) : ∃ n, x ∈ openExhaustion U n := by
  classical simp only [openExhaustion_def]; split_ifs with hne
  · have hpos := (hU.isClosed_compl.notMem_iff_infDist_pos hne).mp (not_not.mpr hx)
    obtain ⟨n, hn⟩ := exists_nat_gt (max (dist x 0) (Metric.infDist x Uᶜ)⁻¹)
    have hn1 : max (dist x 0) (Metric.infDist x Uᶜ)⁻¹ < (n : ℝ) + 1 := by linarith
    refine ⟨n, (le_max_left _ _).trans_lt hn1, ?_⟩
    change ((n : ℝ) + 1)⁻¹ < Metric.infDist x Uᶜ
    rw [inv_lt_comm₀ (by positivity) hpos]; exact (le_max_right _ _).trans_lt hn1
  · obtain ⟨n, hn⟩ := exists_nat_gt (dist x 0); exact ⟨n, by dsimp [Metric.ball]; linarith⟩

private lemma second_order_lagrange_step_local {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {x y : ℝ}
    (hne : x ≠ y) :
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

/-- First-coordinate partial derivative of a `C^{n+1}` function on `ℝ × ℝ` is `C^n`. -/
theorem contDiff_partial1 {F : ℝ × ℝ → ℝ} {n : ℕ} (hF : ContDiff ℝ (n + 1) F) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ deriv (fun u ↦ F (u, p.2)) p.1) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun u ↦ F (u, p.2)) p.1) =
      fun p : ℝ × ℝ ↦ fderiv ℝ F p (1, 0) := by
    ext ⟨x, y⟩
    exact (HasFDerivAt.comp_hasDerivAt x
      ((hF.differentiable (by simp)).differentiableAt (x := (x, y))).hasFDerivAt
      (HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x y))).deriv
  rw [heq]; exact (hF.fderiv_right (m := n) (by norm_cast)).clm_apply contDiff_const

/-- Second-coordinate partial derivative of a `C^{n+1}` function on `ℝ × ℝ` is `C^n`. -/
theorem contDiff_partial2 {F : ℝ × ℝ → ℝ} {n : ℕ} (hF : ContDiff ℝ (n + 1) F) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ deriv (fun v ↦ F (p.1, v)) p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun v ↦ F (p.1, v)) p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ F p (0, 1) := by
    ext ⟨x, y⟩
    exact (HasFDerivAt.comp_hasDerivAt y
      ((hF.differentiable (by simp)).differentiableAt (x := (x, y))).hasFDerivAt
      (HasDerivAt.prodMk (hasDerivAt_const y x) (hasDerivAt_id y))).deriv
  rw [heq]; exact (hF.fderiv_right (m := n) (by norm_cast)).clm_apply contDiff_const

private lemma exists_pos_bivariate_taylor_bound_on_Icc {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    {a b c d ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Icc a b, ∀ x' ∈ Icc a b, ∀ y ∈ Icc c d, ∀ y' ∈ Icc c d,
      |x' - x| ≤ δ → |y' - y| ≤ δ →
      |F (x', y') - F (x, y) - deriv (fun u ↦ F (u, y)) x * (x' - x) -
        deriv (fun v ↦ F (x, v)) y * (y' - y) -
        (1 / 2) * deriv (fun u ↦ deriv (fun u' ↦ F (u', y)) u) x * (x' - x) ^ 2 -
        deriv (fun v ↦ deriv (fun u ↦ F (u, v)) x) y * (x' - x) * (y' - y) -
        (1 / 2) * deriv (fun v ↦ deriv (fun v' ↦ F (x, v')) v) y * (y' - y) ^ 2| ≤
        ε * ((x' - x) ^ 2 + (y' - y) ^ 2) := by
  let Fx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun u ↦ F (u, p.2)) p.1
  let Fy : ℝ × ℝ → ℝ := fun p ↦ deriv (fun v ↦ F (p.1, v)) p.2
  let Fxx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun u ↦ Fx (u, p.2)) p.1
  let Fxy : ℝ × ℝ → ℝ := fun p ↦ deriv (fun v ↦ Fx (p.1, v)) p.2
  let Fyy : ℝ × ℝ → ℝ := fun p ↦ deriv (fun v ↦ Fy (p.1, v)) p.2
  have hFx1 : ContDiff ℝ ((0 : ℕ) + 1) Fx := contDiff_partial1 (n := 1) hF
  have hFy1 : ContDiff ℝ ((0 : ℕ) + 1) Fy := contDiff_partial2 (n := 1) hF
  have hK : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ₁, hδ₁, hosc_xx⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hK.uniformContinuousOn_of_continuous
      (contDiff_partial1 hFx1).continuous.continuousOn) ε hε
  obtain ⟨δ₂, hδ₂, hosc_xy⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hK.uniformContinuousOn_of_continuous
      (contDiff_partial2 hFx1).continuous.continuousOn) ε hε
  obtain ⟨δ₃, hδ₃, hosc_yy⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hK.uniformContinuousOn_of_continuous
      (contDiff_partial2 hFy1).continuous.continuousOn) ε hε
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
  have h1 : |F (x', y') - F (x, y') - Fx (x, y') * (x' - x) -
      (1 / 2) * Fxx (x, y) * (x' - x) ^ 2| ≤ (ε / 2) * (x' - x) ^ 2 := by
    rcases eq_or_ne x x' with rfl | hne; · simp
    obtain ⟨ξ, hξ, hrem⟩ := second_order_lagrange_step_local
      (hF.comp (contDiff_id.prodMk contDiff_const) : ContDiff ℝ 2 (fun u ↦ F (u, y'))) hne
    obtain ⟨hξ_mem, hξx⟩ := hu hx hx' hξ hdx₁
    have hdist : dist (ξ, y') (x, y) ≤ δ₁ := by
      rw [Prod.dist_eq]
      exact max_le (by simpa [Real.dist_eq] using hξx) (by simpa [Real.dist_eq] using hdy₁)
    have ho : |Fxx (ξ, y') - Fxx (x, y)| ≤ ε := by
      simpa [Real.dist_eq] using hosc_xx (ξ, y') ⟨hξ_mem, hy'⟩ (x, y) ⟨hx, hy⟩ hdist
    change F (x', y') - F (x, y') - Fx (x, y') * (x' - x) - (1 / 2) * Fxx (x, y') * (x' - x) ^ 2 =
      (1 / 2) * (Fxx (ξ, y') - Fxx (x, y')) * (x' - x) ^ 2 at hrem
    rw [show F (x', y') - F (x, y') - Fx (x, y') * (x' - x) - (1 / 2) * Fxx (x, y) * (x' - x) ^ 2 =
      (1 / 2) * (Fxx (ξ, y') - Fxx (x, y)) * (x' - x) ^ 2 by linarith, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg (sq_nonneg (x' - x))]
    nlinarith [sq_nonneg (x' - x)]
  have h2 : |(Fx (x, y') - Fx (x, y)) * (x' - x) - Fxy (x, y) * (x' - x) * (y' - y)| ≤
      ε * (|x' - x| * |y' - y|) := by
    rcases eq_or_ne y y' with rfl | hne; · simp
    have hg : Differentiable ℝ (fun v ↦ Fx (x, v)) :=
      (hFx1.comp ((contDiff_const (c := x)).prodMk contDiff_id)).differentiable one_ne_zero
    obtain ⟨η, hη, hslope⟩ :
        ∃ η ∈ uIoo y y', Fxy (x, η) = (Fx (x, y') - Fx (x, y)) / (y' - y) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨η, hη, hm⟩ := exists_deriv_eq_slope _ hlt hg.continuous.continuousOn
          hg.differentiableOn
        exact ⟨η, by simpa [uIoo_of_lt hlt] using hη, hm⟩
      · obtain ⟨η, hη, hm⟩ := exists_deriv_eq_slope _ hgt hg.continuous.continuousOn
          hg.differentiableOn
        exact ⟨η, by simpa [uIoo_of_gt hgt] using hη, by dsimp [Fxy]; rw [hm]; field_simp; ring⟩
    obtain ⟨hη_mem, hηy⟩ := hu hy hy' hη hdy₂
    have hdist : dist (x, η) (x, y) ≤ δ₂ := by
      rw [Prod.dist_eq]; exact max_le (by simp [hδ₂.le]) (by simpa [Real.dist_eq] using hηy)
    have ho : |Fxy (x, η) - Fxy (x, y)| ≤ ε := by
      simpa [Real.dist_eq] using hosc_xy (x, η) ⟨hx, hη_mem⟩ (x, y) ⟨hx, hy⟩ hdist
    rw [show Fx (x, y') - Fx (x, y) = Fxy (x, η) * (y' - y) by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm)],
      show Fxy (x, η) * (y' - y) * (x' - x) - Fxy (x, y) * (x' - x) * (y' - y) =
        (Fxy (x, η) - Fxy (x, y)) * ((x' - x) * (y' - y)) by ring, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right ho (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have h3 : |F (x, y') - F (x, y) - Fy (x, y) * (y' - y) -
      (1 / 2) * Fyy (x, y) * (y' - y) ^ 2| ≤ (ε / 2) * (y' - y) ^ 2 := by
    rcases eq_or_ne y y' with rfl | hne; · simp
    obtain ⟨ζ, hζ, hrem⟩ := second_order_lagrange_step_local
      (hF.comp (contDiff_const.prodMk contDiff_id) : ContDiff ℝ 2 (fun v ↦ F (x, v))) hne
    obtain ⟨hζ_mem, hζy⟩ := hu hy hy' hζ hdy₃
    have hdist : dist (x, ζ) (x, y) ≤ δ₃ := by
      rw [Prod.dist_eq]; exact max_le (by simp [hδ₃.le]) (by simpa [Real.dist_eq] using hζy)
    have ho : |Fyy (x, ζ) - Fyy (x, y)| ≤ ε := by
      simpa [Real.dist_eq] using hosc_yy (x, ζ) ⟨hx, hζ_mem⟩ (x, y) ⟨hx, hy⟩ hdist
    change F (x, y') - F (x, y) - Fy (x, y) * (y' - y) - (1 / 2) * Fyy (x, y) * (y' - y) ^ 2 =
      (1 / 2) * (Fyy (x, ζ) - Fyy (x, y)) * (y' - y) ^ 2 at hrem
    rw [hrem, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (sq_nonneg (y' - y))]
    nlinarith [sq_nonneg (y' - y)]
  have h_amgm : 2 * (|x' - x| * |y' - y|) ≤ (x' - x) ^ 2 + (y' - y) ^ 2 := by
    nlinarith [sq_nonneg (|x' - x| - |y' - y|), sq_abs (x' - x), sq_abs (y' - y)]
  change |F (x', y') - F (x, y) - Fx (x, y) * (x' - x) - Fy (x, y) * (y' - y) -
      (1 / 2) * Fxx (x, y) * (x' - x) ^ 2 - Fxy (x, y) * (x' - x) * (y' - y) -
      (1 / 2) * Fyy (x, y) * (y' - y) ^ 2| ≤ _
  rw [show F (x', y') - F (x, y) - Fx (x, y) * (x' - x) - Fy (x, y) * (y' - y) -
      (1 / 2) * Fxx (x, y) * (x' - x) ^ 2 - Fxy (x, y) * (x' - x) * (y' - y) -
      (1 / 2) * Fyy (x, y) * (y' - y) ^ 2 =
      ((F (x', y') - F (x, y') - Fx (x, y') * (x' - x) - (1 / 2) * Fxx (x, y) * (x' - x) ^ 2) +
        ((Fx (x, y') - Fx (x, y)) * (x' - x) - Fxy (x, y) * (x' - x) * (y' - y))) +
      (F (x, y') - F (x, y) - Fy (x, y) * (y' - y) - (1 / 2) * Fyy (x, y) * (y' - y) ^ 2) by ring]
  refine ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans ?_
  nlinarith [h1, h2, h3, h_amgm]

/-- Deterministic two-dimensional Föllmer–Itô formula for `F ∈ C²(ℝ × ℝ)` along a common partition
family `τ` where `X` has pathwise quadratic variation `V_X`, `Y` has pathwise quadratic variation
`V_Y`, and the weighted cross-variation sums vanish along `l`. -/
theorem tendsto_leftItoSum_bivariate_comp_of_cross_zero
    {X Y : ℝ → ℝ} {VX VY : StieltjesFunction ℝ} {a b : ℝ} (hab : a ≤ b)
    {κ : Type*} {l : Filter κ} {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hX : HasPathwiseQuadVarAlong X VX a b l τ) (hY : HasPathwiseQuadVarAlong Y VY a b l τ)
    (hcross : ∀ h : ℝ → ℝ, ContinuousOn h (Icc a b) →
      Tendsto (fun k ↦ ∑ i : Fin (N k), h (τ k i.castSucc) *
        ((X (τ k i.succ) - X (τ k i.castSucc)) * (Y (τ k i.succ) - Y (τ k i.castSucc))))
        l (𝓝 0))
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    Tendsto (fun k ↦
        leftItoSum (fun s ↦ deriv (fun u ↦ F (u, Y s)) (X s)) X (τ k) +
        leftItoSum (fun s ↦ deriv (fun v ↦ F (X s, v)) (Y s)) Y (τ k)) l
      (𝓝 (F (X b, Y b) - F (X a, Y a) -
        (1 / 2) * (∫ s in Ioc a b,
          deriv (fun u ↦ deriv (fun u' ↦ F (u', Y s)) u) (X s) ∂VX.measure) -
        (1 / 2) * (∫ s in Ioc a b,
          deriv (fun v ↦ deriv (fun v' ↦ F (X s, v')) v) (Y s) ∂VY.measure))) := by
  let Fx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun u ↦ F (u, p.2)) p.1
  let Fy : ℝ × ℝ → ℝ := fun p ↦ deriv (fun v ↦ F (p.1, v)) p.2
  let Fxx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun u ↦ Fx (u, p.2)) p.1
  let Fxy : ℝ × ℝ → ℝ := fun p ↦ deriv (fun v ↦ Fx (p.1, v)) p.2
  let Fyy : ℝ × ℝ → ℝ := fun p ↦ deriv (fun v ↦ Fy (p.1, v)) p.2
  have htotX := hX.tendsto_covariationSum_self hab
  have htotY := hY.tendsto_covariationSum_self hab
  obtain ⟨hX_cont, -, ⟨hτ_mono, hτ_zero, hτ_last⟩, ⟨δ, hmesh, hδ⟩, hqvX⟩ :=
    hasPathwiseQuadVarAlong_iff.mp hX
  obtain ⟨hY_cont, -, -, -, hqvY⟩ := hasPathwiseQuadVarAlong_iff.mp hY
  have hmem (k : κ) (j : Fin (N k + 1)) : τ k j ∈ Icc a b :=
    ⟨hτ_zero k ▸ hτ_mono k (Fin.zero_le j), hτ_last k ▸ hτ_mono k (Fin.le_last j)⟩
  obtain ⟨CX, hCX⟩ := isCompact_Icc.exists_bound_of_continuousOn hX_cont
  obtain ⟨CY, hCY⟩ := isCompact_Icc.exists_bound_of_continuousOn hY_cont
  have hFx1 : ContDiff ℝ ((0 : ℕ) + 1) Fx := contDiff_partial1 (n := 1) hF
  have hFy1 : ContDiff ℝ ((0 : ℕ) + 1) Fy := contDiff_partial2 (n := 1) hF
  have hXY_cont : ContinuousOn (fun s ↦ (X s, Y s)) (Icc a b) := hX_cont.prodMk hY_cont
  let dX (k : κ) (i : Fin (N k)) : ℝ := X (τ k i.succ) - X (τ k i.castSucc)
  let dY (k : κ) (i : Fin (N k)) : ℝ := Y (τ k i.succ) - Y (τ k i.castSucc)
  let Z (k : κ) (i : Fin (N k)) : ℝ × ℝ := (X (τ k i.castSucc), Y (τ k i.castSucc))
  have hxx_lim : Tendsto (fun k ↦ ∑ i : Fin (N k), Fxx (Z k i) * dX k i ^ 2) l
      (𝓝 (∫ s in Ioc a b, Fxx (X s, Y s) ∂VX.measure)) :=
    hqvX _ ((contDiff_partial1 hFx1).continuous.comp_continuousOn hXY_cont)
  have hxy_lim : Tendsto (fun k ↦ ∑ i : Fin (N k), Fxy (Z k i) * (dX k i * dY k i)) l (𝓝 0) :=
    hcross _ ((contDiff_partial2 hFx1).continuous.comp_continuousOn hXY_cont)
  have hyy_lim : Tendsto (fun k ↦ ∑ i : Fin (N k), Fyy (Z k i) * dY k i ^ 2) l
      (𝓝 (∫ s in Ioc a b, Fyy (X s, Y s) ∂VY.measure)) :=
    hqvY _ ((contDiff_partial2 hFy1).continuous.comp_continuousOn hXY_cont)
  let R (k : κ) : ℝ := ∑ i : Fin (N k),
    (F (X (τ k i.succ), Y (τ k i.succ)) - F (Z k i) - Fx (Z k i) * dX k i - Fy (Z k i) * dY k i -
      (1 / 2) * Fxx (Z k i) * dX k i ^ 2 - Fxy (Z k i) * dX k i * dY k i -
      (1 / 2) * Fyy (Z k i) * dY k i ^ 2)
  have hR_zero : Tendsto R l (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let L : ℝ := (VX b - VX a + 1) + (VY b - VY a + 1)
    have hL_pos : 0 < L := by linarith [VX.mono hab, VY.mono hab]
    obtain ⟨η_F, hη_F, hrem⟩ := exists_pos_bivariate_taylor_bound_on_Icc hF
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
      leftItoSum (fun s ↦ Fx (X s, Y s)) X (τ k) + leftItoSum (fun s ↦ Fy (X s, Y s)) Y (τ k) =
      F (X b, Y b) - F (X a, Y a) - (1 / 2) * (∑ i : Fin (N k), Fxx (Z k i) * dX k i ^ 2) -
        (∑ i : Fin (N k), Fxy (Z k i) * (dX k i * dY k i)) -
        (1 / 2) * (∑ i : Fin (N k), Fyy (Z k i) * dY k i ^ 2) - R k := by
    have hsum_F : ∑ i : Fin (N k), (F (X (τ k i.succ), Y (τ k i.succ)) - F (Z k i)) =
        F (X b, Y b) - F (X a, Y a) := by
      simpa only [hτ_last k, hτ_zero k] using
        Fin.sum_univ_succ_sub_castSucc (fun j : Fin (N k + 1) ↦ F (X (τ k j), Y (τ k j)))
    rw [← hsum_F, leftItoSum_def, leftItoSum_def]; dsimp only [R, Z, dX, dY]
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib,
      ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  change Tendsto (fun k ↦ leftItoSum (fun s ↦ Fx (X s, Y s)) X (τ k) +
    leftItoSum (fun s ↦ Fy (X s, Y s)) Y (τ k)) l _
  simp_rw [htel]
  simpa only [sub_zero] using (((tendsto_const_nhds.sub (hxx_lim.const_mul (1 / 2))).sub
    hxy_lim).sub (hyy_lim.const_mul (1 / 2))).sub hR_zero

end SmoothExtensionAndTaylor

/-! ### Stieltjes density bridge and dyadic cell decomposition -/

section StieltjesAndDyadicCells

/-- Stieltjes function on `ℝ` associated with a nondecreasing continuous cumulative integral
`u ↦ ∫ s in Ioc 0 u, g s ∂nnvolume` (for nonnegative `g : ℝ≥0 → ℝ` integrable on every `Ioc 0 T`),
vanishing for `r ≤ 0`. -/
@[expose]
def densityStieltjes {g : ℝ≥0 → ℝ} (hg_nn : ∀ s, 0 ≤ g s)
    (hg_int : ∀ T : ℝ≥0, IntegrableOn g (Ioc 0 T) nnvolume) : StieltjesFunction ℝ where
  toFun r := ∫ s in Ioc 0 r.toNNReal, g s ∂nnvolume
  mono' _ r₂ hr := setIntegral_mono_set (hg_int r₂.toNNReal) (.of_forall hg_nn)
    (.of_forall (Ioc_subset_Ioc_right (Real.toNNReal_le_toNNReal hr)))
  right_continuous' _ := (((continuous_integral_Ioc_of_forall_integrable hg_int).comp
    continuous_real_toNNReal).continuousAt).continuousWithinAt

/-- Definitional unfolding of `densityStieltjes`. -/
theorem densityStieltjes_def {g : ℝ≥0 → ℝ} (hg_nn : ∀ s, 0 ≤ g s)
    (hg_int : ∀ T : ℝ≥0, IntegrableOn g (Ioc 0 T) nnvolume) :
    (densityStieltjes hg_nn hg_int : ℝ → ℝ) =
      fun r ↦ ∫ s in Ioc 0 r.toNNReal, g s ∂nnvolume := rfl

@[simp, grind =]
theorem densityStieltjes_apply {g : ℝ≥0 → ℝ} (hg_nn : ∀ s, 0 ≤ g s)
    (hg_int : ∀ T : ℝ≥0, IntegrableOn g (Ioc 0 T) nnvolume) (r : ℝ) :
    densityStieltjes hg_nn hg_int r = ∫ s in Ioc 0 r.toNNReal, g s ∂nnvolume := rfl

/-- `densityStieltjes hg_nn hg_int` is continuous on `ℝ`. -/
theorem continuous_densityStieltjes {g : ℝ≥0 → ℝ} (hg_nn : ∀ s, 0 ≤ g s)
    (hg_int : ∀ T : ℝ≥0, IntegrableOn g (Ioc 0 T) nnvolume) :
    Continuous (densityStieltjes hg_nn hg_int) :=
  (continuous_integral_Ioc_of_forall_integrable hg_int).comp continuous_real_toNNReal

private lemma exists_unique_grid_cell {N : ℕ} {π : Fin (N + 1) → ℝ≥0} {T : ℝ≥0}
    (hπ : IsGridPartition T π) {s : ℝ≥0} (hs : s ∈ Ioc 0 T) :
    ∃! i : Fin N, s ∈ Ioc (π i.castSucc) (π i.succ) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin N, s ∈ Ioc (π i.castSucc) (π i.succ) := by
    by_contra hnone; push Not at hnone
    have hlt_all : ∀ j : Fin (N + 1), π j < s := Fin.induction
      (by simpa [hπ.zero_eq] using hs.1) (fun i ih ↦ lt_of_not_ge fun hge ↦ hnone i ⟨ih, hge⟩)
    exact not_lt_of_ge hs.2 (by simpa [hπ.last_eq] using hlt_all (Fin.last N))
  refine ⟨i₀, hi₀, fun i hi ↦ by_contra fun hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (hi.2.trans (hπ.monotone (Fin.succ_le_castSucc_iff.mpr hlt))).not_gt hi₀.1
  · exact (hi₀.2.trans (hπ.monotone (Fin.succ_le_castSucc_iff.mpr hgt))).not_gt hi.1

private lemma tendsto_leftItoSum_stieltjes {V : StieltjesFunction ℝ} {T : ℝ≥0}
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 (T : ℝ))) :
    Tendsto (fun n : ℕ ↦ leftItoSum (fun s : ℝ≥0 ↦ h (s : ℝ)) (fun s : ℝ≥0 ↦ V (s : ℝ))
      (uniformNNRealGrid T n)) atTop (𝓝 (∫ r in Ioc 0 (T : ℝ), h r ∂V.measure)) := by
  have : IsFiniteMeasure (V.measure.restrict (Ioc 0 (T : ℝ))) :=
    ⟨by simp [StieltjesFunction.measure_Ioc]⟩
  let step (n : ℕ) (r : ℝ) : ℝ := ∑ i : Fin (2 ^ n),
    (Ioc (uniformNNRealGrid T n i.castSucc : ℝ) (uniformNNRealGrid T n i.succ : ℝ)).indicator
      (fun _ ↦ h (uniformNNRealGrid T n i.castSucc : ℝ)) r
  have hsum_eq (n : ℕ) : leftItoSum (fun s : ℝ≥0 ↦ h (s : ℝ)) (fun s : ℝ≥0 ↦ V (s : ℝ))
      (uniformNNRealGrid T n) = ∫ r in Ioc 0 (T : ℝ), step n r ∂V.measure := by
    rw [leftItoSum_def]; dsimp only [step]
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.indicator (integrable_const _) measurableSet_Ioc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hπ := isGridPartition_uniformNNRealGrid T n
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (Ioc_subset_Ioc
        (NNReal.coe_nonneg _) (NNReal.coe_le_coe.mpr (hπ.mem_Icc i.succ).2)),
      setIntegral_const, smul_eq_mul, Measure.real, StieltjesFunction.measure_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (V.mono (NNReal.coe_le_coe.mpr
        (hπ.monotone (Fin.castSucc_le_succ i))))), mul_comm]
  have hcell (n : ℕ) {r : ℝ} (hr : r ∈ Ioc 0 (T : ℝ)) : ∃! i : Fin (2 ^ n),
      r ∈ Ioc (uniformNNRealGrid T n i.castSucc : ℝ) (uniformNNRealGrid T n i.succ : ℝ) := by
    simpa [Set.mem_Ioc, Real.lt_toNNReal_iff_coe_lt, Real.toNNReal_le_iff_le_coe, hr.1.le] using
      exists_unique_grid_cell (isGridPartition_uniformNNRealGrid T n)
        ⟨Real.toNNReal_pos.mpr hr.1, Real.toNNReal_le_iff_le_coe.mpr hr.2⟩
  simp_rw [hsum_eq]; obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
    (fun _ ↦ Finset.aestronglyMeasurable_fun_sum _ fun _ _ ↦
      aestronglyMeasurable_const.indicator measurableSet_Ioc) (integrable_const C)
    (fun n ↦ (ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ ?_)
    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ ?_)
  · obtain ⟨i₀, hi₀, huniq⟩ := hcell n hr
    dsimp only [step]
    rw [sum_eq_single i₀ (fun i _ hne ↦ indicator_of_notMem (fun hi ↦ hne (huniq i hi)) _)
      (fun hc ↦ absurd (Finset.mem_univ i₀) hc), indicator_of_mem hi₀]
    exact hC _ ⟨NNReal.coe_nonneg _,
      NNReal.coe_le_coe.mpr ((isGridPartition_uniformNNRealGrid T n).mem_Icc i₀.castSucc).2⟩
  · have hmesh_lim : Tendsto (fun n : ℕ ↦ (T : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa [one_div_pow, div_eq_mul_inv] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).const_mul (T : ℝ)
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨η, hη, hh_at⟩ := Metric.continuousWithinAt_iff.mp
      (hh r (Ioc_subset_Icc_self hr)) ε hε
    filter_upwards [hmesh_lim.eventually (Iio_mem_nhds hη)] with n hn
    obtain ⟨i₀, hi₀, huniq⟩ := hcell n hr
    have hπ := isGridPartition_uniformNNRealGrid T n
    dsimp only [step]
    rw [sum_eq_single i₀ (fun i _ hne ↦ indicator_of_notMem (fun hi ↦ hne (huniq i hi)) _)
      (fun hc ↦ absurd (Finset.mem_univ i₀) hc), indicator_of_mem hi₀]
    refine hh_at ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr (hπ.mem_Icc i₀.castSucc).2⟩ ?_
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hi₀.1)]
    exact ((sub_le_sub_right hi₀.2 _).trans ((coe_sub_coe_le_partitionMesh hπ.monotone i₀).trans
      (by exact_mod_cast partitionMesh_uniformNNRealGrid_le T n))).trans_lt hn

/-- For any continuous `h : ℝ → ℝ` on `[0, T]`, integrating `h` against the Stieltjes measure of
`densityStieltjes hg_nn hg_int` on `Ioc 0 T` recovers `∫ s in Ioc 0 T, h s * g s ∂nnvolume`. -/
theorem setIntegral_densityStieltjes_eq {g : ℝ≥0 → ℝ} (hg_nn : ∀ s, 0 ≤ g s)
    (hg_int : ∀ T : ℝ≥0, IntegrableOn g (Ioc 0 T) nnvolume) (T : ℝ≥0)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 (T : ℝ))) :
    ∫ r in Ioc 0 (T : ℝ), h r ∂(densityStieltjes hg_nn hg_int).measure =
      ∫ s in Ioc 0 T, h (s : ℝ) * g s ∂nnvolume := by
  let V := densityStieltjes hg_nn hg_int
  have hlim1 := tendsto_leftItoSum_stieltjes (V := V) hh
  let Y : ℝ≥0 → Unit → ℝ := fun s _ ↦ h (s : ℝ)
  let A : ℝ≥0 → Unit → ℝ := fun s _ ↦ ∫ u in Ioc 0 s, g u ∂nnvolume
  have hA_eq (s : ℝ≥0) : V (s : ℝ) = A s () := by simp [V, A]
  have hm : MonotoneOn (fun s ↦ A s ()) (Icc 0 T) := fun _ _ u₂ _ hu ↦
    setIntegral_mono_set (hg_int u₂) (.of_forall hg_nn) (.of_forall (Ioc_subset_Ioc_right hu))
  have hlim2 := tendsto_leftItoSum_stieltjesProcessIntegral (Y := Y) (A := A) (ω := ())
    (hh.comp NNReal.continuous_coe.continuousOn fun s hs ↦
      ⟨NNReal.coe_nonneg s, NNReal.coe_le_coe.mpr hs.2⟩)
    (continuous_integral_Ioc_of_forall_integrable hg_int).continuousOn
    (hm.boundedVariationOn (C := A T ()) fun u hu ↦ by
      rw [abs_of_nonneg (integral_nonneg hg_nn)]; exact hm hu ⟨zero_le, le_rfl⟩ hu.2)
    (fun n ↦ (isGridPartition_uniformNNRealGrid T n).monotone)
    (fun n ↦ (isGridPartition_uniformNNRealGrid T n).zero_eq)
    (fun n ↦ (isGridPartition_uniformNNRealGrid T n).last_eq)
    (fun n i ↦ coe_sub_coe_le_partitionMesh (isGridPartition_uniformNNRealGrid T n).monotone i)
    (by simpa only [NNReal.coe_zero] using
      NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid T))
  simp_rw [hA_eq] at hlim1
  exact (tendsto_nhds_unique hlim1 hlim2).trans
    (stieltjesProcessIntegral_eq_integral_mul Y (b := fun s _ ↦ g s) (hg_int T) fun _ _ ↦ rfl)

end StieltjesAndDyadicCells

/-! ### Predictable left-sample regularization on raw filtrations -/

section PredictableRegularization

private def leftSampleGrid (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  ((⌈t * (n + 1)⌉₊ - 1 : ℕ) : ℝ≥0) / (n + 1)

private lemma leftSampleGrid_mem (n : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    t ∈ Ioc (leftSampleGrid n t) (leftSampleGrid n t + 1 / (n + 1)) := by
  have hn : (0 : ℝ≥0) < n + 1 := by positivity
  have hc : 1 ≤ ⌈t * (n + 1)⌉₊ := Nat.one_le_ceil_iff.mpr (mul_pos ht hn)
  have hh := (Nat.ceil_eq_iff (by omega : ⌈t * (n + 1)⌉₊ ≠ 0)).mp rfl
  refine ⟨(div_lt_iff₀ hn).mpr hh.1, ?_⟩
  rw [leftSampleGrid, ← add_div, le_div_iff₀ hn]
  exact (show ((⌈t * (n + 1)⌉₊ - 1 : ℕ) : ℝ≥0) + 1 = ⌈t * (n + 1)⌉₊ by
    exact_mod_cast Nat.sub_add_cancel hc).symm ▸ hh.2

private lemma leftSampleGrid_le (n : ℕ) (t : ℝ≥0) : leftSampleGrid n t ≤ t := by
  by_cases ht : t = 0
  · simp [ht, leftSampleGrid]
  · exact (leftSampleGrid_mem n (pos_iff_ne_zero.mpr ht)).1.le

private lemma tendsto_leftSampleGrid (t : ℝ≥0) :
    Tendsto (fun n ↦ leftSampleGrid n t) atTop (𝓝 t) :=
  NNReal.tendsto_coe.mp (tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    tendsto_const_nhds (fun n ↦ by
      by_cases ht : t = 0
      · simp only [ht, leftSampleGrid, zero_mul, Nat.ceil_zero, zero_tsub, Nat.cast_zero,
          zero_div, NNReal.coe_zero, zero_sub, neg_nonpos]; positivity
      · have h := (leftSampleGrid_mem n (pos_iff_ne_zero.mpr ht)).2
        rw [one_div] at h; exact sub_le_iff_le_add.mpr (by exact_mod_cast h))
    (fun n ↦ by exact_mod_cast leftSampleGrid_le n t))

/-- Canonical raw-filtration predictable left-sample regularization of a process `X : ℝ≥0 → Ω → E`,
defined by `limUnder atTop (fun n ↦ X (((⌈t * (n + 1)⌉₊ - 1 : ℕ) : ℝ≥0) / (n + 1)) ω)`. For any
`StronglyAdapted ℱ X` into a complete metrizable space, `predictableLeftSample X` is
`IsStronglyPredictable ℱ` on the raw filtration `ℱ` and agrees with `X` at every left-continuity
point of a sample path. -/
@[expose]
def predictableLeftSample {Ω E : Type*} [TopologicalSpace E] [Nonempty E]
    (X : ℝ≥0 → Ω → E) (t : ℝ≥0) (ω : Ω) : E :=
  limUnder atTop (fun n : ℕ ↦ X (((⌈t * (n + 1)⌉₊ - 1 : ℕ) : ℝ≥0) / (n + 1)) ω)

/-- Definitional unfolding of `predictableLeftSample`. -/
theorem predictableLeftSample_def {Ω E : Type*} [TopologicalSpace E] [Nonempty E]
    (X : ℝ≥0 → Ω → E) :
    predictableLeftSample X = fun (t : ℝ≥0) ω ↦
      limUnder atTop (fun n : ℕ ↦ X (((⌈t * (n + 1)⌉₊ - 1 : ℕ) : ℝ≥0) / (n + 1)) ω) := rfl

@[simp, grind =]
theorem predictableLeftSample_apply {Ω E : Type*} [TopologicalSpace E] [Nonempty E]
    (X : ℝ≥0 → Ω → E) (t : ℝ≥0) (ω : Ω) :
    predictableLeftSample X t ω =
      limUnder atTop (fun n : ℕ ↦ X (((⌈t * (n + 1)⌉₊ - 1 : ℕ) : ℝ≥0) / (n + 1)) ω) := rfl

/-- At any left-continuity point of `s ↦ X s ω` in a `T2Space`, `predictableLeftSample X t ω`
equals `X t ω`. -/
theorem predictableLeftSample_eq_of_continuousWithinAt {Ω E : Type*} [TopologicalSpace E]
    [T2Space E] [Nonempty E] {X : ℝ≥0 → Ω → E} {t : ℝ≥0} {ω : Ω}
    (hc : ContinuousWithinAt (fun s ↦ X s ω) (Iic t) t) :
    predictableLeftSample X t ω = X t ω :=
  (hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_leftSampleGrid t, .of_forall fun n ↦ leftSampleGrid_le n t⟩)).limUnder_eq

/-- On any continuous sample path `s ↦ X s ω` in a `T2Space`, `predictableLeftSample X t ω = X t ω`
for every `t : ℝ≥0`. -/
theorem predictableLeftSample_eq_of_continuous {Ω E : Type*} [TopologicalSpace E]
    [T2Space E] [Nonempty E] {X : ℝ≥0 → Ω → E} {ω : Ω} (hc : Continuous (fun s ↦ X s ω))
    (t : ℝ≥0) :
    predictableLeftSample X t ω = X t ω :=
  predictableLeftSample_eq_of_continuousWithinAt hc.continuousAt.continuousWithinAt

/-- `predictableLeftSample X` is `IsStronglyPredictable ℱ` on any raw filtration `ℱ` whenever `X`
is `StronglyAdapted ℱ` into a complete metrizable space. -/
theorem isStronglyPredictable_predictableLeftSample {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [TopologicalSpace.IsCompletelyMetrizableSpace E] [Nonempty E]
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → E} (hX : StronglyAdapted ℱ X) :
    IsStronglyPredictable ℱ (predictableLeftSample X) := by
  borelize E
  have hm (n : ℕ) :
      StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ X (leftSampleGrid n p.1) p.2) := by
    refine stronglyMeasurable_iff_measurable_separable.mpr ⟨fun A hA ↦ ?_,
      (TopologicalSpace.IsSeparable.iUnion fun k : ℕ ↦
        (hX (k / (n + 1))).isSeparable_range).mono fun _ ⟨p, hp⟩ ↦
        hp ▸ Set.mem_iUnion.mpr ⟨⌈p.1 * (n + 1)⌉₊ - 1, Set.mem_range_self p.2⟩⟩
    rw [show (fun p : ℝ≥0 × Ω ↦ X (leftSampleGrid n p.1) p.2) ⁻¹' A =
        ({0} ×ˢ (X 0 ⁻¹' A)) ∪ ⋃ k : ℕ,
          Ioc ((k : ℝ≥0) / (n + 1)) ((k + 1 : ℕ) / (n + 1)) ×ˢ (X (k / (n + 1)) ⁻¹' A) by
      ext p; simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
        Set.mem_iUnion]; constructor
      · intro hp; by_cases ht : p.1 = 0
        · exact Or.inl ⟨ht, by simpa [ht, leftSampleGrid] using hp⟩
        · refine Or.inr ⟨⌈p.1 * (n + 1)⌉₊ - 1, ?_, hp⟩
          convert leftSampleGrid_mem n (pos_iff_ne_zero.mpr ht) using 1
          simp only [leftSampleGrid, Nat.cast_add, Nat.cast_one, add_div, one_div]
      · rintro (⟨ht, hp⟩ | ⟨k, ht, hp⟩)
        · simpa [ht, leftSampleGrid] using hp
        · have hn : (0 : ℝ≥0) < n + 1 := by positivity
          have hc : ⌈p.1 * (n + 1)⌉₊ = k + 1 := (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).mpr
            (by simpa using And.intro ((div_lt_iff₀ hn).mp ht.1) ((le_div_iff₀ hn).mp ht.2))
          simpa [leftSampleGrid, hc] using hp]
    exact (measurableSet_predictable_singleton_bot_prod ((hX 0).measurable hA)).union
      (.iUnion fun k ↦ measurableSet_predictable_Ioc_prod _ _ ((hX _).measurable hA))
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact StronglyMeasurable.limUnder hm

end PredictableRegularization

end ProbabilityTheory

/-! ### Product local Brownian integrability -/

namespace TauCeti.LocallyBrownianIntegrable

/-- Multiplying a `LocallyBrownianIntegrable` integrand `σ` by a strongly predictable, `P`-a.s.
continuous process `g` preserves `LocallyBrownianIntegrable`. -/
theorem mul_continuous_predictable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {g σ : ℝ≥0 → Ω → ℝ}
    (hg_pred : IsStronglyPredictable ℱ g) (hg_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ g t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ g s ω * σ s ω) := by
  have hpred : IsStronglyPredictable ℱ (fun s ω ↦ g s ω * σ s ω) :=
    hg_pred.mul hσ.isStronglyPredictable
  refine ⟨hpred, ?_⟩
  filter_upwards [hg_cont, hσ.ae_memLp] with ω hcont hmem T
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hcont.continuousOn
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]
  have hmem' : MemLp (fun s ↦ σ s ω) 2 (nnvolume.restrict (Ioc 0 T)) := by
    simpa only [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def] using
      hmem T
  refine (hmem'.const_mul C).mono (((hpred.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
  have hCs : |g s ω| ≤ C := by simpa only [Real.norm_eq_abs] using hC s ⟨bot_le, hs.2⟩
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg ((abs_nonneg _).trans hCs)]
  exact mul_le_mul_of_nonneg_right hCs (abs_nonneg _)

/-- Multiplying a `LocallyBrownianIntegrable` integrand `σ` by an everywhere-continuous strongly
adapted process `g` preserves `LocallyBrownianIntegrable`. -/
theorem mul_continuous_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {g σ : ℝ≥0 → Ω → ℝ}
    (hg_sa : StronglyAdapted ℱ g) (hg_cont : ∀ ω, Continuous (fun t ↦ g t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ g s ω * σ s ω) :=
  hσ.mul_continuous_predictable (hg_sa.isStronglyPredictable_of_continuous hg_cont)
    (.of_forall hg_cont)

end TauCeti.LocallyBrownianIntegrable

/-! ### `L²` convergence of Riemann–Itô sums and pathwise quadratic variation along subsequences -/

section DyadicItoConvergence

/-- Multiplying a `BrownianIntegrable` integrand `σ` by `(Ioc u v).indicator` and a bounded
`ℱ u`-strongly measurable factor `a` preserves `BrownianIntegrable`. -/
theorem ProbabilityTheory.brownianIntegrable_indicator_Ioc_mul
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {σ : ℝ≥0 → Ω → ℝ} {a : Ω → ℝ} {u : ℝ≥0} (v : ℝ≥0)
    (ha_sm : StronglyMeasurable[ℱ u] a) {K : ℝ} (hK : 0 ≤ K) (ha_bdd : ∀ ω, |a ω| ≤ K)
    (hσ : BrownianIntegrable ℱ P σ) :
    BrownianIntegrable ℱ P (fun s ω ↦ (Ioc u v).indicator (fun _ ↦ a ω * σ s ω) s) := by
  classical
  have h1p : IsStronglyPredictable ℱ (fun s ω ↦ (Ioc u v).indicator (fun _ ↦ a ω) s) := by
    let τ : ℕ → ℝ≥0 := fun k ↦ if k = 0 then u else v
    rw [show (fun s ω ↦ (Ioc u v).indicator (fun _ ↦ a ω) s) = simpleHolding τ 1 (fun _ ↦ a) by
      ext s ω; simp [simpleHolding_def, τ]]
    exact isStronglyPredictable_simpleHolding fun j hj ↦ by
      have : j = 0 := Nat.lt_one_iff.mp hj; subst this; simpa [τ] using ha_sm
  have htp : IsStronglyPredictable ℱ
      (fun s ω ↦ (Ioc u v).indicator (fun _ ↦ a ω * σ s ω) s) := by
    rw [show (fun s ω ↦ (Ioc u v).indicator (fun _ ↦ a ω * σ s ω) s) =
        fun s ω ↦ (Ioc u v).indicator (fun _ ↦ a ω) s * σ s ω by
      ext s ω; by_cases h : s ∈ Ioc u v <;> simp [h]]
    exact h1p.mul hσ.isStronglyPredictable
  refine ⟨htp, fun S ↦ ((hσ.memLp S).const_mul K).mono
    (htp.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_)⟩
  change |(Ioc u v).indicator (fun _ ↦ a p.2 * σ p.1 p.2) p.1| ≤ |K * σ p.1 p.2|
  rw [abs_mul, abs_of_nonneg hK]
  by_cases h : p.1 ∈ Ioc u v
  · rw [indicator_of_mem h, abs_mul]; exact mul_le_mul_of_nonneg_right (ha_bdd p.2) (abs_nonneg _)
  · rw [indicator_of_notMem h, abs_zero]; positivity

/-- Associativity of `itoIntegral` with a bounded `ℱ u`-measurable prefactor on `(u, v]`:
`itoIntegral (1_{(u, v]} · a · σ) T =ᵐ[P] a · (itoIntegral σ v - itoIntegral σ u)` for
`u ≤ v ≤ T`. -/
theorem TauCeti.Probability.IsFilteredPreBrownianReal.itoIntegral_indicator_Ioc_mul_ae_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W σ : ℝ≥0 → Ω → ℝ} {a : Ω → ℝ} {u v T : ℝ≥0}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (huv : u ≤ v) (hvT : v ≤ T)
    (ha_sm : StronglyMeasurable[ℱ u] a) {K : ℝ} (hK : 0 ≤ K) (ha_bdd : ∀ ω, |a ω| ≤ K)
    (hσ : BrownianIntegrable ℱ P σ) :
    hW.itoIntegral (fun s ω ↦ (Ioc u v).indicator (fun _ ↦ a ω * σ s ω) s) T =ᵐ[P]
      fun ω ↦ a ω * (hW.itoIntegral σ v ω - hW.itoIntegral σ u ω) := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let G : ℝ≥0 → Ω → ℝ := fun s ω ↦ (Ioc u v).indicator (fun _ ↦ a ω * σ s ω) s
  have hG_bi := brownianIntegrable_indicator_Ioc_mul v ha_sm hK ha_bdd hσ
  obtain ⟨n₀, τ₀, c₀, C, -, hτ₀, hc₀, hb₀, herr₀⟩ := hσ.exists_seq_simpleHolding_tendsto_eLpNorm
  have hc₀₂ (m j : ℕ) (hj : j < n₀ m) : MemLp (c₀ m j) 2 P :=
    MemLp.of_bound ((hc₀ m j hj).mono (ℱ.le _)).aestronglyMeasurable (C m) (.of_forall (hb₀ m j hj))
  let τ₁ (m j : ℕ) : ℝ≥0 := min (max (τ₀ m j) u) v
  let c₁ (m j : ℕ) (ω : Ω) : ℝ := if τ₀ m j < v then a ω * c₀ m j ω else 0
  have hτ₁ (m : ℕ) : MonotoneOn (τ₁ m) (Set.Iic (n₀ m)) := fun _ hi _ hj hij ↦
    min_le_min_right v (max_le_max_right u ((hτ₀ m).monotoneOn hi hj hij))
  have hc₁ (m j : ℕ) (hj : j < n₀ m) : StronglyMeasurable[ℱ (τ₁ m j)] (c₁ m j) := by
    by_cases hlt : τ₀ m j < v
    · rw [show c₁ m j = fun ω ↦ a ω * c₀ m j ω by ext ω; simp [c₁, hlt]]
      let : MeasurableSpace Ω := ℱ (τ₁ m j)
      exact (ha_sm.mono (ℱ.mono (le_min (le_max_right _ _) huv))).mul
        ((hc₀ m j hj).mono (ℱ.mono (le_min (le_max_left _ _) hlt.le)))
    · rw [show c₁ m j = 0 by ext ω; simp [c₁, hlt]]; exact stronglyMeasurable_zero
  have hc₁₂ (m j : ℕ) (hj : j < n₀ m) : MemLp (c₁ m j) 2 P := by
    by_cases hlt : τ₀ m j < v
    · exact ((hc₀₂ m j hj).const_mul K).mono ((hc₁ m j hj).mono (ℱ.le _)).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          simp only [c₁, ite_eq_left hlt, Real.norm_eq_abs, abs_mul, abs_of_nonneg hK]
          exact mul_le_mul_of_nonneg_right (ha_bdd ω) (abs_nonneg _))
    · rw [show c₁ m j = 0 by ext ω; simp [c₁, hlt]]; exact MemLp.zero
  have hhold₁ (m : ℕ) (s : ℝ≥0) (ω : Ω) : simpleHolding (τ₁ m) (n₀ m) (c₁ m) s ω =
      (Ioc u v).indicator (fun _ ↦ a ω * simpleHolding (τ₀ m) (n₀ m) (c₀ m) s ω) s := by
    simp only [simpleHolding_def, τ₁, c₁]
    by_cases hs : s ∈ Ioc u v
    · rw [indicator_of_mem hs, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hm : s ∈ Ioc (min (max (τ₀ m j) u) v) (min (max (τ₀ m (j + 1)) u) v) ↔
          s ∈ Ioc (τ₀ m j) (τ₀ m (j + 1)) := by
        simp only [Set.mem_Ioc, min_lt_iff, le_min_iff, max_lt_iff, le_max_iff]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨(h1.resolve_right hs.2.not_gt).1, h2.resolve_right hs.1.not_ge⟩,
          fun ⟨h1, h2⟩ ↦ ⟨Or.inl ⟨h1, hs.1⟩, Or.inl h2, hs.2⟩⟩
      by_cases hj : s ∈ Ioc (τ₀ m j) (τ₀ m (j + 1))
      · rw [indicator_of_mem (hm.mpr hj), indicator_of_mem hj, ite_eq_left (hj.1.trans_le hs.2)]
      · rw [indicator_of_notMem (mt hm.mp hj), indicator_of_notMem hj, mul_zero]
    · rw [indicator_of_notMem hs]
      exact Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem
        (fun (hj : s ∈ Ioc (min (max (τ₀ m j) u) v) (min (max (τ₀ m (j + 1)) u) v)) ↦ hs
          ⟨(le_min (le_max_right _ _) huv).trans_lt hj.1, hj.2.trans (min_le_right _ _)⟩) _
  have hgains₁ (m : ℕ) (ω : Ω) : simpleGains (τ₁ m) (n₀ m) (c₁ m) W T ω =
      a ω * (simpleGains (τ₀ m) (n₀ m) (c₀ m) W v ω - simpleGains (τ₀ m) (n₀ m) (c₀ m) W u ω) := by
    simp only [simpleGains_def, τ₁, c₁, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hstep := (hτ₀ m).monotoneOn (Finset.mem_range.mp hj).le
      (Finset.mem_range.mp hj) (Nat.le_succ j)
    have hminT (x : ℝ≥0) : min (min (max x u) v) T = min (max x u) v :=
      min_eq_left ((min_le_right _ _).trans hvT)
    rw [hminT, hminT]
    by_cases hlt : τ₀ m j < v
    · rw [ite_eq_left hlt, mul_assoc]; congr 1
      rcases le_total (τ₀ m (j + 1)) u with h1 | h1
      · rw [max_eq_right h1, max_eq_right (hstep.trans h1), min_eq_left huv, min_eq_left h1,
          min_eq_left (hstep.trans h1), min_eq_left (h1.trans huv),
          min_eq_left ((hstep.trans h1).trans huv)]; ring
      · rcases le_total (τ₀ m j) u with h0 | h0
        · rw [max_eq_left h1, max_eq_right h0, min_eq_left huv, min_eq_right h1, min_eq_left h0,
            min_eq_left (h0.trans huv)]; ring
        · rw [max_eq_left h1, max_eq_left h0, min_eq_right h1, min_eq_right h0]; ring
    · rw [ite_eq_right hlt, zero_mul]
      have hge : v ≤ τ₀ m j := le_of_not_gt hlt
      rw [min_eq_right (hge.trans hstep), min_eq_right hge,
        min_eq_right (huv.trans (hge.trans hstep)), min_eq_right (huv.trans hge)]; ring
  have herr₁ : Tendsto (fun m ↦ eLpNorm
      (fun p ↦ simpleHolding (τ₁ m) (n₀ m) (c₁ m) p.1 p.2 - G p.1 p.2) 2
        ((timeMeasure T).prod P)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [mul_zero] using
        ENNReal.Tendsto.const_mul (herr₀ T) (Or.inr (ENNReal.ofReal_ne_top (r := K))))
      (fun _ ↦ zero_le) fun m ↦ (eLpNorm_mono_ae (by
        simpa only [Pi.sub_def, Function.uncurry_def] using
          (((brownianIntegrable_simpleHolding (hc₁ m) (hc₁₂ m)).memLp_timeMeasure T).sub
            (hG_bi.memLp_timeMeasure T)).aestronglyMeasurable)
        (g := K • fun p : ℝ≥0 × Ω ↦ simpleHolding (τ₀ m) (n₀ m) (c₀ m) p.1 p.2 - σ p.1 p.2)
        (.of_forall fun p ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, hhold₁ m p.1 p.2, G, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg hK]
          by_cases hs : p.1 ∈ Ioc u v
          · rw [indicator_of_mem hs, indicator_of_mem hs, ← mul_sub, abs_mul]
            exact mul_le_mul_of_nonneg_right (ha_bdd p.2) (abs_nonneg _)
          · rw [indicator_of_notMem hs, indicator_of_notMem hs, sub_self, abs_zero]
            exact mul_nonneg hK (abs_nonneg _))).trans
        (by rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hK])
  have hRHS_lp : MemLp (fun ω ↦ a ω * (hW.itoIntegral σ v ω - hW.itoIntegral σ u ω)) 2 P :=
    (((hW.memLp_itoIntegral hc hσ v).sub (hW.memLp_itoIntegral hc hσ u)).const_mul K).mono
      (((ha_sm.mono (ℱ.le u)).mul (((hW.martingale_itoIntegral hc hσ).stronglyAdapted v).mono
        (ℱ.le v) |>.sub (((hW.martingale_itoIntegral hc hσ).stronglyAdapted u).mono
          (ℱ.le u)))).aestronglyMeasurable) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hK]
        exact mul_le_mul_of_nonneg_right (ha_bdd ω) (abs_nonneg _))
  have ht₂ : Tendsto (fun m ↦ eLpNorm (simpleGains (τ₁ m) (n₀ m) (c₁ m) W T -
      fun ω ↦ a ω * (hW.itoIntegral σ v ω - hW.itoIntegral σ u ω)) 2 P) atTop (𝓝 0) := by
    have hAB := ((hW.isBrownianItoIntegral_itoIntegral hc hσ).tendsto_simpleGains v n₀ τ₀ c₀
      (fun m ↦ (hτ₀ m).monotoneOn) hc₀ hc₀₂ (herr₀ v)).add
      ((hW.isBrownianItoIntegral_itoIntegral hc hσ).tendsto_simpleGains u n₀ τ₀ c₀
        (fun m ↦ (hτ₀ m).monotoneOn) hc₀ hc₀₂ (herr₀ u))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [mul_zero] using
        ENNReal.Tendsto.const_mul hAB (Or.inr (ENNReal.ofReal_ne_top (r := K))))
      (fun _ ↦ zero_le) fun m ↦ (eLpNorm_mono_ae
        ((hW.memLp_simpleGains (hτ₁ m) (hc₁ m) (hc₁₂ m) T).sub hRHS_lp).aestronglyMeasurable
        (g := K • ((simpleGains (τ₀ m) (n₀ m) (c₀ m) W v - hW.itoIntegral σ v) -
          (simpleGains (τ₀ m) (n₀ m) (c₀ m) W u - hW.itoIntegral σ u)))
        (.of_forall fun ω ↦ by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hgains₁ m ω, Real.norm_eq_abs,
            abs_mul, abs_of_nonneg hK]
          rw [← mul_sub, abs_mul, show
            simpleGains (τ₀ m) (n₀ m) (c₀ m) W v ω - simpleGains (τ₀ m) (n₀ m) (c₀ m) W u ω -
              (hW.itoIntegral σ v ω - hW.itoIntegral σ u ω) =
            simpleGains (τ₀ m) (n₀ m) (c₀ m) W v ω - hW.itoIntegral σ v ω -
              (simpleGains (τ₀ m) (n₀ m) (c₀ m) W u ω - hW.itoIntegral σ u ω) by ring]
          exact mul_le_mul_of_nonneg_right (ha_bdd ω) (abs_nonneg _))).trans
        (by rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hK]
            exact mul_le_mul_right (eLpNorm_sub_le one_le_two) _)
  exact ae_eq_of_tendsto_eLpNorm_two (fun m ↦ hW.memLp_simpleGains (hτ₁ m) (hc₁ m) (hc₁₂ m) T)
    (hW.memLp_itoIntegral hc hG_bi T) hRHS_lp
    ((hW.isBrownianItoIntegral_itoIntegral hc hG_bi).tendsto_simpleGains T
      n₀ τ₁ c₁ hτ₁ hc₁ hc₁₂ herr₁) ht₂

/-- For a bounded adapted continuous process `H` (`|H| ≤ K`), `σ ∈ BrownianIntegrable ℱ P`, and
any vanishing-mesh sequence of `IsGridPartition T` grids `π n`, the left Riemann–Itô sums
`leftItoSum (H · ω) (hW.itoIntegral σ · ω) (π n)` converge in `L²(P)` to `I(H · σ)_T`. -/
theorem TauCeti.Probability.IsFilteredPreBrownianReal.tendsto_eLpNorm_leftItoSum_itoIntegral
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W H σ : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH_sa : StronglyAdapted ℱ H) (hH_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ H t ω))
    {K : ℝ} (hK : 0 ≤ K) (hH_bdd : ∀ t ω, |H t ω| ≤ K)
    (hσ : BrownianIntegrable ℱ P σ) (hHσ : BrownianIntegrable ℱ P (fun t ω ↦ H t ω * σ t ω))
    {T : ℝ≥0} {N : ℕ → ℕ} {π : ∀ n, Fin (N n + 1) → ℝ≥0}
    (hπ : ∀ n, IsGridPartition T (π n))
    (hmesh : Tendsto (fun n ↦ (partitionMesh (π n) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ eLpNorm
        (fun ω ↦ leftItoSum (fun s ↦ H s ω) (fun s ↦ hW.itoIntegral σ s ω) (π n) -
          hW.itoIntegral (fun s ω' ↦ H s ω' * σ s ω') T ω) 2 P)
      atTop (𝓝 0) := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let step (n : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := ∑ i : Fin (N n),
    (Ioc (π n i.castSucc) (π n i.succ)).indicator (fun _ ↦ H (π n i.castSucc) ω) s
  let G (n : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := step n s ω * σ s ω
  have hstep_pred (n : ℕ) : IsStronglyPredictable ℱ (step n) := by
    let τ : ℕ → ℝ≥0 := fun k ↦ if h : k < N n + 1 then π n ⟨k, h⟩ else T
    rw [show step n = simpleHolding τ (N n) (fun k ω ↦ H (τ k) ω) by
      ext s ω; rw [simpleHolding_def, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [τ, dite_eq_left (Nat.lt_succ_of_lt i.isLt),
        dite_eq_left (Nat.succ_lt_succ i.isLt)]; rfl]
    exact isStronglyPredictable_simpleHolding fun j _ ↦ hH_sa (τ j)
  have hstep_bdd (n : ℕ) (s : ℝ≥0) (ω : Ω) : |step n s ω| ≤ K := by
    by_cases hs : s ∈ Ioc 0 T
    · obtain ⟨i₀, hi₀, huniq⟩ := exists_unique_grid_cell (hπ n) hs
      dsimp only [step]
      rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ indicator_of_notMem (fun hi ↦ hne (huniq i hi)) _)
        (fun hc ↦ absurd (Finset.mem_univ i₀) hc), indicator_of_mem hi₀]
      exact hH_bdd _ ω
    · dsimp only [step]
      rw [Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem
        (fun (hi : s ∈ Ioc (π n i.castSucc) (π n i.succ)) ↦
          hs ⟨zero_le.trans_lt hi.1, hi.2.trans ((hπ n).mem_Icc i.succ).2⟩) _, abs_zero]
      exact hK
  have hG_bi (n : ℕ) : BrownianIntegrable ℱ P (G n) :=
    ⟨(hstep_pred n).mul hσ.isStronglyPredictable, fun S ↦ ((hσ.memLp S).const_mul K).mono
      (((hstep_pred n).mul hσ.isStronglyPredictable).mono
        ℱ.predictable_le_prod).aestronglyMeasurable
      (.of_forall fun p ↦ by
        dsimp only [Function.uncurry, G]
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hK]
        exact mul_le_mul_of_nonneg_right (hstep_bdd n p.1 p.2) (abs_nonneg _))⟩
  have hG_sum_ae (n : ℕ) : hW.itoIntegral (G n) T =ᵐ[P] fun ω ↦
      leftItoSum (fun s ↦ H s ω) (fun s ↦ hW.itoIntegral σ s ω) (π n) := by
    let term (i : Fin (N n)) (s : ℝ≥0) (ω : Ω) : ℝ :=
      (Ioc (π n i.castSucc) (π n i.succ)).indicator (fun _ ↦ H (π n i.castSucc) ω * σ s ω) s
    have hterm_bi (i : Fin (N n)) : BrownianIntegrable ℱ P (term i) :=
      brownianIntegrable_indicator_Ioc_mul _ (hH_sa _) hK (hH_bdd _) hσ
    have hG_eq : G n = fun s ω ↦ ∑ i : Fin (N n), term i s ω := by
      ext s ω; dsimp only [G, step, term]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by
        by_cases h : s ∈ Set.Ioc (π n i.castSucc) (π n i.succ) <;> simp [h]
    have hfinset (s : Finset (Fin (N n))) :
        BrownianIntegrable ℱ P (fun u ω ↦ ∑ i ∈ s, term i u ω) ∧
        hW.itoIntegral (fun u ω ↦ ∑ i ∈ s, term i u ω) T =ᵐ[P]
          fun ω ↦ ∑ i ∈ s, hW.itoIntegral (term i) T ω := by
      induction s using Finset.induction_on with
      | empty =>
        simpa only [Finset.sum_empty] using
          ⟨(brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩,
            (hW.itoIntegral_zero_indist hc).ae_eq_eval T⟩
      | insert a s ha ih =>
        rw [show (fun u ω ↦ ∑ i ∈ insert a s, term i u ω) =
            term a + fun u ω ↦ ∑ i ∈ s, term i u ω by ext u ω; simp [Finset.sum_insert ha]]
        refine ⟨(hterm_bi a).add ih.1, ?_⟩
        filter_upwards [(hW.itoIntegral_add_indist hc (hterm_bi a) ih.1).ae_eq_eval T, ih.2]
          with ω h1 h2; dsimp only [Pi.add_apply] at h1; rw [h1, h2, Finset.sum_insert ha]
    filter_upwards [hG_eq ▸ (hfinset Finset.univ).2, ae_all_iff.mpr fun i ↦
        hW.itoIntegral_indicator_Ioc_mul_ae_eq hc ((hπ n).monotone (Fin.castSucc_le_succ i))
          ((hπ n).mem_Icc i.succ).2 (hH_sa _) hK (hH_bdd _) hσ] with ω h1 h2
    rw [h1, leftItoSum_def]; exact Finset.sum_congr rfl fun i _ ↦ h2 i
  have hiso (n : ℕ) : eLpNorm (fun ω ↦ leftItoSum (fun s ↦ H s ω) (fun s ↦ hW.itoIntegral σ s ω)
      (π n) - hW.itoIntegral (fun s ω' ↦ H s ω' * σ s ω') T ω) 2 P =
      eLpNorm (fun p : ℝ≥0 × Ω ↦ (step n p.1 p.2 - H p.1 p.2) * σ p.1 p.2) 2
        ((timeMeasure T).prod P) := by
    have hae1 : (fun ω ↦ leftItoSum (fun s ↦ H s ω) (fun s ↦ hW.itoIntegral σ s ω) (π n) -
        hW.itoIntegral (fun s ω' ↦ H s ω' * σ s ω') T ω) =ᵐ[P]
        hW.itoIntegral (G n - fun s ω' ↦ H s ω' * σ s ω') T := by
      filter_upwards [hG_sum_ae n, (hW.itoIntegral_sub_indist hc (hG_bi n) hHσ).ae_eq_eval T]
        with ω h1 h2; dsimp only [Pi.sub_apply] at h2 ⊢; rw [← h1, h2]
    rw [eLpNorm_congr_ae hae1, hW.eLpNorm_itoIntegral_eq hc ((hG_bi n).sub hHσ) T]
    exact eLpNorm_congr_ae (.of_forall fun p ↦ by
      dsimp only [Function.uncurry, Pi.sub_apply, G]; ring)
  simp_rw [hiso]
  have hdiff_lp (n : ℕ) : MemLp (fun p : ℝ≥0 × Ω ↦ (step n p.1 p.2 - H p.1 p.2) * σ p.1 p.2) 2
      ((timeMeasure T).prod P) :=
    ((hG_bi n).sub hHσ).memLp_timeMeasure T |>.ae_eq
      (.of_forall fun p ↦ by dsimp only [Function.uncurry, Pi.sub_apply, G]; ring)
  refine tendsto_eLpNorm_two_zero_of_tendsto_integral_sq hdiff_lp ?_
  rw [← integral_zero (μ := (timeMeasure T).prod P) (ℝ≥0 × Ω) ℝ]
  refine tendsto_integral_of_dominated_convergence
    (fun p : ℝ≥0 × Ω ↦ (2 * K) ^ 2 * (σ p.1 p.2) ^ 2)
    (fun n ↦ (hdiff_lp n).aestronglyMeasurable.pow 2)
    ((hσ.memLp_timeMeasure T).integrable_sq.const_mul ((2 * K) ^ 2))
    (fun n ↦ .of_forall fun p ↦ ?_) ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((sq_abs (step n p.1 p.2 - H p.1 p.2)).symm ▸ pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (by linarith [hstep_bdd n p.1 p.2, hH_bdd p.1 p.2])) 2) (sq_nonneg _)
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (by
        rw [timeMeasure_def, ← nnvolume_def]; exact ae_restrict_mem measurableSet_Ioc),
      Measure.quasiMeasurePreserving_snd.ae hH_cont] with p hs hcont
    have hpt : Tendsto (fun n ↦ step n p.1 p.2) atTop (𝓝 (H p.1 p.2)) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨η, hη, hcont_at⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := p.1)) ε hε
      filter_upwards [hmesh.eventually (Iio_mem_nhds hη)] with n hn
      obtain ⟨i₀, hi₀, huniq⟩ := exists_unique_grid_cell (hπ n) hs
      dsimp only [step]
      rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ indicator_of_notMem (fun hi ↦ hne (huniq i hi)) _)
        (fun hc ↦ absurd (Finset.mem_univ i₀) hc), indicator_of_mem hi₀]
      exact hcont_at <| by
        rw [NNReal.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hi₀.1))]
        exact ((sub_le_sub_right (NNReal.coe_le_coe.mpr hi₀.2) _).trans
          (coe_sub_coe_le_partitionMesh (hπ n).monotone i₀)).trans_lt hn
    simpa only [Pi.zero_apply, sub_self, zero_mul, zero_pow two_ne_zero] using
      ((hpt.sub (tendsto_const_nhds (x := H p.1 p.2))).mul_const (σ p.1 p.2)).pow 2

/-- Countable diagonal subsequence extraction from convergence in probability. -/
theorem ProbabilityTheory.exists_strictMono_ae_forall_countable {Ω α : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Countable α] {f : α → ℕ → Ω → ℝ} {g : α → Ω → ℝ}
    (h : ∀ q : α, TendstoInMeasure P (f q) atTop (g q)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂P, ∀ q : α, Tendsto (fun m ↦ f q (φ m) ω) atTop (𝓝 (g q ω)) := by
  rcases isEmpty_or_nonempty α with hEmpty | _
  · exact ⟨id, strictMono_id, .of_forall fun _ q ↦ hEmpty.elim q⟩
  obtain ⟨e, he⟩ := exists_surjective_nat α
  have hstep (k : ℕ) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :=
    ((h (e k)).comp hψ.tendsto_atTop).exists_seq_tendsto_ae
  let Ψ : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} := Nat.rec ⟨id, strictMono_id⟩ fun k prev ↦
    ⟨prev.val ∘ (hstep k prev.val prev.property).choose,
      prev.property.comp (hstep k prev.val prev.property).choose_spec.1⟩
  let φ : ℕ → ℕ := fun m ↦ (Ψ m).val m
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦
    (Ψ m).property ((Nat.lt_succ_self m).trans_le
      ((hstep m (Ψ m).val (Ψ m).property).choose_spec.1.id_le (m + 1)))
  have hfactor : ∀ ⦃j m : ℕ⦄, j ≤ m → ∀ x : ℕ, ∃ r ≥ x, (Ψ m).val x = (Ψ j).val r := by
    intro j m hjm; induction hjm with
    | refl => exact fun x ↦ ⟨x, le_rfl, rfl⟩
    | @step m _ ih =>
      intro x; obtain ⟨r, hr, heq⟩ := ih ((hstep m (Ψ m).val (Ψ m).property).choose x)
      exact ⟨r, ((hstep m (Ψ m).val (Ψ m).property).choose_spec.1.id_le x).trans hr, heq⟩
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [ae_all_iff.mpr fun k ↦ (hstep k (Ψ k).val (Ψ k).property).choose_spec.2]
    with ω hω q
  obtain ⟨k, rfl⟩ := he q
  have hex (m : ℕ) : ∃ r : ℕ, k + 1 ≤ m → m ≤ r ∧ φ m = (Ψ (k + 1)).val r := by
    by_cases hkm : k + 1 ≤ m
    · obtain ⟨r, hr, heq⟩ := hfactor hkm m; exact ⟨r, fun _ ↦ ⟨hr, heq⟩⟩
    · exact ⟨0, fun hc ↦ absurd hc hkm⟩
  choose τ hτ using hex
  refine ((hω k).comp (tendsto_atTop_mono' atTop
    ((eventually_ge_atTop (k + 1)).mono fun m hm ↦ (hτ m hm).1) tendsto_id)).congr'
    ((eventually_ge_atTop (k + 1)).mono fun m hm ↦ congrArg (f (e k) · ω) (hτ m hm).2.symm)

/-- Clipped grid `min (π i) u` forms a grid partition of `[0, u]` when `u ≤ T`. -/
theorem ProbabilityTheory.isGridPartition_min {T u : ℝ≥0} (hu : u ≤ T) {N : ℕ}
    {π : Fin (N + 1) → ℝ≥0} (hπ : IsGridPartition T π) :
    IsGridPartition u (fun i ↦ min (π i) u) :=
  ⟨fun _ _ hij ↦ min_le_min_right u (hπ.monotone hij),
    by simp [hπ.zero_eq], by simp [hπ.last_eq, min_eq_right hu]⟩

/-- Clipping a monotone grid at `u` does not increase `partitionMesh`. -/
theorem ProbabilityTheory.partitionMesh_min_le {N : ℕ} {π : Fin (N + 1) → ℝ≥0}
    (hπ_mono : Monotone π) (u : ℝ≥0) :
    partitionMesh (fun i ↦ min (π i) u) ≤ partitionMesh π := by
  refine (partitionMesh_le_iff _).mpr fun i ↦ ?_
  have hle : π i.castSucc ≤ π i.succ := hπ_mono (Fin.castSucc_le_succ i)
  rw [← NNReal.coe_le_coe, NNReal.coe_sub (min_le_min_right u hle)]
  refine (?_ : ((min (π i.succ) u : ℝ≥0) : ℝ) - ((min (π i.castSucc) u : ℝ≥0) : ℝ) ≤
      (π i.succ : ℝ) - π i.castSucc).trans (coe_sub_coe_le_partitionMesh hπ_mono i)
  rw [NNReal.coe_min, NNReal.coe_min]
  rcases le_total (π i.succ : ℝ) u with h1 | h1
  · rw [min_eq_left h1, min_eq_left ((NNReal.coe_le_coe.mpr hle).trans h1)]
  · rcases le_total (π i.castSucc : ℝ) u with h2 | h2
    · rw [min_eq_right h1, min_eq_left h2]; linarith
    · rw [min_eq_right h1, min_eq_right h2]; linarith [NNReal.coe_le_coe.mpr hle]

/-- Convergence in `P`-probability via event-wise agreement on increasing measurable events of
probability tending to `1`. -/
theorem ProbabilityTheory.tendstoInMeasure_of_increasing_events
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {G : ℕ → ℕ → Ω → ℝ}
    (hG : ∀ R, TendstoInMeasure P (G R) atTop g)
    {E : ℕ → Set Ω} (hE_meas : ∀ R, MeasurableSet (E R))
    (hE_prob : ∀ᵐ ω ∂P, ∃ R, ω ∈ E R) (hE_mono : Monotone E)
    (hfg : ∀ R n, ∀ᵐ ω ∂P, ω ∈ E R → f n ω = G R n ω) : TendstoInMeasure P f atTop g := by
  rw [tendstoInMeasure_iff_norm]; intro ε hε; rw [ENNReal.tendsto_atTop_zero]; intro δ hδ
  have hInter_null : P (⋂ R, (E R)ᶜ) = 0 := measure_mono_null (t := {ω | ¬ ∃ R, ω ∈ E R})
    (fun ω hω ⟨R, hR⟩ ↦ (mem_iInter.mp hω R) hR) (ae_iff.mp hE_prob)
  have hlim_Ec : Tendsto (fun R ↦ P (E R)ᶜ) atTop (𝓝 0) := hInter_null ▸
    tendsto_measure_iInter_atTop (fun R ↦ (hE_meas R).compl.nullMeasurableSet)
      (fun _ _ hle ↦ compl_subset_compl.mpr (hE_mono hle)) ⟨0, measure_ne_top P _⟩
  obtain ⟨R₀, hR₀⟩ := (hlim_Ec.eventually (Iio_mem_nhds (ENNReal.half_pos hδ.ne'))).exists
  obtain ⟨N₀, hN₀⟩ := ENNReal.tendsto_atTop_zero.mp
    ((tendstoInMeasure_iff_norm.mp (hG R₀)) ε hε) (δ / 2) (ENNReal.half_pos hδ.ne')
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨B, hB_sub, _, hB_null⟩ := exists_measurable_superset_of_null (hfg R₀ n)
  calc P {ω | ε ≤ ‖f n ω - g ω‖}
      ≤ P ((E R₀)ᶜ ∪ B ∪ {ω | ε ≤ ‖G R₀ n ω - g ω‖}) := measure_mono fun ω hω ↦ by
        by_cases h1 : ω ∈ E R₀
        · by_cases h2 : ω ∈ B
          · exact Or.inl (Or.inr h2)
          · exact Or.inr (show ε ≤ ‖G R₀ n ω - g ω‖ by
              rw [← (not_not.mp fun hc ↦ h2 (hB_sub hc)) h1]; exact hω)
        · exact Or.inl (Or.inl h1)
    _ ≤ (P (E R₀)ᶜ + P B) + P {ω | ε ≤ ‖G R₀ n ω - g ω‖} :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ δ / 2 + 0 + δ / 2 := add_le_add (add_le_add hR₀.le hB_null.le) (hN₀ n hn)
    _ = δ := by rw [add_zero, ENNReal.add_halves]

private lemma abs_prefix_sub_clipped_le_gen {N : ℕ} {g : Fin (N + 1) → ℝ≥0} (hg : Monotone g)
    (X : ℝ≥0 → ℝ) (u : ℝ≥0) :
    |(∑ i : Fin N, if (g i.succ : ℝ) ≤ (u : ℝ) then (X (g i.succ) - X (g i.castSucc)) ^ 2 else 0) -
      ∑ i : Fin N, (X (min (g i.succ) u) - X (min (g i.castSucc) u)) ^ 2| ≤
      ∑ i : Fin N, if (g i.castSucc : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) < (g i.succ : ℝ) then
        (X (min (g i.succ) u) - X (min (g i.castSucc) u)) ^ 2 else 0 := by
  rw [← sum_sub_distrib]; refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  have hle : g i.castSucc ≤ g i.succ := hg (Fin.castSucc_le_succ i)
  by_cases h1 : g i.succ ≤ u
  · have h1' : (g i.succ : ℝ) ≤ (u : ℝ) := NNReal.coe_le_coe.mpr h1
    simp only [h1', ↓reduceIte, min_eq_left h1, min_eq_left (hle.trans h1), sub_self, abs_zero,
      show ¬ ((g i.castSucc : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) < (g i.succ : ℝ)) from
        fun hc ↦ not_lt_of_ge h1' hc.2, le_rfl]
  · have hu_lt : u < g i.succ := lt_of_not_ge h1
    have h1' : ¬ ((g i.succ : ℝ) ≤ (u : ℝ)) := by exact_mod_cast h1
    by_cases h2 : g i.castSucc ≤ u
    · simp only [h1', ↓reduceIte, zero_sub, abs_neg, NNReal.coe_le_coe.mpr h2,
        NNReal.coe_lt_coe.mpr hu_lt, and_self,
        abs_of_nonneg (sq_nonneg (X (min (g i.succ) u) - X (min (g i.castSucc) u))), le_rfl]
    · simp only [h1', show ¬ ((g i.castSucc : ℝ) ≤ (u : ℝ)) by exact_mod_cast h2, false_and,
        ↓reduceIte, min_eq_right hu_lt.le, min_eq_right (lt_of_not_ge h2).le, sub_self, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, abs_zero, le_rfl]

private lemma tendsto_of_monotone_rat_dense_stieltjes {F : ℕ → ℝ → ℝ} {V : ℝ → ℝ} {a b : ℝ}
    (hV_cont : ContinuousOn V (Icc a b)) (hF_mono : ∀ m, MonotoneOn (F m) (Icc a b))
    (hF_a : Tendsto (fun m ↦ F m a) atTop (𝓝 0))
    (hF_b : Tendsto (fun m ↦ F m b) atTop (𝓝 (V b - V a)))
    (hF_rat : ∀ q : ℚ, (q : ℝ) ∈ Icc a b → Tendsto (fun m ↦ F m q) atTop (𝓝 (V q - V a)))
    {t : ℝ} (ht : t ∈ Icc a b) : Tendsto (fun m ↦ F m t) atTop (𝓝 (V t - V a)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hV_at⟩ := Metric.continuousWithinAt_iff.mp (hV_cont t ht) (ε / 2) (half_pos hε)
  have hlow : ∀ᶠ m in atTop, (V t - V a) - ε < F m t := by
    rcases eq_or_lt_of_le ht.1 with has_eq | hlt
    · rw [has_eq.symm, sub_self]; exact hF_a.eventually (Ioi_mem_nhds (by linarith))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hlt (sub_lt_self t hδ))
    have hq_mem : (q : ℝ) ∈ Icc a b := ⟨(le_max_left _ _).trans hq1.le, hq2.le.trans ht.2⟩
    have hVq : |V q - V t| < ε / 2 := by
      simpa only [Real.dist_eq] using hV_at hq_mem (by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hq2)]
        linarith [(le_max_right a (t - δ)).trans_lt hq1])
    filter_upwards [(hF_rat q hq_mem).eventually
      (Ioi_mem_nhds (sub_lt_self (V q - V a) (half_pos hε)))] with m hm
    linarith [(abs_lt.mp hVq).1, hF_mono m hq_mem ht hq2.le]
  have hhigh : ∀ᶠ m in atTop, F m t < (V t - V a) + ε := by
    rcases eq_or_lt_of_le ht.2 with htb_eq | hlt
    · rw [htb_eq]; exact hF_b.eventually (Iio_mem_nhds (by linarith))
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_min hlt (lt_add_of_pos_right t hδ))
    have hr_mem : (r : ℝ) ∈ Icc a b := ⟨ht.1.trans hr1.le, hr2.le.trans (min_le_left _ _)⟩
    have hVr : |V r - V t| < ε / 2 := by
      simpa only [Real.dist_eq] using hV_at hr_mem (by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr1)]
        linarith [hr2.trans_le (min_le_right b (t + δ))])
    filter_upwards [(hF_rat r hr_mem).eventually
      (Iio_mem_nhds (lt_add_of_pos_right (V r - V a) (half_pos hε)))] with m hm
    linarith [(abs_lt.mp hVr).2, hF_mono m ht hr_mem hr1.le]
  filter_upwards [hlow, hhigh] with m hlo hhi
  exact Real.dist_eq _ _ ▸ abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Deterministic criterion upgrading clipped-grid convergence of `covariationSum M M` at `T` and
all rationals in `[0, T]` to `HasPathwiseQuadVarAlong` on `[0, T]`. -/
theorem ProbabilityTheory.hasPathwiseQuadVarAlong_of_clipped_covariationSum
    {M : ℝ≥0 → ℝ} {V : StieltjesFunction ℝ} {T : ℝ≥0}
    (hM_cont : Continuous M) (hV_cont : Continuous V) (hV0 : V 0 = 0)
    {N : ℕ → ℕ} {grid : ∀ m : ℕ, Fin (N m + 1) → ℝ≥0} (hgrid : ∀ m, IsGridPartition T (grid m))
    (hmesh : Tendsto (fun m ↦ (partitionMesh (grid m) : ℝ)) atTop (𝓝 0))
    (hclip_T : Tendsto (fun m ↦ covariationSum M M (fun i ↦ min (grid m i) T)) atTop (𝓝 (V T)))
    (hclip_rat : ∀ (q : ℚ) (hq : (q : ℝ) ∈ Icc 0 (T : ℝ)),
      Tendsto (fun m ↦ covariationSum M M (fun i ↦ min (grid m i) ⟨q, hq.1⟩)) atTop (𝓝 (V q))) :
    HasPathwiseQuadVarAlong (fun t ↦ M t.toNNReal) V 0 T atTop (fun m i ↦ (grid m i : ℝ)) := by
  let X : ℝ → ℝ := fun t ↦ M t.toNNReal
  have hX_cont : Continuous X := hM_cont.comp continuous_real_toNNReal
  have hτ_mono (m : ℕ) : Monotone (fun i ↦ (grid m i : ℝ)) :=
    fun _ _ hij ↦ NNReal.coe_le_coe.mpr ((hgrid m).monotone hij)
  have hprefix_u (u : ℝ≥0) (hu : u ≤ T)
      (hclip_lim : Tendsto (fun m ↦ covariationSum M M (fun i ↦ min (grid m i) u))
        atTop (𝓝 (V u))) :
      Tendsto (fun m ↦ ∑ i : Fin (N m),
        if (grid m i.succ : ℝ) ≤ (u : ℝ) then
          (X (grid m i.succ) - X (grid m i.castSucc)) ^ 2 else 0) atTop (𝓝 (V u - V 0)) := by
    have hX_coe (s : ℝ≥0) : X (s : ℝ) = M s := by simp [X]
    simp_rw [hX_coe, hV0, sub_zero]; simp_rw [covariationSum_self] at hclip_lim
    obtain ⟨B, hB_nn, hB_bd, hB_lim⟩ := exists_max_sq_oscillation (a := 0) (b := (u : ℝ))
      hX_cont.continuousOn (fun m _ _ hij ↦ NNReal.coe_le_coe.mpr
        (min_le_min_right u ((hgrid m).monotone hij)))
      (fun m ↦ by simp [(hgrid m).zero_eq]) (fun m ↦ by simp [(hgrid m).last_eq, min_eq_right hu])
      (fun m i ↦ NNReal.coe_sub (min_le_min_right u ((hgrid m).monotone (Fin.castSucc_le_succ i)))
        ▸ NNReal.coe_le_coe.mpr ((sub_le_partitionMesh _ i).trans
            (partitionMesh_min_le (hgrid m).monotone u))) hmesh
    simp_rw [hX_coe] at hB_bd
    have herr := tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ Real.norm_eq_abs _ ▸
        (abs_prefix_sub_clipped_le_gen (hgrid m).monotone M u).trans
          (sum_straddle_le (hτ_mono m) (hB_nn m) (fun i ↦ ⟨sq_nonneg _, hB_bd m i⟩) (u : ℝ))) hB_lim
    simpa using hclip_lim.add herr
  let F (m : ℕ) (t : ℝ) : ℝ := ∑ i : Fin (N m),
    if (grid m i.succ : ℝ) ≤ t then (X (grid m i.succ) - X (grid m i.castSucc)) ^ 2 else 0
  exact hasPathwiseQuadVarAlong_of_tendsto_prefix_sum T.coe_nonneg hX_cont.continuousOn
    hV_cont.continuousOn hτ_mono (fun m ↦ by simp [(hgrid m).zero_eq])
    (fun m ↦ by simp [(hgrid m).last_eq])
    (fun m i ↦ coe_sub_coe_le_partitionMesh (hgrid m).monotone i) hmesh fun t ht ↦
    tendsto_of_monotone_rat_dense_stieltjes (F := F) hV_cont.continuousOn
      (fun m s _ t _ hst ↦ sum_le_sum fun _ _ ↦ by
        split_ifs with h1 h2; exacts [le_rfl, absurd (h1.trans hst) h2, sq_nonneg _, le_rfl])
      (tendsto_const_nhds.congr fun m ↦ (sum_eq_zero fun i _ ↦ by
        split_ifs with h1
        · have hs0 : grid m i.succ = 0 := le_antisymm (NNReal.coe_le_coe.mp h1) zero_le
          have hc0 := le_antisymm (((hgrid m).monotone (Fin.castSucc_le_succ i)).trans_eq hs0)
            zero_le
          simp [hs0, hc0]
        · rfl).symm)
      (hprefix_u T le_rfl hclip_T)
      (fun q hq ↦ hprefix_u ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2) (hclip_rat q hq)) ht

/-- Subsequence extraction for pathwise quadratic variation of any continuous process `M` whose
clipped-grid quadratic sums converge in `P`-probability to `u ↦ ∫_{(0, u]} g_s ds`. -/
theorem ProbabilityTheory.exists_strictMono_ae_hasPathwiseQuadVarAlong_of_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M g : ℝ≥0 → Ω → ℝ}
    (hM_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) (hg_nn : ∀ s ω, 0 ≤ g s ω)
    (hg_int : ∀ᵐ ω ∂P, ∀ S : ℝ≥0, IntegrableOn (fun s ↦ g s ω) (Ioc 0 S) nnvolume)
    {T : ℝ≥0} {N : ℕ → ℕ} {grid : ∀ m : ℕ, Fin (N m + 1) → ℝ≥0}
    (hgrid : ∀ m, IsGridPartition T (grid m))
    (hmesh : Tendsto (fun m ↦ (partitionMesh (grid m) : ℝ)) atTop (𝓝 0))
    (hclip_prob : ∀ u ≤ T, TendstoInMeasure P
      (fun m ω ↦ covariationSum (fun s ↦ M s ω) (fun s ↦ M s ω) (fun i ↦ min (grid m i) u))
      atTop (fun ω ↦ ∫ s in Ioc 0 u, g s ω ∂nnvolume)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P,
      ∃ hgω : ∀ S : ℝ≥0, IntegrableOn (fun s ↦ g s ω) (Ioc 0 S) nnvolume,
        HasPathwiseQuadVarAlong (fun t ↦ M t.toNNReal ω)
          (densityStieltjes (fun s ↦ hg_nn s ω) hgω) 0 T atTop
          (fun m i ↦ (grid (φ m) i : ℝ)) := by
  let Q_rat := {q : ℚ // (q : ℝ) ∈ Icc 0 (T : ℝ)}
  let f : Unit ⊕ Q_rat → ℕ → Ω → ℝ
    | Sum.inl (), m, ω => covariationSum (fun s ↦ M s ω) (fun s ↦ M s ω) (fun i ↦ min (grid m i) T)
    | Sum.inr q, m, ω =>
        covariationSum (fun s ↦ M s ω) (fun s ↦ M s ω)
          (fun i ↦ min (grid m i) ⟨q.val, q.property.1⟩)
  let lim : Unit ⊕ Q_rat → Ω → ℝ
    | Sum.inl (), ω => ∫ s in Ioc 0 T, g s ω ∂nnvolume
    | Sum.inr q, ω => ∫ s in Ioc 0 ⟨q.val, q.property.1⟩, g s ω ∂nnvolume
  obtain ⟨φ, hφ, hae⟩ := exists_strictMono_ae_forall_countable (f := f) (g := lim) fun a ↦ by
    cases a with
    | inl _ => exact hclip_prob T le_rfl
    | inr q => exact hclip_prob ⟨q.val, q.property.1⟩ (NNReal.coe_le_coe.mp q.property.2)
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hM_cont, hg_int, hae] with ω hcM hgω hω
  refine ⟨hgω, hasPathwiseQuadVarAlong_of_clipped_covariationSum hcM
    (continuous_densityStieltjes _ hgω) (by simp) (fun m ↦ hgrid (φ m))
    (hmesh.comp hφ.tendsto_atTop) ?_ ?_⟩
  · simpa only [f, lim, densityStieltjes_apply, Real.toNNReal_coe] using hω (Sum.inl ())
  · intro q hq
    have hq_nn : (⟨q, hq.1⟩ : ℝ≥0) = (q : ℝ).toNNReal := by ext; simp [hq.1]
    simpa only [f, lim, hq_nn, densityStieltjes_apply] using hω (Sum.inr ⟨q, hq⟩)

end DyadicItoConvergence

/-! ### Ambient null-augmentation, bounded-variation drift, and convergence helpers -/

section SharedHelpers

/-- Passing to a finer filtration preserves `ℱ.predictable`. -/
theorem ProbabilityTheory.predictable_mono {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ 𝒢 : Filtration ℝ≥0 mΩ} (hle : ℱ ≤ 𝒢) : ℱ.predictable ≤ 𝒢.predictable :=
  Filtration.predictable_mono hle

/-- Passing to a finer filtration preserves `BrownianIntegrable`. -/
theorem ProbabilityTheory.brownianIntegrable_mono {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ 𝒢 : Filtration ℝ≥0 mΩ} (hle : ℱ ≤ 𝒢) {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) : BrownianIntegrable 𝒢 P H :=
  ⟨hH.isStronglyPredictable.mono (Filtration.predictable_mono hle), hH.memLp⟩

/-- Passing to a finer filtration preserves `LocallyBrownianIntegrable`. -/
theorem ProbabilityTheory.locallyBrownianIntegrable_mono {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ 𝒢 : Filtration ℝ≥0 mΩ} (hle : ℱ ≤ 𝒢) {H : ℝ≥0 → Ω → ℝ}
    (hH : LocallyBrownianIntegrable ℱ P H) : LocallyBrownianIntegrable 𝒢 P H :=
  ⟨hH.isStronglyPredictable.mono (Filtration.predictable_mono hle), hH.ae_memLp⟩

/-- Passing to `ℱ.ambientNullAugmentation P` leaves `itoIntegral` unchanged up to
`P`-indistinguishability. -/
theorem TauCeti.Probability.IsFilteredPreBrownianReal.itoIntegral_ambientNullAugmentation_indist
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W H : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H) :
    hW.ambientNullAugmentation.itoIntegral H ≡ᵐ[P] hW.itoIntegral H := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let hW' := hW.ambientNullAugmentation
  have hle : ℱ ≤ Filtration.ambientNullAugmentation P ℱ :=
    (Filtration.ambientNullAugmentation P).le_closure ℱ
  have hH' := brownianIntegrable_mono hle hH
  rw [indist_iff_forall_ae_eq (hW'.ae_continuous_itoIntegral hc hH')
    (hW.ae_continuous_itoIntegral hc hH)]; intro t
  obtain ⟨n, τ, a, C, -, hτ, ha, hb, herr⟩ := hH.exists_seq_simpleHolding_tendsto_eLpNorm
  have ha₂ (m j : ℕ) (hj : j < n m) : MemLp (a m j) 2 P :=
    MemLp.of_bound ((ha m j hj).mono (ℱ.le _)).aestronglyMeasurable (C m) (.of_forall (hb m j hj))
  exact ae_eq_of_tendsto_eLpNorm_two
    (fun m ↦ hW.memLp_simpleGains (hτ m).monotoneOn (ha m) (ha₂ m) t)
    (hW'.memLp_itoIntegral hc hH' t) (hW.memLp_itoIntegral hc hH t)
    ((hW'.isBrownianItoIntegral_itoIntegral hc hH').tendsto_simpleGains t n τ a
      (fun m ↦ (hτ m).monotoneOn) (fun m j hj ↦ (ha m j hj).mono (hle _))
      ha₂ (herr t))
    ((hW.isBrownianItoIntegral_itoIntegral hc hH).tendsto_simpleGains t
      n τ a (fun m ↦ (hτ m).monotoneOn) ha ha₂ (herr t))

/-- Passing to `ℱ.ambientNullAugmentation P` leaves `localItoIntegral` unchanged up to
`P`-indistinguishability. -/
theorem
    TauCeti.Probability.IsFilteredPreBrownianReal.localItoIntegral_ambientNullAugmentation_indist
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W H : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H) :
    hW.ambientNullAugmentation.localItoIntegral H ≡ᵐ[P] hW.localItoIntegral H := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let hW' := hW.ambientNullAugmentation
  have hle : ℱ ≤ Filtration.ambientNullAugmentation P ℱ :=
    (Filtration.ambientNullAugmentation P).le_closure ℱ
  have hH' := locallyBrownianIntegrable_mono hle hH
  rw [indist_iff_forall_ae_eq (hW'.ae_continuous_localItoIntegral hc hH')
    (hW.ae_continuous_localItoIntegral hc hH)]; intro t
  obtain ⟨τ, hτ_loc, -, -, hτ_bi⟩ := hH.exists_isLocalizingSequence_brownianIntegrable
  filter_upwards [hτ_loc.tendsto_top,
    ae_all_iff.mpr fun n ↦ (hW'.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hH'
      (fun s ↦ hle s _ (hτ_loc.isStoppingTime n s))
      (brownianIntegrable_mono hle (hτ_bi n))).ae_eq_eval t,
    ae_all_iff.mpr fun n ↦
      (hW.itoIntegral_ambientNullAugmentation_indist hc (hτ_bi n)).ae_eq_eval t,
    ae_all_iff.mpr fun n ↦ (hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hH
      (hτ_loc.isStoppingTime n) (hτ_bi n)).ae_eq_eval t] with ω htop h1 h2 h3
  obtain ⟨n, hn⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
  have hs1 := h1 n; have hs3 := h3 n; rw [stoppedProcess_eq_of_le hn.le] at hs1 hs3
  exact hs1.trans ((h2 n).trans hs3.symm)

/-- Every `ℱ`-adapted, `P`-a.s. continuous process `X` in a normed space admits an
everywhere-continuous `ℱ.ambientNullAugmentation P`-adapted modification `X'` that is
`P`-indistinguishable from `X`. -/
theorem ProbabilityTheory.exists_continuous_adapted_ambientNullAugmentation
    {Ω E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → E} (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) :
    ∃ X' : ℝ≥0 → Ω → E, Adapted (ℱ.ambientNullAugmentation P) X' ∧
      (∀ ω, Continuous (fun t ↦ X' t ω)) ∧ X' ≡ᵐ[P] X := by
  classical
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hX_cont
  refine ⟨fun t ω ↦ Nᶜ.indicator (X t) ω, fun t ↦ by
    let : MeasurableSpace Ω := ℱ.ambientNullAugmentation P t
    exact ((hX_ad t).mono ((Filtration.ambientNullAugmentation P).le_closure ℱ t) le_rfl).indicator
      (ℱ.measurableSet_ambientNullAugmentation_of_null P t hN_meas hN_null).compl, fun ω ↦ ?_,
    Filter.Eventually.mono (compl_mem_ae_iff.mpr hN_null) fun ω hω t ↦ indicator_of_mem hω _⟩
  by_cases hω : ω ∈ Nᶜ
  · simp only [indicator_of_mem hω]; exact not_not.mp fun hc ↦ hω (hN_sub hc)
  · simp only [indicator_of_notMem hω]; exact continuous_const

/-- `HasPathwiseQuadVarAlong` is preserved under passing to a strictly monotone subsequence. -/
theorem ProbabilityTheory.hasPathwiseQuadVarAlong_comp_nat {X : ℝ → ℝ} {V : StieltjesFunction ℝ}
    {a b : ℝ} {N : ℕ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (h : HasPathwiseQuadVarAlong X V a b atTop τ) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    HasPathwiseQuadVarAlong X V a b atTop (fun m ↦ τ (φ m)) := by
  rw [hasPathwiseQuadVarAlong_iff] at h ⊢
  obtain ⟨h1, h2, ⟨hm, hz, hl⟩, ⟨δ, hδm, hδt⟩, hqv⟩ := h
  exact ⟨h1, h2, ⟨fun m ↦ hm (φ m), fun m ↦ hz (φ m), fun m ↦ hl (φ m)⟩,
    ⟨fun m ↦ δ (φ m), fun m i ↦ hδm (φ m) i, hδt.comp hφ.tendsto_atTop⟩,
    fun f hf ↦ (hqv f hf).comp hφ.tendsto_atTop⟩

/-- `HasPathwiseQuadVarAlong` depends only on the values of `X` on `Icc a b`. -/
theorem ProbabilityTheory.hasPathwiseQuadVarAlong_congr_Icc {X Y : ℝ → ℝ} {V : StieltjesFunction ℝ}
    {a b : ℝ} {κ : Type*} {l : Filter κ} {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hX : HasPathwiseQuadVarAlong X V a b l τ) (heq : ∀ s ∈ Icc a b, X s = Y s) :
    HasPathwiseQuadVarAlong Y V a b l τ := by
  rw [hasPathwiseQuadVarAlong_iff] at hX ⊢
  obtain ⟨h1, h2, ⟨hm, hz, hl⟩, hmesh, hqv⟩ := hX
  have hmem (k : κ) (j : Fin (N k + 1)) : τ k j ∈ Icc a b :=
    ⟨hz k ▸ hm k (Fin.zero_le j), hl k ▸ hm k (Fin.le_last j)⟩
  refine ⟨h1.congr fun s hs ↦ (heq s hs).symm, h2, ⟨hm, hz, hl⟩, hmesh, fun h hh ↦
    (hqv h hh).congr fun k ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [heq _ (hmem k i.succ), heq _ (hmem k i.castSucc)]⟩

/-- Cumulative Lebesgue integral `s ↦ ∫ u in Ioc 0 (min s T), b u ∂nnvolume` is continuous and of
bounded variation on `Icc 0 T`. -/
theorem ProbabilityTheory.continuousOn_and_boundedVariationOn_integral_Ioc {b : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hb : IntegrableOn b (Ioc 0 T) nnvolume) :
    ContinuousOn (fun s : ℝ≥0 ↦ ∫ u in Ioc 0 (min s T), b u ∂nnvolume) (Icc 0 T) ∧
      BoundedVariationOn (fun s : ℝ≥0 ↦ ∫ u in Ioc 0 (min s T), b u ∂nnvolume) (Icc 0 T) := by
  let g : ℝ≥0 → ℝ := (Ioc 0 T).indicator b
  have hg_int : Integrable g nnvolume := (integrable_indicator_iff measurableSet_Ioc).mpr hb
  have hA_ind (s : ℝ≥0) :
      ∫ u in Ioc 0 (min s T), b u ∂nnvolume = ∫ u in Ioc 0 s, g u ∂nnvolume := by
    dsimp only [g]
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    refine congrArg (fun f : ℝ≥0 → ℝ ↦ ∫ u, f u ∂nnvolume) (funext fun u ↦ ?_)
    by_cases hu : u ∈ Ioc 0 (min s T)
    · rw [indicator_of_mem hu, indicator_of_mem (s := Ioc 0 s) ⟨hu.1, hu.2.trans (min_le_left _ _)⟩,
        indicator_of_mem (s := Ioc 0 T) ⟨hu.1, hu.2.trans (min_le_right _ _)⟩]
    · rw [indicator_of_notMem hu]; by_cases hu1 : u ∈ Ioc 0 s
      · rw [indicator_of_mem hu1,
          indicator_of_notMem (s := Ioc 0 T) fun h2 ↦ hu ⟨hu1.1, le_min hu1.2 h2.2⟩]
      · rw [indicator_of_notMem hu1]
  have hmono_bv {f : ℝ≥0 → ℝ} (hf : Integrable f nnvolume) (hnn : ∀ s, 0 ≤ f s) :
      BoundedVariationOn (fun u : ℝ≥0 ↦ ∫ s in Ioc 0 u, f s ∂nnvolume) (Icc 0 T) :=
    have hm : MonotoneOn (fun u : ℝ≥0 ↦ ∫ s in Ioc 0 u, f s ∂nnvolume) (Icc 0 T) :=
      fun _ _ _ _ hu ↦ setIntegral_mono_set hf.integrableOn (.of_forall hnn)
        (.of_forall (Ioc_subset_Ioc_right hu))
    hm.boundedVariationOn (C := ∫ s in Ioc 0 T, f s ∂nnvolume) fun u hu ↦ by
      rw [abs_of_nonneg (integral_nonneg hnn)]; exact hm hu ⟨zero_le, le_rfl⟩ hu.2
  have hg1 : Integrable (fun s ↦ ‖g s‖ + g s) nnvolume := hg_int.norm.add hg_int
  refine ⟨((continuous_integral_Ioc_of_forall_integrable (f := g)
      fun _ ↦ hg_int.integrableOn).congr fun s ↦ (hA_ind s).symm).continuousOn,
    ((hmono_bv hg1 fun s ↦ by rw [Real.norm_eq_abs]; linarith [neg_abs_le (g s)]).sub
      (hmono_bv hg_int.norm fun s ↦ norm_nonneg (g s))).congr fun u _ ↦ ?_⟩
  dsimp only [Pi.sub_apply]
  rw [hA_ind u, ← integral_sub hg1.integrableOn hg_int.norm.integrableOn]
  exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by simp

/-- Real-time version of `continuousOn_and_boundedVariationOn_integral_Ioc` plus a constant `c`. -/
theorem ProbabilityTheory.continuousOn_and_bv_real_integral {b : ℝ≥0 → ℝ} {T : ℝ≥0} (c : ℝ)
    (hb : IntegrableOn b (Ioc 0 T) nnvolume) :
    ContinuousOn (fun r : ℝ ↦ c + ∫ u in Ioc 0 (min r.toNNReal T), b u ∂nnvolume) (Icc 0 (T : ℝ)) ∧
      BoundedVariationOn (fun r : ℝ ↦ c + ∫ u in Ioc 0 (min r.toNNReal T), b u ∂nnvolume)
        (Icc 0 (T : ℝ)) := by
  have h := continuousOn_and_boundedVariationOn_integral_Ioc hb
  have hmap : MapsTo Real.toNNReal (Icc 0 (T : ℝ)) (Icc 0 T) := fun _ hr ↦
    ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hr.2⟩
  refine ⟨continuousOn_const.add (h.1.comp continuous_real_toNNReal.continuousOn hmap),
    ((monotoneOn_const (c := c) (s := Icc 0 (T : ℝ))).boundedVariationOn (C := |c|)
      fun _ _ ↦ le_rfl).add (ne_top_of_le_ne_top h.2 (iSup_le fun ⟨_, u, hu_mono, hu_mem⟩ ↦
        eVariationOn.sum_le (f := fun s : ℝ≥0 ↦ ∫ u in Ioc 0 (min s T), b u ∂nnvolume)
          (s := Icc 0 T) (u := fun i ↦ (u i).toNNReal)
          (fun _ _ hij ↦ Real.toNNReal_le_toNNReal (hu_mono hij)) fun i ↦ hmap (hu_mem i)))⟩

/-- Upgrade pointwise `P`-a.e. agreement of two `P`-a.s. continuous-on-`[0, T]` processes at `0`,
`T`, and every rational `q ∈ [0, T]` to simultaneous agreement for all `t ≤ T`. -/
theorem ProbabilityTheory.ae_forall_Iic_of_rat_and_T {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L R : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hLc : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ L t ω) (Icc 0 T))
    (hRc : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ R t ω) (Icc 0 T))
    (hT : L T =ᵐ[P] R T) (h0 : L 0 =ᵐ[P] R 0)
    (hrat : ∀ (q : ℚ) (hq : (q : ℝ) ∈ Icc 0 (T : ℝ)), L ⟨q, hq.1⟩ =ᵐ[P] R ⟨q, hq.1⟩) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, L t ω = R t ω := by
  let Q := {q : ℚ // (q : ℝ) ∈ Icc 0 (T : ℝ)}
  filter_upwards [hLc, hRc, hT, h0, ae_all_iff.mpr fun q : Q ↦ hrat q.val q.property]
    with ω hLω hRω hTω h0ω hqω t ht
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht0; · exact h0ω
  rcases eq_or_lt_of_le ht with rfl | htT; · exact hTω
  have hseq (n : ℕ) :
      ∃ q : Q, (t : ℝ) - 1 / ((n : ℝ) + 1) < (q.val : ℝ) ∧ (q.val : ℝ) < (t : ℝ) := by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt (NNReal.coe_pos.mpr ht0)
      (sub_lt_self (t : ℝ) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))))
    exact ⟨⟨q, (le_max_left _ _).trans hq1.le, hq2.le.trans (NNReal.coe_le_coe.mpr ht)⟩,
      (le_max_right _ _).trans_lt hq1, hq2⟩
  choose q hq using hseq
  have hnhds : Tendsto (fun n ↦ (⟨(q n).val, (q n).property.1⟩ : ℝ≥0)) atTop (𝓝[Icc 0 T] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp (tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      tendsto_const_nhds (fun n ↦ (hq n).1.le) fun n ↦ (hq n).2.le),
      .of_forall fun n ↦ ⟨zero_le, NNReal.coe_le_coe.mp (q n).property.2⟩⟩
  exact tendsto_nhds_unique ((hLω t ⟨zero_le, ht⟩).tendsto.comp hnhds)
    (((hRω t ⟨zero_le, ht⟩).tendsto.comp hnhds).congr fun n ↦ (hqω (q n)).symm)

/-- Sum of two real-valued sequences converging in `P`-measure converges in `P`-measure. -/
theorem ProbabilityTheory.tendstoInMeasure_add_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f₁ f₂ : ℕ → Ω → ℝ} {g₁ g₂ : Ω → ℝ}
    (h₁ : TendstoInMeasure P f₁ atTop g₁) (h₂ : TendstoInMeasure P f₂ atTop g₂) :
    TendstoInMeasure P (fun n ω ↦ f₁ n ω + f₂ n ω) atTop (fun ω ↦ g₁ ω + g₂ ω) := by
  rw [tendstoInMeasure_iff_norm] at h₁ h₂ ⊢; intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (h₁ (ε / 2) (half_pos hε)).add (h₂ (ε / 2) (half_pos hε)))
    (fun _ ↦ zero_le) fun n ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  simp only [Set.mem_union, Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  by_contra hnot; push Not at hnot
  have htri := (show (f₁ n ω + f₂ n ω) - (g₁ ω + g₂ ω) = (f₁ n ω - g₁ ω) + (f₂ n ω - g₂ ω) by ring)
    ▸ abs_add_le (f₁ n ω - g₁ ω) (f₂ n ω - g₂ ω)
  linarith [hnot.1, hnot.2]

/-- Finite sum of real-valued sequences converging in `P`-measure converges in `P`-measure. -/
theorem ProbabilityTheory.tendstoInMeasure_finset_sum_real {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) {f : ι → ℕ → Ω → ℝ} {g : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, TendstoInMeasure P (f i) atTop (g i)) :
    TendstoInMeasure P (fun n ω ↦ ∑ i ∈ s, f i n ω) atTop (fun ω ↦ ∑ i ∈ s, g i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [tendstoInMeasure_iff_norm]; intro ε hε
    exact tendsto_const_nhds.congr fun _ ↦
      (measure_eq_zero_iff_ae_notMem.mpr (.of_forall fun _ ↦ by simp [hε.not_ge])).symm
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact tendstoInMeasure_add_real (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end SharedHelpers

end
end
