module

public import PaperLib.NumericalAnalysis.Quadrature.GaussLaguerre

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-Dimensional Product Gauss–Laguerre Quadrature on `(0, ∞)²`

Develops convergence theorems for tensor-product `(n + 1) × (m + 1)` Gauss–Laguerre and
exponentially scaled Gauss–Laguerre quadrature rules on `(0, ∞) × (0, ∞)` along the product
filter `Filter.atTop ×ˢ Filter.atTop`.

## Main declarations

* `Quadrature.tendsto_gaussLaguerreQuad_prod`: weak convergence of tensor-product Gauss–Laguerre
  quadrature sums to `∫ p, h p ∂((expMeasure 1).prod (expMeasure 1))` for every bounded
  continuous function `h : ℝ × ℝ →ᵇ ℝ`.
* `Quadrature.tendsto_gaussLaguerreExpQuad_prod_of_continuousOn`: convergence of exponentially
  scaled 2D Gauss–Laguerre quadrature to `∫ x in Ioi 0, ∫ y in Ioi 0, F x y` when `F` is
  continuous on `[0, ∞)²` and `exp (x + y) * F x y` is bounded on `[0, ∞)²`.
* `Quadrature.tendsto_gaussLaguerreExpQuad_prod_scaled_of_continuousOn`: rate-scaled version for
  arbitrary decay rates `0 < r₁` and `0 < r₂`.

## References

* Xiao Yue, Sotiris A. Tegos, Panagiotis D. Diamantoulakis, Zheng Ma, George K. Karagiannidis,
  *On the Ergodic Rate of Cognitive Radio Inspired Uplink Multiple Access*, arXiv:2204.05825
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped Topology

namespace Quadrature

private lemma integral_expMeasure_one (f : ℝ → ℝ) :
    ∫ x, f x ∂(ProbabilityTheory.expMeasure 1) =
      ∫ x in Set.Ioi (0 : ℝ), f x * Real.exp (-x) := by
  simpa using integral_expMeasure_eq_Ioi one_pos f

private lemma sum_gaussLaguerreWeight_mul_abs_le (n : ℕ) (R : ℝ) (F : Fin (n + 1) → ℝ)
    {η₁ η₂ : ℝ} (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂)
    (h1 : ∀ i : Fin (n + 1), gaussLaguerreNode 0 (n + 1) i ≤ R + 1 → |F i| ≤ η₁)
    (h2 : ∀ i : Fin (n + 1), |F i| ≤ η₂)
    (φ : BoundedContinuousFunction ℝ ℝ) (hφ_nonneg : ∀ x, 0 ≤ φ x)
    (hφ_ge : ∀ x, R + 1 ≤ x → 1 ≤ φ x) :
    ∑ i : Fin (n + 1), gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (n + 1) i * |F i| ≤
      η₁ + η₂ * ∑ i : Fin (n + 1),
        gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (n + 1) i *
          φ (gaussLaguerreNode 0 (n + 1) i) := by
  have hpt : ∀ i : Fin (n + 1), |F i| ≤ η₁ + η₂ * φ (gaussLaguerreNode 0 (n + 1) i) := by
    intro i
    rcases le_or_gt (gaussLaguerreNode 0 (n + 1) i) (R + 1) with hle | hgt
    · exact (h1 i hle).trans (le_add_of_nonneg_right (mul_nonneg hη₂ (hφ_nonneg _)))
    · calc |F i| ≤ η₂ * 1 := by simpa using h2 i
        _ ≤ η₂ * φ (gaussLaguerreNode 0 (n + 1) i) :=
          mul_le_mul_of_nonneg_left (hφ_ge _ hgt.le) hη₂
        _ ≤ η₁ + η₂ * φ (gaussLaguerreNode 0 (n + 1) i) := le_add_of_nonneg_left hη₁
  calc ∑ i : Fin (n + 1), gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (n + 1) i * |F i|
      ≤ ∑ i : Fin (n + 1), gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (n + 1) i *
          (η₁ + η₂ * φ (gaussLaguerreNode 0 (n + 1) i)) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hpt i)
          (gaussLaguerreWeight_pos (neg_lt_zero.mpr one_pos) (n + 1) i).le
    _ = (∑ i : Fin (n + 1), gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (n + 1) i) * η₁ +
          η₂ * (∑ i : Fin (n + 1), gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (n + 1) i *
            φ (gaussLaguerreNode 0 (n + 1) i)) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_left_comm, ← Finset.mul_sum]
    _ = η₁ + η₂ * ∑ i : Fin (n + 1),
          gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (n + 1) i *
            φ (gaussLaguerreNode 0 (n + 1) i) := by
        rw [sum_gaussLaguerreWeight_zero_eq_one (Nat.succ_pos n), one_mul]

private lemma integral_expMeasure_one_abs_le (R : ℝ) (G : ℝ → ℝ)
    (hG_cont : Continuous G) {η₁ η₂ : ℝ} (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂)
    (h1 : ∀ y ∈ Set.Icc (0 : ℝ) (R + 1), |G y| ≤ η₁)
    (h2 : ∀ y : ℝ, |G y| ≤ η₂)
    (φ : BoundedContinuousFunction ℝ ℝ) (hφ_nonneg : ∀ x, 0 ≤ φ x)
    (hφ_ge : ∀ x, R + 1 ≤ x → 1 ≤ φ x) :
    |∫ y, G y ∂(ProbabilityTheory.expMeasure 1)| ≤
      η₁ + η₂ * ∫ y, φ y ∂(ProbabilityTheory.expMeasure 1) := by
  rw [integral_expMeasure_one, integral_expMeasure_one]
  have hint_exp : IntegrableOn (fun y : ℝ ↦ Real.exp (-y)) (Set.Ioi 0) := by
    simpa only [Polynomial.eval_one, Real.rpow_zero, one_mul] using
      Polynomial.integrableOn_poly_mul_laguerreWeight (α := 0) (neg_lt_zero.mpr one_pos) 1
  have hint_G : IntegrableOn (fun y : ℝ ↦ G y * Real.exp (-y)) (Set.Ioi 0) :=
    hint_exp.bdd_mul hG_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using h2 y)
  have hint_rhs : IntegrableOn (fun y : ℝ ↦ (η₁ + η₂ * φ y) * Real.exp (-y)) (Set.Ioi 0) := by
    have hbd : ∀ y : ℝ, ‖η₁ + η₂ * φ y‖ ≤ η₁ + η₂ * ‖φ‖ := fun y ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_add_le _ _).trans (add_le_add (by simp [abs_of_nonneg hη₁])
        (by rw [abs_mul, abs_of_nonneg hη₂]
            exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm y) hη₂))
    exact hint_exp.bdd_mul
      ((continuous_const.add (continuous_const.mul φ.continuous)).aestronglyMeasurable)
      (Filter.Eventually.of_forall hbd)
  have hint_φ : IntegrableOn (fun y : ℝ ↦ φ y * Real.exp (-y)) (Set.Ioi 0) :=
    hint_exp.bdd_mul φ.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ φ.norm_coe_le_norm y)
  have hmono : ∫ y in Set.Ioi (0 : ℝ), ‖G y * Real.exp (-y)‖ ≤
      ∫ y in Set.Ioi (0 : ℝ), (η₁ + η₂ * φ y) * Real.exp (-y) := by
    refine setIntegral_mono_on hint_G.norm hint_rhs measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rcases le_or_gt y (R + 1) with hle | hgt
    · exact (h1 y ⟨hy.le, hle⟩).trans (le_add_of_nonneg_right (mul_nonneg hη₂ (hφ_nonneg y)))
    · calc |G y| ≤ η₂ * 1 := by simpa using h2 y
        _ ≤ η₂ * φ y := mul_le_mul_of_nonneg_left (hφ_ge y hgt.le) hη₂
        _ ≤ η₁ + η₂ * φ y := le_add_of_nonneg_left hη₁
  calc |∫ y in Set.Ioi (0 : ℝ), G y * Real.exp (-y)|
      = ‖∫ y in Set.Ioi (0 : ℝ), G y * Real.exp (-y)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y in Set.Ioi (0 : ℝ), ‖G y * Real.exp (-y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in Set.Ioi (0 : ℝ), (η₁ + η₂ * φ y) * Real.exp (-y) := hmono
    _ = η₁ + η₂ * ∫ y in Set.Ioi (0 : ℝ), φ y * Real.exp (-y) := by
        have hsplit : (fun y : ℝ ↦ (η₁ + η₂ * φ y) * Real.exp (-y)) =
            fun y : ℝ ↦ η₁ * Real.exp (-y) + η₂ * (φ y * Real.exp (-y)) := by
          ext y; ring
        rw [setIntegral_congr_fun measurableSet_Ioi (fun y _ ↦ congrFun hsplit y),
          integral_add (hint_exp.const_mul η₁) (hint_φ.const_mul η₂),
          integral_const_mul, integral_const_mul]
        have h1 : ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y) = 1 := by
          simpa using (integral_expMeasure_one (fun _ ↦ 1)).symm.trans
            (by simp [ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos])
        rw [h1, mul_one]

/-- **Convergence of 2D product Gauss–Laguerre quadrature**: for every bounded continuous function
`h : BoundedContinuousFunction (ℝ × ℝ) ℝ`, the product `(n + 1) × (m + 1)` Gauss–Laguerre sum
converges to the product integral over `(expMeasure 1).prod (expMeasure 1)` along
`Filter.atTop ×ˢ Filter.atTop`. -/
theorem tendsto_gaussLaguerreQuad_prod (h : BoundedContinuousFunction (ℝ × ℝ) ℝ) :
    Filter.Tendsto
      (fun p : ℕ × ℕ ↦ ∑ i : Fin (p.1 + 1), ∑ j : Fin (p.2 + 1),
        gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (p.1 + 1) i *
          gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (p.2 + 1) j *
          h (gaussLaguerreNode 0 (p.1 + 1) i, gaussLaguerreNode 0 (p.2 + 1) j))
      (Filter.atTop ×ˢ Filter.atTop)
      (𝓝 (∫ p : ℝ × ℝ, h p ∂
        ((ProbabilityTheory.expMeasure 1).prod (ProbabilityTheory.expMeasure 1)))) := by
  let μ := ProbabilityTheory.expMeasure 1
  have : IsProbabilityMeasure μ := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  set M : ℝ := max 1 ‖h‖
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖h‖)
  have hM_bd : ∀ p : ℝ × ℝ, |h p| ≤ M := fun p ↦
    (Real.norm_eq_abs _ ▸ h.norm_coe_le_norm p).trans (le_max_right 1 ‖h‖)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε / (5 + 10 * M)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨R, hR⟩ := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hδ) |>.exists
  let φ_fun : ℝ → ℝ := fun x ↦ 1 - max 0 (min 1 ((R + 1 : ℝ) - x))
  have hφ_cont : Continuous φ_fun :=
    continuous_const.sub
      (continuous_const.max (continuous_const.min (continuous_const.sub continuous_id)))
  have hφ_nonneg : ∀ x, 0 ≤ φ_fun x := fun x ↦
    sub_nonneg.mpr (max_le zero_le_one (min_le_left _ _))
  have hφ_le_one : ∀ x, φ_fun x ≤ 1 := fun x ↦ sub_le_self 1 (le_max_left _ _)
  have hφ_ge : ∀ x, (R : ℝ) + 1 ≤ x → 1 ≤ φ_fun x := fun x hx ↦ by
    have hle0 : (R + 1 : ℝ) - x ≤ 0 := by linarith
    have hmin0 : min 1 ((R + 1 : ℝ) - x) ≤ 0 := (min_le_right _ _).trans hle0
    simp [φ_fun, max_eq_left hmin0]
  have hφ_zero : ∀ x, x ≤ (R : ℝ) → φ_fun x = 0 := fun x hx ↦ by
    have hge1 : 1 ≤ (R + 1 : ℝ) - x := by linarith
    simp [φ_fun, min_eq_left hge1]
  let φ : BoundedContinuousFunction ℝ ℝ :=
    { toContinuousMap := ⟨φ_fun, hφ_cont⟩
      map_bounded' := ⟨2, fun x y ↦
        (Real.dist_eq _ _).trans_le ((abs_sub _ _).trans (by
          rw [abs_of_nonneg (hφ_nonneg x), abs_of_nonneg (hφ_nonneg y)]
          linarith [hφ_le_one x, hφ_le_one y]))⟩ }
  have hφ_int_lt : ∫ x, φ x ∂μ < δ := by
    rw [integral_expMeasure_one]
    have hint_exp0 : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Set.Ioi 0) := by
      simpa only [Polynomial.eval_one, Real.rpow_zero, one_mul] using
        Polynomial.integrableOn_poly_mul_laguerreWeight (α := 0) (neg_lt_zero.mpr one_pos) 1
    have hint_φ : IntegrableOn (fun x : ℝ ↦ φ x * Real.exp (-x)) (Set.Ioi 0) :=
      hint_exp0.bdd_mul φ.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        change |φ_fun x| ≤ 1
        rw [abs_of_nonneg (hφ_nonneg x)]; exact hφ_le_one x)
    have hsubR : Set.Ioi (R : ℝ) ⊆ Set.Ioi 0 := Set.Ioi_subset_Ioi (Nat.cast_nonneg R)
    have hint_expR : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Set.Ioi (R : ℝ)) :=
      hint_exp0.mono_set hsubR
    have hmono : ∫ x in Set.Ioi (0 : ℝ), φ x * Real.exp (-x) ≤
        ∫ x in Set.Ioi (0 : ℝ), (Set.Ioi (R : ℝ)).indicator (fun x : ℝ ↦ Real.exp (-x)) x := by
      refine setIntegral_mono_on hint_φ
        ((integrable_indicator_iff measurableSet_Ioi).mpr hint_expR).integrableOn
        measurableSet_Ioi fun x _ ↦ ?_
      rcases le_or_gt x (R : ℝ) with hle | hgt
      · have hnot : x ∉ Set.Ioi (R : ℝ) := not_lt.mpr hle
        simp [φ, hφ_zero x hle, Set.indicator_of_notMem hnot]
      · rw [Set.indicator_of_mem hgt]
        exact mul_le_of_le_one_left (Real.exp_pos _).le (hφ_le_one x)
    have hind : ∫ x in Set.Ioi (0 : ℝ),
          (Set.Ioi (R : ℝ)).indicator (fun x : ℝ ↦ Real.exp (-x)) x =
        ∫ x in Set.Ioi (R : ℝ), Real.exp (-x) := by
      rw [← integral_indicator measurableSet_Ioi, Set.indicator_indicator,
        Set.inter_eq_right.mpr hsubR, integral_indicator measurableSet_Ioi]
    have hftc : ∫ x in Set.Ioi (R : ℝ), Real.exp (-x) = Real.exp (-(R : ℝ)) := by
      have hderiv : ∀ x ∈ Set.Ici (R : ℝ),
          HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (Real.exp (-x)) x := fun x _ ↦ by
        refine ((hasDerivAt_id x).neg.exp.neg).congr_deriv ?_
        simp
      have htend0 : Filter.Tendsto (fun t : ℝ ↦ -Real.exp (-t)) Filter.atTop (𝓝 0) := by
        simpa using Real.tendsto_exp_neg_atTop_nhds_zero.neg
      have hres := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_expR htend0
      linarith
    dsimp only [Function.comp_apply] at hR
    linarith [hmono, hind, hftc, hR]
  obtain ⟨N₁, hN₁⟩ :=
    Metric.tendsto_atTop.mp (tendsto_gaussLaguerreQuad_of_bounded_continuous φ) δ hδ
  have hφ_sum_lt : ∀ n ≥ N₁,
      ∑ i : Fin (n + 1), gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (n + 1) i *
        φ (gaussLaguerreNode 0 (n + 1) i) < 2 * δ := fun n hn ↦ by
    have hd := hN₁ n hn
    rw [Real.dist_eq, abs_lt] at hd
    linarith [hd.2, hφ_int_lt]
  let K : Set ℝ := Set.Icc (0 : ℝ) ((R : ℝ) + 1)
  have hK_unif : UniformContinuousOn h (K ×ˢ K) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous h.continuous.continuousOn
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp hK_unif δ hδ
  obtain ⟨s_set, hsK_set, hs_fin, hs_cov_set⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := (R : ℝ) + 1)).elim_finite_subcover_image
      (b := K) (c := fun c ↦ Metric.ball c η) (fun _ _ ↦ Metric.isOpen_ball)
      (fun x hx ↦ Set.mem_biUnion hx (Metric.mem_ball_self hη_pos))
  let s : Finset ℝ := hs_fin.toFinset
  have hsK : ∀ c ∈ s, c ∈ K := fun c hc ↦ hsK_set (hs_fin.mem_toFinset.mp hc)
  have hs_cov : K ⊆ ⋃ c ∈ s, Metric.ball c η := by
    intro x hx
    obtain ⟨c, hcs, hxc⟩ := Set.mem_iUnion₂.mp (hs_cov_set hx)
    exact Set.mem_iUnion₂.mpr ⟨c, hs_fin.mem_toFinset.mpr hcs, hxc⟩
  let g_fun : ℝ → ℝ := fun x ↦ ∫ y, h (x, y) ∂μ
  have hg_cont : Continuous g_fun :=
    continuous_of_dominated
      (fun x ↦ (h.continuous.comp (Continuous.prodMk_right x)).aestronglyMeasurable)
      (fun x ↦ Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hM_bd (x, y))
      (integrable_const M)
      (Filter.Eventually.of_forall fun y ↦ h.continuous.comp (Continuous.prodMk_left y))
  have hg_bd : ∀ x, |g_fun x| ≤ M := fun x ↦ by
    have hint_x : Integrable (fun y : ℝ ↦ h (x, y)) μ :=
      Integrable.of_bound (h.continuous.comp (Continuous.prodMk_right x)).aestronglyMeasurable M
        (Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hM_bd (x, y))
    calc |g_fun x| = ‖∫ y, h (x, y) ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y, ‖h (x, y)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℝ, M ∂μ := integral_mono hint_x.norm
          (integrable_const M) (fun y ↦ by rw [Real.norm_eq_abs]; exact hM_bd (x, y))
      _ = M := by simp
  let g : BoundedContinuousFunction ℝ ℝ :=
    { toContinuousMap := ⟨g_fun, hg_cont⟩
      map_bounded' := ⟨M + M, fun x y ↦
        (Real.dist_eq _ _).trans_le ((abs_sub _ _).trans (add_le_add (hg_bd x) (hg_bd y)))⟩ }
  have h1d_slice : ∀ c ∈ s, ∃ Nc : ℕ, ∀ m ≥ Nc,
      |∑ j : Fin (m + 1), gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (m + 1) j *
        h (c, gaussLaguerreNode 0 (m + 1) j) - g c| < δ := by
    intro c _
    let hc : BoundedContinuousFunction ℝ ℝ :=
      { toContinuousMap := ⟨fun y ↦ h (c, y), h.continuous.comp (Continuous.prodMk_right c)⟩
        map_bounded' := ⟨M + M, fun y₁ y₂ ↦ (Real.dist_eq _ _).trans_le
          ((abs_sub _ _).trans (add_le_add (hM_bd (c, y₁)) (hM_bd (c, y₂))))⟩ }
    obtain ⟨Nc, hNc⟩ :=
      Metric.tendsto_atTop.mp (tendsto_gaussLaguerreQuad_of_bounded_continuous hc) δ hδ
    exact ⟨Nc, fun m hm ↦ by simpa [hc, g, g_fun, Real.dist_eq] using hNc m hm⟩
  classical
  choose N_slice hN_slice using h1d_slice
  set N₂ : ℕ := max N₁ (s.sup fun c ↦ if hc : c ∈ s then N_slice c hc else 0)
  have hg_unif : ∀ m ≥ N₂, ∀ x ∈ K,
      |∑ j : Fin (m + 1), gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (m + 1) j *
        h (x, gaussLaguerreNode 0 (m + 1) j) - g x| < (3 + 6 * M) * δ := by
    intro m hm x hx
    obtain ⟨c, hcs, hxc⟩ := Set.mem_iUnion₂.mp (hs_cov hx)
    have hdist_xc : dist x c < η := Metric.mem_ball.mp hxc
    have hxy_close : ∀ y ∈ K, |h (x, y) - h (c, y)| ≤ δ := fun y hy ↦ by
      have hdp : dist (x, y) (c, y) < η := by
        simpa [Prod.dist_eq, hη_pos] using hdist_xc
      exact (Real.dist_eq _ _ ▸ hη (x, y) ⟨hx, hy⟩ (c, y) ⟨hsK c hcs, hy⟩ hdp).le
    have hxy_all : ∀ y : ℝ, |h (x, y) - h (c, y)| ≤ 2 * M := fun y ↦
      (abs_sub _ _).trans (by linarith [hM_bd (x, y), hM_bd (c, y)])
    have hm1 : m ≥ N₁ := (le_max_left _ _).trans hm
    have hmc : m ≥ N_slice c hcs := by
      have hle : N_slice c hcs ≤
          s.sup fun c' ↦ if hc' : c' ∈ s then N_slice c' hc' else 0 := by
        simpa [hcs] using
          Finset.le_sup (f := fun c' ↦ if hc' : c' ∈ s then N_slice c' hc' else 0) hcs
      exact hle.trans ((le_max_right _ _).trans hm)
    let Sm (z : ℝ) : ℝ := ∑ j : Fin (m + 1),
      gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (m + 1) j *
        h (z, gaussLaguerreNode 0 (m + 1) j)
    have hS_diff : |Sm x - Sm c| < (1 + 4 * M) * δ := by
      have hsub_eq : Sm x - Sm c = ∑ j : Fin (m + 1),
          gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (m + 1) j *
            (h (x, gaussLaguerreNode 0 (m + 1) j) - h (c, gaussLaguerreNode 0 (m + 1) j)) := by
        simp_rw [Sm, mul_sub, Finset.sum_sub_distrib]
      have habs_sum : |Sm x - Sm c| ≤ ∑ j : Fin (m + 1),
          gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (m + 1) j *
            |h (x, gaussLaguerreNode 0 (m + 1) j) - h (c, gaussLaguerreNode 0 (m + 1) j)| := by
        rw [hsub_eq]
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [abs_mul, abs_of_pos (gaussLaguerreWeight_pos (neg_lt_zero.mpr one_pos) (m + 1) j)]
      have hbound_sum := sum_gaussLaguerreWeight_mul_abs_le m (R : ℝ)
        (fun j ↦ h (x, gaussLaguerreNode 0 (m + 1) j) - h (c, gaussLaguerreNode 0 (m + 1) j))
        hδ.le (by positivity)
        (fun j hj ↦ hxy_close _
          ⟨(gaussLaguerreNode_pos (neg_lt_zero.mpr one_pos) (m + 1) j).le, hj⟩)
        (fun j ↦ hxy_all _) φ hφ_nonneg hφ_ge
      have hφm := hφ_sum_lt m hm1
      nlinarith
    have hg_diff : |g x - g c| < (1 + 2 * M) * δ := by
      have hint1 : Integrable (fun y : ℝ ↦ h (x, y)) μ :=
        Integrable.of_bound (h.continuous.comp (Continuous.prodMk_right x)).aestronglyMeasurable M
          (Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hM_bd (x, y))
      have hint2 : Integrable (fun y : ℝ ↦ h (c, y)) μ :=
        Integrable.of_bound (h.continuous.comp (Continuous.prodMk_right c)).aestronglyMeasurable M
          (Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hM_bd (c, y))
      have hsub_int : g x - g c = ∫ y, (h (x, y) - h (c, y)) ∂μ :=
        (integral_sub hint1 hint2).symm
      rw [hsub_int]
      have hbound_int := integral_expMeasure_one_abs_le (R : ℝ) (fun y ↦ h (x, y) - h (c, y))
        ((h.continuous.comp (Continuous.prodMk_right x)).sub
          (h.continuous.comp (Continuous.prodMk_right c)))
        hδ.le (by positivity) hxy_close hxy_all φ hφ_nonneg hφ_ge
      nlinarith
    have hslice := hN_slice c hcs m hmc
    calc |Sm x - g x| = |(Sm x - Sm c) + (Sm c - g c) + (g c - g x)| := by ring_nf
      _ ≤ |Sm x - Sm c| + |Sm c - g c| + |g x - g c| := by
          rw [abs_sub_comm (g x) (g c)]
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ < (1 + 4 * M) * δ + δ + (1 + 2 * M) * δ := by linarith
      _ = (3 + 6 * M) * δ := by ring
  obtain ⟨N₃, hN₃⟩ :=
    Metric.tendsto_atTop.mp (tendsto_gaussLaguerreQuad_of_bounded_continuous g) δ hδ
  have hfub : ∫ p : ℝ × ℝ, h p ∂(μ.prod μ) = ∫ x, g x ∂μ := by
    have hint_prod : Integrable h (μ.prod μ) :=
      Integrable.of_bound h.continuous.aestronglyMeasurable M
        (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hM_bd p)
    exact integral_prod h hint_prod
  rw [hfub]
  refine Filter.eventually_prod_iff.mpr
    ⟨_, Filter.eventually_ge_atTop (max N₁ N₃), _, Filter.eventually_ge_atTop N₂, ?_⟩
  intro n hn m hm
  have hn1 : n ≥ N₁ := (le_max_left _ _).trans hn
  have hn3 : n ≥ N₃ := (le_max_right _ _).trans hn
  let gm (x : ℝ) : ℝ := ∑ j : Fin (m + 1),
    gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (m + 1) j * h (x, gaussLaguerreNode 0 (m + 1) j)
  have hgm_bd : ∀ x : ℝ, |gm x| ≤ M := fun x ↦ by
    calc |gm x| ≤ ∑ j : Fin (m + 1),
          gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (m + 1) j *
            |h (x, gaussLaguerreNode 0 (m + 1) j)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
            rw [abs_mul, abs_of_pos (gaussLaguerreWeight_pos (neg_lt_zero.mpr one_pos) (m + 1) j)])
      _ ≤ ∑ j : Fin (m + 1),
          gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (m + 1) j * M :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hM_bd _)
            (gaussLaguerreWeight_pos (neg_lt_zero.mpr one_pos) (m + 1) j).le
      _ = M := by
          rw [← Finset.sum_mul, sum_gaussLaguerreWeight_zero_eq_one (Nat.succ_pos m), one_mul]
  have hsum_rewrite : (∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
      gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (n + 1) i *
        gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (m + 1) j *
        h (gaussLaguerreNode 0 (n + 1) i, gaussLaguerreNode 0 (m + 1) j)) =
      ∑ i : Fin (n + 1),
        gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (n + 1) i *
          gm (gaussLaguerreNode 0 (n + 1) i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp_rw [gm, Finset.mul_sum, mul_assoc]
  rw [Real.dist_eq, hsum_rewrite]
  have hpart1 : |∑ i : Fin (n + 1),
      gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (n + 1) i *
        (gm (gaussLaguerreNode 0 (n + 1) i) - g (gaussLaguerreNode 0 (n + 1) i))| <
      (3 + 10 * M) * δ := by
    have habs : |∑ i : Fin (n + 1),
        gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (n + 1) i *
          (gm (gaussLaguerreNode 0 (n + 1) i) - g (gaussLaguerreNode 0 (n + 1) i))| ≤
        ∑ i : Fin (n + 1), gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (n + 1) i *
          |gm (gaussLaguerreNode 0 (n + 1) i) - g (gaussLaguerreNode 0 (n + 1) i)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
        rw [abs_mul, abs_of_pos (gaussLaguerreWeight_pos (neg_lt_zero.mpr one_pos) (n + 1) i)])
    have hbd := sum_gaussLaguerreWeight_mul_abs_le n (R : ℝ)
      (fun i ↦ gm (gaussLaguerreNode 0 (n + 1) i) - g (gaussLaguerreNode 0 (n + 1) i))
      (η₁ := (3 + 6 * M) * δ) (η₂ := 2 * M) (by positivity) (by positivity)
      (fun i hi ↦ (hg_unif m hm _
        ⟨(gaussLaguerreNode_pos (neg_lt_zero.mpr one_pos) (n + 1) i).le, hi⟩).le)
      (fun i ↦ (abs_sub _ _).trans (by
        have h1 := hgm_bd (gaussLaguerreNode 0 (n + 1) i)
        have h2 : |g (gaussLaguerreNode 0 (n + 1) i)| ≤ M :=
          hg_bd (gaussLaguerreNode 0 (n + 1) i)
        linarith))
      φ hφ_nonneg hφ_ge
    have hφn := hφ_sum_lt n hn1
    nlinarith
  have hpart2 : |∑ i : Fin (n + 1),
      gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (n + 1) i *
        g (gaussLaguerreNode 0 (n + 1) i) -
      ∫ x, g x ∂μ| < δ := by
    simpa [Real.dist_eq] using hN₃ n hn3
  have hsplit : (∑ i : Fin (n + 1),
      gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (n + 1) i *
        gm (gaussLaguerreNode 0 (n + 1) i)) -
      ∫ x, g x ∂μ =
      (∑ i : Fin (n + 1), gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (n + 1) i *
        (gm (gaussLaguerreNode 0 (n + 1) i) - g (gaussLaguerreNode 0 (n + 1) i))) +
      ((∑ i : Fin (n + 1), gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (n + 1) i *
        g (gaussLaguerreNode 0 (n + 1) i)) - ∫ x, g x ∂μ) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  rw [hsplit]
  calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
    _ < (3 + 10 * M) * δ + δ := add_lt_add hpart1 hpart2
    _ = (4 + 10 * M) * δ := by ring
    _ < (5 + 10 * M) * δ := by nlinarith
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- **Convergence of 2D exponentially scaled Gauss–Laguerre quadrature**: if `F : ℝ → ℝ → ℝ` is
continuous on `[0, ∞) × [0, ∞)` and `(x, y) ↦ exp (x + y) * F x y` is bounded on `[0, ∞)²`,
then the tensor-product `(n + 1) × (m + 1)` exponentially scaled Gauss–Laguerre sum converges to
`∫ x in Ioi 0, ∫ y in Ioi 0, F x y` along `Filter.atTop ×ˢ Filter.atTop`. -/
theorem tendsto_gaussLaguerreExpQuad_prod_of_continuousOn {F : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hbound : ∃ C : ℝ, ∀ x ∈ Set.Ici (0 : ℝ), ∀ y ∈ Set.Ici (0 : ℝ),
      |Real.exp (x + y) * F x y| ≤ C) :
    Filter.Tendsto
      (fun p : ℕ × ℕ ↦ ∑ i : Fin (p.1 + 1), ∑ j : Fin (p.2 + 1),
        gaussLaguerreExpWeight 0 (neg_lt_zero.mpr one_pos) (p.1 + 1) i *
          gaussLaguerreExpWeight 0 (neg_lt_zero.mpr one_pos) (p.2 + 1) j *
          F (gaussLaguerreNode 0 (p.1 + 1) i) (gaussLaguerreNode 0 (p.2 + 1) j))
      (Filter.atTop ×ˢ Filter.atTop)
      (𝓝 (∫ x in Set.Ioi (0 : ℝ), ∫ y in Set.Ioi (0 : ℝ), F x y)) := by
  obtain ⟨C, hC⟩ := hbound
  let μ := ProbabilityTheory.expMeasure 1
  have : IsProbabilityMeasure μ := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  let clamp : ℝ × ℝ → ℝ × ℝ := fun p ↦ (max p.1 0, max p.2 0)
  have hclamp_cont : Continuous clamp :=
    (continuous_fst.max continuous_const).prodMk (continuous_snd.max continuous_const)
  have hclamp_mem : ∀ p : ℝ × ℝ, clamp p ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) :=
    fun p ↦ ⟨le_max_right p.1 0, le_max_right p.2 0⟩
  let g : ℝ × ℝ → ℝ := fun p ↦
    Real.exp (max p.1 0 + max p.2 0) * F (max p.1 0) (max p.2 0)
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp
      ((continuous_fst.max continuous_const).add (continuous_snd.max continuous_const))).mul
      (hF_cont.comp_continuous hclamp_cont hclamp_mem)
  have hg_bd : ∀ p : ℝ × ℝ, |g p| ≤ C :=
    fun p ↦ hC (max p.1 0) (le_max_right p.1 0) (max p.2 0) (le_max_right p.2 0)
  let h : BoundedContinuousFunction (ℝ × ℝ) ℝ :=
    { toContinuousMap := ⟨g, hg_cont⟩
      map_bounded' := ⟨C + C, fun p q ↦
        (Real.dist_eq _ _).trans_le ((abs_sub _ _).trans (add_le_add (hg_bd p) (hg_bd q)))⟩ }
  have htend := tendsto_gaussLaguerreQuad_prod h
  have hint_prod : Integrable h (μ.prod μ) :=
    Integrable.of_bound h.continuous.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hg_bd p)
  have hint_eq : ∫ p : ℝ × ℝ, h p ∂(μ.prod μ) =
      ∫ x in Set.Ioi (0 : ℝ), ∫ y in Set.Ioi (0 : ℝ), F x y := by
    rw [integral_prod h hint_prod, integral_expMeasure_one]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [integral_expMeasure_one]
    have hinner : ∫ y in Set.Ioi (0 : ℝ), h (x, y) * Real.exp (-y) =
        ∫ y in Set.Ioi (0 : ℝ), F x y * Real.exp x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      change Real.exp (max x 0 + max y 0) * F (max x 0) (max y 0) * Real.exp (-y) =
        F x y * Real.exp x
      rw [max_eq_left hx.le, max_eq_left hy.le, Real.exp_add]
      calc Real.exp x * Real.exp y * F x y * Real.exp (-y)
          = F x y * Real.exp x * (Real.exp y * Real.exp (-y)) := by ring
        _ = F x y * Real.exp x := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [hinner, integral_mul_const, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      mul_one]
  rw [hint_eq] at htend
  refine htend.congr fun p ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hμi : 0 < gaussLaguerreNode 0 (p.1 + 1) i :=
    gaussLaguerreNode_pos (neg_lt_zero.mpr one_pos) (p.1 + 1) i
  have hμj : 0 < gaussLaguerreNode 0 (p.2 + 1) j :=
    gaussLaguerreNode_pos (neg_lt_zero.mpr one_pos) (p.2 + 1) j
  change gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (p.1 + 1) i *
      gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (p.2 + 1) j *
      (Real.exp (max (gaussLaguerreNode 0 (p.1 + 1) i) 0 +
          max (gaussLaguerreNode 0 (p.2 + 1) j) 0) *
        F (max (gaussLaguerreNode 0 (p.1 + 1) i) 0)
          (max (gaussLaguerreNode 0 (p.2 + 1) j) 0)) =
    gaussLaguerreExpWeight 0 (neg_lt_zero.mpr one_pos) (p.1 + 1) i *
      gaussLaguerreExpWeight 0 (neg_lt_zero.mpr one_pos) (p.2 + 1) j *
      F (gaussLaguerreNode 0 (p.1 + 1) i) (gaussLaguerreNode 0 (p.2 + 1) j)
  rw [max_eq_left hμi.le, max_eq_left hμj.le, Real.exp_add,
    gaussLaguerreExpWeight_zero, gaussLaguerreExpWeight_zero]
  ring

/-- **Convergence of rate-scaled 2D Gauss–Laguerre quadrature**: for any `0 < r₁` and `0 < r₂`,
if `F` is continuous on `[0, ∞)²` and `exp (r₁ * x + r₂ * y) * F x y` is bounded on `[0, ∞)²`,
then the scaled product Gauss–Laguerre sum converges to
`∫ x in Ioi 0, ∫ y in Ioi 0, F x y`. -/
theorem tendsto_gaussLaguerreExpQuad_prod_scaled_of_continuousOn {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {F : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hbound : ∃ C : ℝ, ∀ x ∈ Set.Ici (0 : ℝ), ∀ y ∈ Set.Ici (0 : ℝ),
      |Real.exp (r₁ * x + r₂ * y) * F x y| ≤ C) :
    Filter.Tendsto
      (fun p : ℕ × ℕ ↦ ∑ i : Fin (p.1 + 1), ∑ j : Fin (p.2 + 1),
        gaussLaguerreExpWeight 0 (neg_lt_zero.mpr one_pos) (p.1 + 1) i *
          gaussLaguerreExpWeight 0 (neg_lt_zero.mpr one_pos) (p.2 + 1) j *
          ((1 / r₁) * (1 / r₂) *
            F (gaussLaguerreNode 0 (p.1 + 1) i / r₁)
              (gaussLaguerreNode 0 (p.2 + 1) j / r₂)))
      (Filter.atTop ×ˢ Filter.atTop)
      (𝓝 (∫ x in Set.Ioi (0 : ℝ), ∫ y in Set.Ioi (0 : ℝ), F x y)) := by
  obtain ⟨C, hC⟩ := hbound
  let Fs : ℝ → ℝ → ℝ := fun u v ↦ (1 / r₁) * (1 / r₂) * F (u / r₁) (v / r₂)
  have hFs_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Fs p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0) :=
    continuousOn_const.mul
      (hF_cont.comp ((continuousOn_fst.div_const r₁).prodMk (continuousOn_snd.div_const r₂))
        fun p hp ↦ ⟨div_nonneg hp.1 hr₁.le, div_nonneg hp.2 hr₂.le⟩)
  have hFs_bd : ∃ C' : ℝ, ∀ u ∈ Set.Ici (0 : ℝ), ∀ v ∈ Set.Ici (0 : ℝ),
      |Real.exp (u + v) * Fs u v| ≤ C' := by
    refine ⟨(1 / r₁) * (1 / r₂) * C, fun u (hu : 0 ≤ u) v (hv : 0 ≤ v) ↦ ?_⟩
    have hmul : Real.exp (u + v) * Fs u v =
        (1 / r₁) * (1 / r₂) *
          (Real.exp (r₁ * (u / r₁) + r₂ * (v / r₂)) * F (u / r₁) (v / r₂)) := by
      rw [mul_div_cancel₀ u hr₁.ne', mul_div_cancel₀ v hr₂.ne']
      simp only [Fs]
      ring
    rw [hmul, abs_mul, abs_of_pos (mul_pos (one_div_pos.mpr hr₁) (one_div_pos.mpr hr₂))]
    exact mul_le_mul_of_nonneg_left (hC (u / r₁) (div_nonneg hu hr₁.le) (v / r₂)
      (div_nonneg hv hr₂.le)) (mul_pos (one_div_pos.mpr hr₁) (one_div_pos.mpr hr₂)).le
  have htend := tendsto_gaussLaguerreExpQuad_prod_of_continuousOn hFs_cont hFs_bd
  have hint_eq : ∫ u in Set.Ioi (0 : ℝ), ∫ v in Set.Ioi (0 : ℝ), Fs u v =
      ∫ x in Set.Ioi (0 : ℝ), ∫ y in Set.Ioi (0 : ℝ), F x y := by
    have h1 : ∀ u : ℝ, ∫ v in Set.Ioi (0 : ℝ), Fs u v =
        (1 / r₁) * ∫ y in Set.Ioi (0 : ℝ), F (u / r₁) y := fun u ↦ by
      have hrew : (fun v : ℝ ↦ Fs u v) =
          fun v : ℝ ↦ (1 / r₁) * ((1 / r₂) * F (u / r₁) (v / r₂)) :=
        funext fun v ↦ by simp only [Fs]; ring
      rw [hrew, integral_const_mul, integral_Ioi_comp_div hr₂ (F (u / r₁))]
    simp_rw [h1]
    exact integral_Ioi_comp_div hr₁ (fun x ↦ ∫ y in Set.Ioi (0 : ℝ), F x y)
  rwa [hint_eq] at htend

end Quadrature
