module

public import PaperLib.Analysis.PDE.FractionalHeat.PoissonSemigroup
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lower Poisson Convolution Bound and Pointwise Abel–Poisson Limit

This module establishes the lower Cauchy–Poisson semigroup bound, weighted Cauchy tail
integrability, and pointwise Abel–Poisson boundary convergence for the one-dimensional fractional
heat equation `∂_t u + (-Δ)^{1/2} u = 0` on `ℝ`:

1. **Lower Poisson convolution bound and uniform tail integrability**: every nonnegative strong
   solution `v` on `ℝ × [τ, T)` dominates its forward Cauchy–Poisson semigroup convolution
   `P_s[v(·, s)](x, t) ≤ v(x, t)` for `τ ≤ s < t < T`, implying `v(·, s) ∈ MemCauchyTail1D` with a
   uniform weighted tail bound on compact subintervals `[τ, T₁] ⊆ [τ, T)`.
2. **Pointwise Abel–Poisson normal derivative**: exact Fubini–Abel integral identity and pointwise
   boundary convergence `(f x - P_0[f](x, y)) / y → (-Δ)_{PV}^{1/2} f(x)` as `y → 0⁺`.

## Main declarations

* `PaperLib.PDE.cauchyPoissonSemigroup1D_le_of_isStrongFracHeatSolution1D`,
  `PaperLib.PDE.integrable_cauchyHeatKernel1D_mul_of_isStrongFracHeatSolution1D`,
  `PaperLib.PDE.memCauchyTail1D_of_isStrongFracHeatSolution1D`,
  `PaperLib.PDE.exists_uniform_integral_cauchyTail_of_isStrongFracHeatSolution1D`
* `PaperLib.PDE.abelPoissonDiffQuot_eq_integral_Ioi`,
  `PaperLib.PDE.tendsto_abelPoissonDiffQuot`

## References

* Mateusz Dembny, Mikołaj Sierżęga, *A sharp Harnack bound for a nonlocal heat equation*,
  arXiv:2303.08186 (2023) (source licensed under CC BY 4.0).
-/

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace PaperLib.PDE

/-! ### 1. Lower Poisson convolution bound and uniform tail integrability -/

section LowerBoundAndTail

private def tentCutoff1D (R y : ℝ) : ℝ := max 0 (min 1 (R - |y|))

private lemma continuous_tentCutoff1D (R : ℝ) : Continuous (tentCutoff1D R) :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))

private lemma tentCutoff1D_nonneg (R y : ℝ) : 0 ≤ tentCutoff1D R y := le_max_left 0 _

private lemma tentCutoff1D_le_one (R y : ℝ) : tentCutoff1D R y ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

private lemma tentCutoff1D_eq_zero_of_le_abs {R y : ℝ} (hy : R ≤ |y|) : tentCutoff1D R y = 0 :=
  max_eq_left (min_le_of_right_le (by linarith))

private lemma tentCutoff1D_eq_one_of_abs_le {R y : ℝ} (hy : |y| ≤ R - 1) :
    tentCutoff1D R y = 1 := by
  rw [tentCutoff1D, min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma tendsto_tentCutoff1D_atTop (y : ℝ) :
    Tendsto (fun n : ℕ ↦ tentCutoff1D (n + 2 : ℝ) y) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil |y|)] with n hn
  have hceil : |y| ≤ (n : ℝ) := (Nat.le_ceil |y|).trans (Nat.cast_le.mpr hn)
  exact (tentCutoff1D_eq_one_of_abs_le (by linarith)).symm

private lemma continuous_cauchyHeatKernel1D_sub {r : ℝ} (hr : 0 < r) (x : ℝ) :
    Continuous (fun y ↦ cauchyHeatKernel1D (x - y) r) :=
  (Continuous.div₀ continuous_const (by fun_prop) fun _ ↦ by positivity).congr
    fun y ↦ (cauchyHeatKernel1D_eq_div hr.ne' (x - y)).symm

private lemma memCauchyTail1D_of_compact_support {φ : ℝ → ℝ} (hcont : Continuous φ) {R : ℝ}
    (hsupp : ∀ y, R ≤ |y| → φ y = 0) : MemCauchyTail1D φ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn (s := Icc (-R) R))
  refine MemCauchyTail1D.of_bounded (C := max M 0) hcont.aestronglyMeasurable fun y ↦ ?_
  rcases le_or_gt |y| R with hy | hy
  · exact (hM y (abs_le.mp hy)).trans (le_max_left _ _)
  · rw [hsupp y hy.le, abs_zero]; exact le_max_right _ _

private lemma integrable_of_compact_support_abs {φ : ℝ → ℝ} (hcont : Continuous φ) {R : ℝ}
    (hsupp : ∀ y, R ≤ |y| → φ y = 0) : Integrable φ volume := by
  refine hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun y hy ↦ ?_)
  rw [Function.mem_support] at hy
  exact abs_le.mp (not_lt.mp fun hlt ↦ hy (hsupp y hlt.le))

private lemma deriv_nonneg_of_isMaxOn_Ioc {f : ℝ → ℝ} {a r₀ : ℝ} (har : a < r₀)
    (hd : DifferentiableAt ℝ f r₀) (hmax : ∀ r ∈ Ioc a r₀, f r ≤ f r₀) :
    0 ≤ deriv f r₀ := by
  refine ge_of_tendsto (hd.hasDerivAt.tendsto_slope.mono_left
    (nhdsWithin_mono r₀ fun _ h ↦ ne_of_lt (mem_Iio.mp h))) ?_
  filter_upwards [Ioo_mem_nhdsLT har] with r hr
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (sub_neg.mpr hr.2).le)
    (sub_nonpos.mpr (hmax r ⟨hr.1, hr.2.le⟩))

private lemma cauchyPoissonSemigroup1D_tent_le_of_zero {v : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : IsStrongFracHeatSolution1D v 0 T) (hv_nn : ∀ x, ∀ r ∈ Ico 0 T, 0 ≤ v x r)
    {t₁ R : ℝ} (ht₁ : 0 < t₁) (ht₁T : t₁ < T) (hR : 1 < R) (x : ℝ) :
    cauchyPoissonSemigroup1D 0 (fun y ↦ tentCutoff1D R y * v y 0) x t₁ ≤ v x t₁ := by
  have h0T : (0 : ℝ) ∈ Ico 0 T := left_mem_Ico.mpr (ht₁.trans ht₁T)
  let ν : ℝ → ℝ := fun y ↦ v y 0
  have hν_cont : Continuous ν :=
    hv.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) fun _ ↦
      ⟨mem_univ _, h0T⟩
  let φ : ℝ → ℝ := fun y ↦ tentCutoff1D R y * ν y
  have hφ_cont : Continuous φ := (continuous_tentCutoff1D R).mul hν_cont
  have hφ_nn : ∀ y, 0 ≤ φ y := fun y ↦ mul_nonneg (tentCutoff1D_nonneg R y) (hv_nn y 0 h0T)
  have hφ_le_ν : ∀ y, φ y ≤ ν y := fun y ↦
    mul_le_of_le_one_left (hv_nn y 0 h0T) (tentCutoff1D_le_one R y)
  have hφ_supp : ∀ y, R ≤ |y| → φ y = 0 := fun y hy ↦ by
    simp [φ, tentCutoff1D_eq_zero_of_le_abs hy]
  have hφ_tail : MemCauchyTail1D φ :=
    memCauchyTail1D_of_compact_support hφ_cont hφ_supp
  have hφ_int : Integrable φ volume := integrable_of_compact_support_abs hφ_cont hφ_supp
  let V : ℝ → ℝ → ℝ := cauchyPoissonSemigroup1D 0 φ
  have hV_sol : IsStrongFracHeatSolution1D V 0 T :=
    (isGlobalStrongFracHeatSolution1D_cauchyPoissonSemigroup1D hφ_cont hφ_tail
      0).isStrongFracHeatSolution1D (ht₁.trans ht₁T)
  have hV_far : ∀ y r, R + 1 ≤ |y| → r ∈ Icc 0 t₁ →
      V y r ≤ (t₁ / (Real.pi * (|y| - R) ^ 2)) * ∫ z, φ z := by
    intro y r hy hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · simp only [V, cauchyPoissonSemigroup1D_self, hφ_supp y (by linarith)]
      exact mul_nonneg (div_nonneg ht₁.le (by positivity)) (integral_nonneg hφ_nn)
    · dsimp only [V]
      rw [cauchyPoissonSemigroup1D_of_lt hr_pos, sub_zero, ← integral_const_mul]
      have hker_int : Integrable (fun z ↦ cauchyHeatKernel1D (y - z) r * φ z) volume := by
        refine (hφ_int.const_mul (Real.pi * r)⁻¹).mono'
          ((continuous_cauchyHeatKernel1D_sub hr_pos y).mul hφ_cont).aestronglyMeasurable
          (Eventually.of_forall fun z ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (cauchyHeatKernel1D_nonneg hr_pos.le _) (hφ_nn z)),
          cauchyHeatKernel1D_eq_inv_sq]
        refine mul_le_mul_of_nonneg_right ?_ (hφ_nn z)
        exact mul_le_of_le_one_right (inv_nonneg.mpr (mul_pos Real.pi_pos hr_pos).le)
          (inv_le_one_of_one_le₀ (by linarith [div_nonneg (sq_nonneg (y - z)) (sq_nonneg r)]))
      refine integral_mono hker_int (hφ_int.const_mul _) fun z ↦ ?_
      rcases le_or_gt R |z| with hzR | hzR
      · simp [hφ_supp z hzR]
      · have hdiff_ge : |y| - R ≤ |y - z| := by linarith [abs_sub_abs_le_abs_sub y z]
        have hdiff_pos : 0 < |y| - R := by linarith
        rw [cauchyHeatKernel1D_eq_div hr_pos.ne']
        refine mul_le_mul_of_nonneg_right ?_ (hφ_nn z)
        refine div_le_div₀ ht₁.le hr.2 (by positivity) ?_
        have hsq : (|y| - R) ^ 2 ≤ (y - z) ^ 2 := by nlinarith [sq_abs (y - z)]
        exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg r]) Real.pi_pos.le
  suffices hbound : ∀ η > 0, V x t₁ - v x t₁ ≤ η * (t₁ + 1) by
    have hlim : Tendsto (fun η : ℝ ↦ η * (t₁ + 1)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun η : ℝ ↦ η * (t₁ + 1)) := by fun_prop
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
    linarith [le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      (Filter.eventually_of_mem self_mem_nhdsWithin fun η hη ↦ hbound η (mem_Ioi.mp hη))]
  intro η hη
  let Iφ : ℝ := ∫ z, φ z
  have hIφ_nn : 0 ≤ Iφ := integral_nonneg hφ_nn
  let L : ℝ := R + 1 + Real.sqrt (2 * t₁ * Iφ / (Real.pi * η))
  have hL_ge : R + 1 ≤ L := by
    dsimp only [L]; linarith [Real.sqrt_nonneg (2 * t₁ * Iφ / (Real.pi * η))]
  let W : ℝ → ℝ → ℝ := fun y r ↦ V y r - v y r - η * (r + 1)
  have hW_far : ∀ y r, L ≤ |y| → r ∈ Icc 0 t₁ → W y r < 0 := by
    intro y r hy hr
    have hyR_lt : Real.sqrt (2 * t₁ * Iφ / (Real.pi * η)) < |y| - R :=
      by dsimp only [L] at hy; linarith
    have hyR_sq : 2 * t₁ * Iφ / (Real.pi * η) < (|y| - R) ^ 2 := by
      have hsq := Real.sq_sqrt (show 0 ≤ 2 * t₁ * Iφ / (Real.pi * η) by positivity)
      nlinarith [hyR_lt, Real.sqrt_nonneg (2 * t₁ * Iφ / (Real.pi * η))]
    have hden_pos : 0 < Real.pi * (|y| - R) ^ 2 := by
      have hdiff_pos : 0 < |y| - R := by linarith
      positivity
    have hV_lt : V y r < η / 2 := by
      refine (hV_far y r (hL_ge.trans hy) hr).trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ hden_pos two_pos]
      rw [div_lt_iff₀ (mul_pos Real.pi_pos hη)] at hyR_sq
      dsimp only [Iφ] at hyR_sq
      calc (t₁ * ∫ z, φ z) * 2 = 2 * t₁ * ∫ z, φ z := by ring
        _ < (|y| - R) ^ 2 * (Real.pi * η) := hyR_sq
        _ = η * (Real.pi * (|y| - R) ^ 2) := by ring
    have hv_r : 0 ≤ v y r := hv_nn y r ⟨hr.1, hr.2.trans_lt ht₁T⟩
    dsimp only [W]; nlinarith [hr.1]
  by_contra! hnot
  have hW_cont : ContinuousOn (Function.uncurry W) (Icc (-L) L ×ˢ Icc 0 t₁) := by
    have hsub : (Icc (-L) L : Set ℝ) ×ˢ Icc 0 t₁ ⊆ univ ×ˢ Ico 0 T :=
      prod_mono (subset_univ _) (Icc_subset_Ico_right ht₁T)
    exact ((hV_sol.continuousOn.mono hsub).sub (hv.continuousOn.mono hsub)).sub
      (continuous_const.mul (continuous_snd.add continuous_const)).continuousOn
  obtain ⟨⟨x₀, r₀⟩, hp₀_mem, hp₀_max⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨((0 : ℝ), (0 : ℝ)), ⟨by linarith, by linarith⟩, ⟨le_rfl, ht₁.le⟩⟩ hW_cont
  simp only [mem_prod, mem_Icc] at hp₀_mem
  rw [isMaxOn_iff] at hp₀_max
  have hx_mem : (x, t₁) ∈ (Icc (-L) L : Set ℝ) ×ˢ Icc 0 t₁ := by
    refine ⟨?_, ⟨ht₁.le, le_rfl⟩⟩
    by_contra hx_not; rw [mem_Icc, not_and_or, not_le, not_le] at hx_not
    have hL_lt : L < |x| := by
      rcases hx_not with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have := hW_far x t₁ hL_lt.le ⟨ht₁.le, le_rfl⟩; dsimp only [W] at this; linarith
  have hW_pos : 0 < W x₀ r₀ := by
    have hle := hp₀_max (x, t₁) hx_mem; dsimp only [Function.uncurry, W] at hle ⊢; linarith
  have hr₀_pos : 0 < r₀ := by
    rcases eq_or_lt_of_le hp₀_mem.2.1 with h0 | hpos
    · exfalso; rw [← h0] at hW_pos; dsimp only [W, V] at hW_pos
      rw [cauchyPoissonSemigroup1D_self] at hW_pos; linarith [hφ_le_ν x₀]
    · exact hpos
  have hr₀_mem : r₀ ∈ Ioo 0 T := ⟨hr₀_pos, hp₀_mem.2.2.trans_lt ht₁T⟩
  have hglobal : ∀ y : ℝ, ∀ r ∈ Icc 0 t₁, W y r ≤ W x₀ r₀ := fun y r hr ↦ by
    by_cases hyL : |y| ≤ L
    · exact hp₀_max (y, r) ⟨abs_le.mp hyL, hr⟩
    · exact (hW_far y r (not_le.mp hyL).le hr).le.trans hW_pos.le
  have hdt_ge : 0 ≤ deriv (fun r ↦ W x₀ r) r₀ :=
    deriv_nonneg_of_isMaxOn_Ioc hr₀_pos
      (((hV_sol.differentiableAt_time x₀ hr₀_mem).sub (hv.differentiableAt_time x₀ hr₀_mem)).sub
        ((differentiableAt_id.add_const (1 : ℝ)).const_mul η))
      fun r hr ↦ hglobal x₀ r ⟨hr.1.le, hr.2.trans hp₀_mem.2.2⟩
  have hdx_ge : 0 ≤ -deriv (fun r ↦ V x₀ r) r₀ - (-deriv (fun r ↦ v x₀ r) r₀) :=
    (((hV_sol.hasPVHalfLaplacian1DAt x₀ hr₀_mem).sub
      (hv.hasPVHalfLaplacian1DAt x₀ hr₀_mem)).sub_const (η * (r₀ + 1))).nonneg_of_isMaxOn_univ
      fun y _ ↦ hglobal y r₀ hp₀_mem.2
  have hdt_eq : deriv (fun r ↦ W x₀ r) r₀ =
      deriv (fun r ↦ V x₀ r) r₀ - deriv (fun r ↦ v x₀ r) r₀ - η := by
    have hlin : HasDerivAt (fun r : ℝ ↦ η * (r + 1)) η r₀ := by
      simpa using ((hasDerivAt_id' r₀).add_const (1 : ℝ)).const_mul η
    exact (((hV_sol.differentiableAt_time x₀ hr₀_mem).hasDerivAt.sub
      (hv.differentiableAt_time x₀ hr₀_mem).hasDerivAt).sub hlin).deriv
  linarith

private lemma cauchyPoissonSemigroup1D_le_of_zero {v : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : IsStrongFracHeatSolution1D v 0 T) (hv_nn : ∀ x, ∀ r ∈ Ico 0 T, 0 ≤ v x r)
    {t₁ : ℝ} (ht₁ : 0 < t₁) (ht₁T : t₁ < T) (x : ℝ) :
    Integrable (fun y ↦ cauchyHeatKernel1D (x - y) t₁ * v y 0) volume ∧
      cauchyPoissonSemigroup1D 0 (fun y ↦ v y 0) x t₁ ≤ v x t₁ := by
  have h0T : (0 : ℝ) ∈ Ico 0 T := left_mem_Ico.mpr (ht₁.trans ht₁T)
  let g : ℕ → ℝ → ℝ≥0∞ := fun n y ↦
    ENNReal.ofReal (cauchyHeatKernel1D (x - y) t₁ * (tentCutoff1D (n + 2 : ℝ) y * v y 0))
  let g_lim : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (cauchyHeatKernel1D (x - y) t₁ * v y 0)
  have hν_cont : Continuous (fun y ↦ v y 0) :=
    hv.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) fun _ ↦
      ⟨mem_univ _, h0T⟩
  have hk_cont : Continuous (fun y ↦ cauchyHeatKernel1D (x - y) t₁) :=
    continuous_cauchyHeatKernel1D_sub ht₁ x
  have hg_meas : ∀ n : ℕ, Measurable (g n) := fun n ↦
    ((hk_cont.mul ((continuous_tentCutoff1D _).mul hν_cont)).measurable).ennreal_ofReal
  have hg_mono : Monotone g := by
    intro m n hmn y; dsimp only [g]; refine ENNReal.ofReal_le_ofReal ?_
    have hnn : 0 ≤ cauchyHeatKernel1D (x - y) t₁ * v y 0 :=
      mul_nonneg (cauchyHeatKernel1D_nonneg ht₁.le _) (hv_nn y 0 h0T)
    have hmn' : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
    have htent_le : tentCutoff1D (m + 2 : ℝ) y ≤ tentCutoff1D (n + 2 : ℝ) y :=
      max_le_max_left 0 (min_le_min_left 1 (by linarith))
    calc cauchyHeatKernel1D (x - y) t₁ * (tentCutoff1D (m + 2 : ℝ) y * v y 0)
        = (cauchyHeatKernel1D (x - y) t₁ * v y 0) * tentCutoff1D (m + 2 : ℝ) y := by ring
      _ ≤ (cauchyHeatKernel1D (x - y) t₁ * v y 0) * tentCutoff1D (n + 2 : ℝ) y :=
          mul_le_mul_of_nonneg_left htent_le hnn
      _ = cauchyHeatKernel1D (x - y) t₁ * (tentCutoff1D (n + 2 : ℝ) y * v y 0) := by ring
  have hg_sup : (⨆ n : ℕ, g n) = g_lim := by
    ext y; rw [iSup_apply]
    refine tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn ↦ hg_mono hmn y) ?_
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((((tendsto_tentCutoff1D_atTop y).mul_const (v y 0)).const_mul
        (cauchyHeatKernel1D (x - y) t₁)).trans_eq (by ring_nf))
  have hsup_le : ∫⁻ y, g_lim y ≤ ENNReal.ofReal (v x t₁) := by
    rw [← hg_sup]; simp only [iSup_apply]
    rw [lintegral_iSup hg_meas hg_mono, iSup_le_iff]; intro n
    have hR : (1 : ℝ) < (n + 2 : ℝ) := by exact_mod_cast (by omega : 1 < n + 2)
    have hle := cauchyPoissonSemigroup1D_tent_le_of_zero hv hv_nn ht₁ ht₁T hR x
    rw [cauchyPoissonSemigroup1D_of_lt ht₁, sub_zero] at hle
    have hfin_int : Integrable
        (fun y ↦ cauchyHeatKernel1D (x - y) t₁ * (tentCutoff1D (n + 2 : ℝ) y * v y 0)) volume :=
      integrable_of_compact_support_abs (R := (n + 2 : ℝ))
        (hk_cont.mul ((continuous_tentCutoff1D _).mul hν_cont))
        fun y (hy : (n + 2 : ℝ) ≤ |y|) ↦ by simp [tentCutoff1D_eq_zero_of_le_abs hy]
    rw [← ofReal_integral_eq_lintegral_ofReal hfin_int (Eventually.of_forall fun y ↦
      mul_nonneg (cauchyHeatKernel1D_nonneg ht₁.le _)
        (mul_nonneg (tentCutoff1D_nonneg _ y) (hv_nn y 0 h0T)))]
    exact ENNReal.ofReal_le_ofReal hle
  have hnn : ∀ y, 0 ≤ cauchyHeatKernel1D (x - y) t₁ * v y 0 := fun y ↦
    mul_nonneg (cauchyHeatKernel1D_nonneg ht₁.le _) (hv_nn y 0 h0T)
  have hint : Integrable (fun y ↦ cauchyHeatKernel1D (x - y) t₁ * v y 0) volume := by
    refine ⟨(hk_cont.mul hν_cont).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)]
    exact hsup_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [cauchyPoissonSemigroup1D_of_lt ht₁, sub_zero,
    ← ENNReal.ofReal_le_ofReal_iff (hv_nn x t₁ ⟨ht₁.le, ht₁T⟩),
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)]
  exact hsup_le

private lemma isStrongFracHeatSolution1D_shift_left {v : ℝ → ℝ → ℝ} {τ T s : ℝ}
    (hv : IsStrongFracHeatSolution1D v τ T) (hs : τ ≤ s) :
    IsStrongFracHeatSolution1D (fun y r ↦ v y (r + s)) 0 (T - s) := by
  have hv_sub : IsStrongFracHeatSolution1D v (0 + s) ((T - s) + s) := by
    have hIco : Ico (0 + s) ((T - s) + s) ⊆ Ico τ T :=
      fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hIoo : Ioo (0 + s) ((T - s) + s) ⊆ Ioo τ T :=
      fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
    exact isStrongFracHeatSolution1D_iff.mpr ⟨hv.continuousOn.mono (prod_mono Subset.rfl hIco),
      ⟨fun x _ hr ↦ hv.differentiableAt_time x (hIoo hr),
        hv.continuousOn_deriv_time.mono (prod_mono Subset.rfl hIoo)⟩,
      fun x _ hr ↦ hv.hasPVHalfLaplacian1DAt x (hIoo hr)⟩
  exact hv_sub.comp_add_time s

public section

/-- Lower Poisson convolution bound: for a nonnegative strong fractional heat solution `v` on
`ℝ × [τ, T)` and `τ ≤ s < t < T`, the forward Cauchy–Poisson semigroup convolution at time `s`
satisfies `cauchyPoissonSemigroup1D s (fun y ↦ v y s) x t ≤ v x t`. -/
theorem cauchyPoissonSemigroup1D_le_of_isStrongFracHeatSolution1D {v : ℝ → ℝ → ℝ} {τ T s t : ℝ}
    (hv : IsStrongFracHeatSolution1D v τ T) (hv_nn : ∀ x, ∀ r ∈ Set.Ico τ T, 0 ≤ v x r)
    (hs : τ ≤ s) (hst : s < t) (htT : t < T) (x : ℝ) :
    cauchyPoissonSemigroup1D s (fun y ↦ v y s) x t ≤ v x t := by
  have hle := (cauchyPoissonSemigroup1D_le_of_zero (isStrongFracHeatSolution1D_shift_left hv hs)
    (fun y r hr ↦ hv_nn y (r + s) ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    (sub_pos.mpr hst) (by linarith) x).2
  rw [cauchyPoissonSemigroup1D_of_lt (sub_pos.mpr hst), sub_zero, sub_add_cancel] at hle
  rw [cauchyPoissonSemigroup1D_of_lt hst]
  simpa using hle

/-- Spatial Lebesgue integrability of `y ↦ cauchyHeatKernel1D (x - y) (t - s) * v y s` for a
nonnegative strong fractional heat solution `v` on `ℝ × [τ, T)` and `τ ≤ s < t < T`. -/
theorem integrable_cauchyHeatKernel1D_mul_of_isStrongFracHeatSolution1D
    {v : ℝ → ℝ → ℝ} {τ T s t : ℝ}
    (hv : IsStrongFracHeatSolution1D v τ T) (hv_nn : ∀ x, ∀ r ∈ Set.Ico τ T, 0 ≤ v x r)
    (hs : τ ≤ s) (hst : s < t) (htT : t < T) (x : ℝ) :
    Integrable (fun y ↦ cauchyHeatKernel1D (x - y) (t - s) * v y s) volume := by
  simpa using (cauchyPoissonSemigroup1D_le_of_zero (isStrongFracHeatSolution1D_shift_left hv hs)
    (fun y r hr ↦ hv_nn y (r + s) ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    (sub_pos.mpr hst) (by linarith) x).1

end

private lemma div_one_add_sq_le_const_mul_cauchyHeatKernel1D {r : ℝ} (hr : 0 < r) (y : ℝ) :
    (1 + y ^ 2)⁻¹ ≤ (Real.pi * max (r ^ 2) 1 / r) * cauchyHeatKernel1D (0 - y) r := by
  rw [cauchyHeatKernel1D_eq_div hr.ne', zero_sub, neg_sq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hr_ne : r ≠ 0 := hr.ne'
  have hden1 : 0 < 1 + y ^ 2 := by positivity
  have heq : (Real.pi * max (r ^ 2) 1 / r) * (r / (Real.pi * (r ^ 2 + y ^ 2))) =
      max (r ^ 2) 1 / (r ^ 2 + y ^ 2) := by field_simp [hpi, hr_ne]
  rw [heq, inv_eq_one_div, div_le_div_iff₀ hden1 (by positivity)]
  have hm1 : r ^ 2 ≤ max (r ^ 2) 1 := le_max_left _ _
  have hm2 : 1 ≤ max (r ^ 2) 1 := le_max_right _ _
  nlinarith [sq_nonneg y]

public section

/-- Weighted Cauchy tail integrability `MemCauchyTail1D (fun y ↦ v y s)` on every time slice
`s ∈ [τ, T)` of a nonnegative strong fractional heat solution `v` on `ℝ × [τ, T)`. -/
theorem memCauchyTail1D_of_isStrongFracHeatSolution1D {v : ℝ → ℝ → ℝ} {τ T s : ℝ}
    (hv : IsStrongFracHeatSolution1D v τ T) (hv_nn : ∀ x, ∀ r ∈ Set.Ico τ T, 0 ≤ v x r)
    (hs : s ∈ Set.Ico τ T) :
    MemCauchyTail1D (fun y ↦ v y s) := by
  let t : ℝ := (s + T) / 2
  have hst : s < t := by dsimp only [t]; linarith [hs.2]
  have htT : t < T := by dsimp only [t]; linarith [hs.2]
  have hint := integrable_cauchyHeatKernel1D_mul_of_isStrongFracHeatSolution1D hv hv_nn hs.1 hst
    htT 0
  have hcont : Continuous (fun y ↦ v y s) :=
    hv.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) fun _ ↦ ⟨mem_univ _, hs⟩
  rw [memCauchyTail1D_iff]
  refine (hint.const_mul (Real.pi * max ((t - s) ^ 2) 1 / (t - s))).mono'
    ((Continuous.div₀ hcont (by fun_prop) fun _ ↦ by positivity).aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  have hvy_nn : 0 ≤ v y s := hv_nn y s hs
  rw [Real.norm_of_nonneg (div_nonneg hvy_nn (by positivity)), div_eq_mul_inv, mul_comm (v y s),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (div_one_add_sq_le_const_mul_cauchyHeatKernel1D (sub_pos.mpr hst) y) hvy_nn

/-- Uniform weighted Cauchy tail bound `sup_{s ∈ [τ, T₁]} ∫ y, v(y, s) / (1 + y²) ≤ M` on every
compact subinterval `[τ, T₁] ⊆ [τ, T)` for a nonnegative strong fractional heat solution `v`. -/
theorem exists_uniform_integral_cauchyTail_of_isStrongFracHeatSolution1D
    {v : ℝ → ℝ → ℝ} {τ T T₁ : ℝ}
    (hv : IsStrongFracHeatSolution1D v τ T) (hv_nn : ∀ x, ∀ r ∈ Set.Ico τ T, 0 ≤ v x r)
    (hT₁ : T₁ < T) :
    ∃ M ≥ 0, ∀ s ∈ Set.Icc τ T₁, ∫ y, v y s / (1 + y ^ 2) ≤ M := by
  rcases lt_or_ge T₁ τ with hlt | hle
  · exact ⟨0, le_rfl, fun _ hs ↦ absurd (hs.1.trans hs.2) (not_le.mpr hlt)⟩
  · let T₂ : ℝ := (T₁ + T) / 2
    have hT₁T₂ : T₁ < T₂ := by dsimp only [T₂]; linarith
    have hT₂T : T₂ < T := by dsimp only [T₂]; linarith
    let C : ℝ := Real.pi * max ((T₂ - τ) ^ 2) 1 / (T₂ - T₁)
    have hC_nn : 0 ≤ C := by
      have : 0 < max ((T₂ - τ) ^ 2) 1 := lt_max_of_lt_right zero_lt_one; positivity
    have hv0_nn : 0 ≤ v 0 T₂ := hv_nn 0 T₂ ⟨by linarith, hT₂T⟩
    refine ⟨C * v 0 T₂, mul_nonneg hC_nn hv0_nn, fun s hs ↦ ?_⟩
    have hsT₂ : s < T₂ := hs.2.trans_lt hT₁T₂
    have hr : 0 < T₂ - s := sub_pos.mpr hsT₂
    have htail := memCauchyTail1D_of_isStrongFracHeatSolution1D hv hv_nn ⟨hs.1, hsT₂.trans hT₂T⟩
    have hint_k := integrable_cauchyHeatKernel1D_mul_of_isStrongFracHeatSolution1D
      hv hv_nn hs.1 hsT₂ hT₂T 0
    have hpt : ∀ y : ℝ, v y s / (1 + y ^ 2) ≤ C * (cauchyHeatKernel1D (0 - y) (T₂ - s) * v y s) :=
      fun y ↦ by
        have hvy_nn : 0 ≤ v y s := hv_nn y s ⟨hs.1, hsT₂.trans hT₂T⟩
        have hC_ge : Real.pi * max ((T₂ - s) ^ 2) 1 / (T₂ - s) ≤ C := by
          dsimp only [C]
          refine div_le_div₀ (by positivity) ?_ (sub_pos.mpr hT₁T₂) (by linarith [hs.2])
          refine mul_le_mul_of_nonneg_left (max_le_max_right 1 ?_) Real.pi_pos.le
          nlinarith [hs.1, hs.2]
        rw [div_eq_mul_inv, mul_comm (v y s), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          ((div_one_add_sq_le_const_mul_cauchyHeatKernel1D hr y).trans
            (mul_le_mul_of_nonneg_right hC_ge (cauchyHeatKernel1D_nonneg hr.le _))) hvy_nn
    have hconv := cauchyPoissonSemigroup1D_le_of_isStrongFracHeatSolution1D
      hv hv_nn hs.1 hsT₂ hT₂T 0
    rw [cauchyPoissonSemigroup1D_of_lt hsT₂] at hconv
    calc ∫ y, v y s / (1 + y ^ 2)
        ≤ ∫ y, C * (cauchyHeatKernel1D (0 - y) (T₂ - s) * v y s) :=
          integral_mono htail.integrable (hint_k.const_mul C) hpt
      _ = C * ∫ y, cauchyHeatKernel1D (0 - y) (T₂ - s) * v y s := integral_const_mul _ _
      _ ≤ C * v 0 T₂ := mul_le_mul_of_nonneg_left hconv hC_nn

end

end LowerBoundAndTail

/-! ### 2. Abel–Poisson normal derivative and Schwarz reflection duality -/

section AbelPoissonAndReflection

private lemma integrableOn_Ioi_inv_sq_pv {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun h : ℝ ↦ (h ^ 2)⁻¹) (Ioi ε) volume :=
  (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hε).congr_fun
    (fun h hh ↦ by
      dsimp only
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hε.trans hh).le,
        Real.rpow_natCast]) measurableSet_Ioi

private lemma integral_Ioi_inv_sq_pv {ε : ℝ} (hε : 0 < ε) :
    ∫ h : ℝ in Ioi ε, (h ^ 2)⁻¹ = ε⁻¹ := by
  have hcongr : ∫ h : ℝ in Ioi ε, (h ^ 2)⁻¹ = ∫ h : ℝ in Ioi ε, h ^ (-2 : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioi fun h hh ↦ by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hε.trans hh).le,
        Real.rpow_natCast]
  rw [hcongr, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hε,
    show (-2 : ℝ) + 1 = -1 by ring, Real.rpow_neg_one]; ring

private lemma indicator_Ioi_add_eq (g : ℝ → ℝ) (x ε : ℝ) :
    (fun h ↦ (Ioi (x + ε)).indicator g (x + h)) = (Ioi ε).indicator (fun h ↦ g (x + h)) := by
  ext h; by_cases hh : ε < h
  · rw [indicator_of_mem (show x + h ∈ Ioi (x + ε) by simp only [mem_Ioi]; linarith),
      indicator_of_mem hh]
  · rw [indicator_of_notMem (show x + h ∉ Ioi (x + ε) by simp only [mem_Ioi]; linarith),
      indicator_of_notMem hh]

private lemma indicator_Iio_sub_eq (g : ℝ → ℝ) (x ε : ℝ) :
    (fun h ↦ (Iio (x - ε)).indicator g (x - h)) = (Ioi ε).indicator (fun h ↦ g (x - h)) := by
  ext h; by_cases hh : ε < h
  · rw [indicator_of_mem (show x - h ∈ Iio (x - ε) by simp only [mem_Iio]; linarith),
      indicator_of_mem hh]
  · rw [indicator_of_notMem (show x - h ∉ Iio (x - ε) by simp only [mem_Iio]; linarith),
      indicator_of_notMem hh]

private lemma integrableOn_Ioi_comp_add (g : ℝ → ℝ) (x ε : ℝ) :
    IntegrableOn (fun h ↦ g (x + h)) (Ioi ε) volume ↔ IntegrableOn g (Ioi (x + ε)) volume := by
  rw [← integrable_indicator_iff measurableSet_Ioi, ← integrable_indicator_iff measurableSet_Ioi,
    ← indicator_Ioi_add_eq]
  exact ⟨fun h ↦ by simpa using h.comp_add_left (-x), fun h ↦ h.comp_add_left x⟩

private lemma setIntegral_Ioi_add_eq (g : ℝ → ℝ) (x ε : ℝ) :
    ∫ y in Ioi (x + ε), g y = ∫ h in Ioi ε, g (x + h) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← indicator_Ioi_add_eq, integral_add_left_eq_self]

private lemma integrableOn_Ioi_comp_sub (g : ℝ → ℝ) (x ε : ℝ) :
    IntegrableOn (fun h ↦ g (x - h)) (Ioi ε) volume ↔ IntegrableOn g (Iio (x - ε)) volume := by
  rw [← integrable_indicator_iff measurableSet_Ioi, ← integrable_indicator_iff measurableSet_Iio,
    ← indicator_Iio_sub_eq]
  exact ⟨fun h ↦ by simpa [sub_sub_cancel] using h.comp_sub_left x, fun h ↦ h.comp_sub_left x⟩

private lemma setIntegral_Iio_sub_eq (g : ℝ → ℝ) (x ε : ℝ) :
    ∫ y in Iio (x - ε), g y = ∫ h in Ioi ε, g (x - h) := by
  rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
    ← indicator_Iio_sub_eq, integral_sub_left_eq_self]

private lemma integrableOn_inv_sq_pvExterior1D {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    IntegrableOn (fun y : ℝ ↦ (|x - y| ^ 2)⁻¹) (pvExterior1D x ε) volume := by
  rw [pvExterior1D_eq_union hε.le x]
  exact (((integrableOn_Ioi_comp_sub _ x ε).mp ((integrableOn_Ioi_inv_sq_pv hε).congr_fun
    (fun h _ ↦ by rw [sq_abs, show x - (x - h) = h by ring]) measurableSet_Ioi)).union
    ((integrableOn_Ioi_comp_add _ x ε).mp ((integrableOn_Ioi_inv_sq_pv hε).congr_fun
    (fun h _ ↦ by rw [sq_abs, show x - (x + h) = -h by ring, neg_sq]) measurableSet_Ioi)))

private lemma setIntegral_inv_sq_pvExterior1D {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ∫ y : ℝ in pvExterior1D x ε, (|x - y| ^ 2)⁻¹ = 2 / ε := by
  have hint := integrableOn_inv_sq_pvExterior1D hε x
  rw [pvExterior1D_eq_union hε.le x] at hint ⊢
  have h1 : ∫ h : ℝ in Ioi ε, (|x - (x - h)| ^ 2)⁻¹ = ∫ h : ℝ in Ioi ε, (h ^ 2)⁻¹ :=
    setIntegral_congr_fun measurableSet_Ioi fun h _ ↦ by
      rw [sq_abs, show x - (x - h) = h by ring]
  have h2 : ∫ h : ℝ in Ioi ε, (|x - (x + h)| ^ 2)⁻¹ = ∫ h : ℝ in Ioi ε, (h ^ 2)⁻¹ :=
    setIntegral_congr_fun measurableSet_Ioi fun h _ ↦ by
      rw [sq_abs, show x - (x + h) = -h by ring, neg_sq]
  rw [setIntegral_union (disjoint_Iio_Ioi_pvExterior1D hε.le x) measurableSet_Ioi
      (hint.mono_set subset_union_left) (hint.mono_set subset_union_right),
    setIntegral_Iio_sub_eq, setIntegral_Ioi_add_eq, h1, h2, integral_Ioi_inv_sq_pv hε]
  ring

private lemma integrableOn_pvDiff_iff_integrableOn_div_sq {f : ℝ → ℝ} {x ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y ↦ (f x - f y) / |x - y| ^ 2) (pvExterior1D x ε) volume ↔
      IntegrableOn (fun y ↦ f y / |x - y| ^ 2) (pvExterior1D x ε) volume := by
  have hconst : IntegrableOn (fun y ↦ f x / |x - y| ^ 2) (pvExterior1D x ε) volume :=
    ((integrableOn_inv_sq_pvExterior1D hε x).const_mul (f x)).congr
      (Eventually.of_forall fun y ↦ (div_eq_mul_inv (f x) (|x - y| ^ 2)).symm)
  exact ⟨fun h ↦ (hconst.sub h).congr_fun
      (fun y _ ↦ by dsimp only [Pi.sub_apply]; ring) (measurableSet_pvExterior1D x ε),
    fun h ↦ (hconst.sub h).congr_fun
      (fun y _ ↦ by dsimp only [Pi.sub_apply]; ring) (measurableSet_pvExterior1D x ε)⟩

private lemma inv_sq_sub_le_inv_one_add_sq {x y ε : ℝ} (hε : 0 < ε)
    (hy : y ∈ pvExterior1D x ε) :
    (|x - y| ^ 2)⁻¹ ≤ ((1 + 2 * x ^ 2 + 2 * ε ^ 2) / ε ^ 2) * (1 + y ^ 2)⁻¹ := by
  rw [mem_pvExterior1D] at hy
  have hpos_xy : 0 < |x - y| ^ 2 := sq_pos_of_pos (hε.trans hy)
  have hsq : ε ^ 2 < (x - y) ^ 2 := by nlinarith [sq_abs (x - y)]
  have hident : ε ^ 2 * (1 + y ^ 2) ≤ (1 + 2 * x ^ 2 + 2 * ε ^ 2) * |x - y| ^ 2 := by
    rw [sq_abs]
    have hdiff : (1 + 2 * x ^ 2 + 2 * ε ^ 2) * (x - y) ^ 2 - ε ^ 2 * (1 + y ^ 2) =
        (1 + 2 * x ^ 2) * ((x - y) ^ 2 - ε ^ 2) + ε ^ 2 * (2 * x - y) ^ 2 := by ring
    have h1 : 0 ≤ (1 + 2 * x ^ 2) * ((x - y) ^ 2 - ε ^ 2) :=
      mul_nonneg (by positivity) (by linarith)
    linarith [hdiff, mul_nonneg (sq_nonneg ε) (sq_nonneg (2 * x - y))]
  rw [inv_eq_one_div, inv_eq_one_div, div_mul_div_comm, mul_one,
    div_le_div_iff₀ hpos_xy (by positivity)]
  linarith

private lemma MemCauchyTail1D.integrableOn_div_sq_pvExterior1D {f : ℝ → ℝ}
    (htail : MemCauchyTail1D f) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y ↦ f y / |x - y| ^ 2) (pvExterior1D x ε) volume := by
  have hmeas_inv : Measurable (fun y : ℝ ↦ (|x - y| ^ 2)⁻¹) :=
    (((continuous_const.sub continuous_id).abs.pow 2).measurable).inv
  have hmeas : AEStronglyMeasurable (fun y ↦ f y / |x - y| ^ 2)
      (volume.restrict (pvExterior1D x ε)) :=
    ((htail.aestronglyMeasurable.mul hmeas_inv.aestronglyMeasurable).congr
      (Eventually.of_forall fun y ↦ (div_eq_mul_inv (f y) (|x - y| ^ 2)).symm)).restrict
  refine ((htail.integrable.norm.const_mul ((1 + 2 * x ^ 2 + 2 * ε ^ 2) / ε ^ 2)
    ).integrableOn).mono' hmeas
    (ae_restrict_of_forall_mem (measurableSet_pvExterior1D x ε) fun y hy ↦ ?_)
  rw [Real.norm_eq_abs, abs_div, abs_sq, div_eq_mul_inv, Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : 0 < 1 + y ^ 2)]
  exact (mul_le_mul_of_nonneg_left (inv_sq_sub_le_inv_one_add_sq hε hy)
    (abs_nonneg (f y))).trans_eq (by ring)

private lemma MemCauchyTail1D.integrableOn_pvExterior1D {f : ℝ → ℝ}
    (htail : MemCauchyTail1D f) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y ↦ (f x - f y) / |x - y| ^ 2) (pvExterior1D x ε) volume :=
  (integrableOn_pvDiff_iff_integrableOn_div_sq hε).mpr
    (htail.integrableOn_div_sq_pvExterior1D x hε)

private lemma cauchyHeatKernel1D_sub_le_inv_one_add_sq {r M x z : ℝ} (hr : 0 < r) (hx : |x| ≤ M) :
    cauchyHeatKernel1D (x - z) r ≤
      ((r * (2 + 2 * M ^ 2)) / (Real.pi * min (r ^ 2) 1)) * (1 + z ^ 2)⁻¹ := by
  have hm_pos : 0 < min (r ^ 2) 1 := lt_min (sq_pos_of_pos hr) zero_lt_one
  have h1z_pos : 0 < 1 + z ^ 2 := by positivity
  have hden_pos : 0 < r ^ 2 + (x - z) ^ 2 := by positivity
  rw [cauchyHeatKernel1D_eq_div hr.ne', div_eq_mul_inv, mul_inv_rev,
    show ((r * (2 + 2 * M ^ 2)) / (Real.pi * min (r ^ 2) 1)) * (1 + z ^ 2)⁻¹ =
      r * Real.pi⁻¹ * ((2 + 2 * M ^ 2) * (min (r ^ 2) 1 * (1 + z ^ 2))⁻¹) by
        rw [div_eq_mul_inv, mul_inv_rev, mul_inv_rev]; ring]
  rw [mul_comm _ Real.pi⁻¹, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hr.le (inv_nonneg.mpr Real.pi_pos.le))
  rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
    div_le_div_iff₀ hden_pos (mul_pos hm_pos h1z_pos)]
  have hm1 : min (r ^ 2) 1 ≤ r ^ 2 := min_le_left _ _
  have hm2 : min (r ^ 2) 1 ≤ 1 := min_le_right _ _
  have hx_sq : x ^ 2 ≤ M ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
  have hpoly : 1 + z ^ 2 ≤ (2 + 2 * M ^ 2) * (1 + (x - z) ^ 2) := by
    have hid : (2 + 2 * x ^ 2) * (1 + (x - z) ^ 2) - (1 + z ^ 2) =
        1 + 2 * x ^ 2 * (x - z) ^ 2 + (2 * x - z) ^ 2 := by ring
    have h1 : 1 + z ^ 2 ≤ (2 + 2 * x ^ 2) * (1 + (x - z) ^ 2) := by
      linarith [hid, show 0 ≤ 1 + 2 * x ^ 2 * (x - z) ^ 2 + (2 * x - z) ^ 2 by positivity]
    nlinarith [h1, sq_nonneg (x - z)]
  have hstep1 : min (r ^ 2) 1 * (1 + z ^ 2) ≤
      min (r ^ 2) 1 * ((2 + 2 * M ^ 2) * (1 + (x - z) ^ 2)) :=
    mul_le_mul_of_nonneg_left hpoly hm_pos.le
  have hstep2 : min (r ^ 2) 1 * (1 + (x - z) ^ 2) ≤ r ^ 2 + (x - z) ^ 2 := by
    nlinarith [sq_nonneg (x - z)]
  have hstep3 : (2 + 2 * M ^ 2) * (min (r ^ 2) 1 * (1 + (x - z) ^ 2)) ≤
      (2 + 2 * M ^ 2) * (r ^ 2 + (x - z) ^ 2) :=
    mul_le_mul_of_nonneg_left hstep2 (by positivity)
  linarith

private lemma integrable_cauchyHeatKernel1D_mul_of_memCauchyTail1D {f : ℝ → ℝ}
    (hcont : Continuous f) (htail : MemCauchyTail1D f) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    Integrable (fun z : ℝ ↦ cauchyHeatKernel1D (x - z) r * f z) volume := by
  let C : ℝ := (r * (2 + 2 * |x| ^ 2)) / (Real.pi * min (r ^ 2) 1)
  refine (htail.integrable.norm.const_mul C).mono'
    ((continuous_cauchyHeatKernel1D_sub hr x).mul hcont).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (cauchyHeatKernel1D_pos hr _),
    Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 1 + z ^ 2), div_eq_mul_inv,
    mul_comm (|f z|), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (cauchyHeatKernel1D_sub_le_inv_one_add_sq hr le_rfl)
    (abs_nonneg _)

private lemma abelPoissonDiffQuot_eq_integral_univ {f : ℝ → ℝ} (hcont : Continuous f)
    (htail : MemCauchyTail1D f) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    (f x - cauchyPoissonSemigroup1D 0 f x y) / y =
      Real.pi⁻¹ * ∫ z : ℝ, (f x - f z) / (y ^ 2 + (x - z) ^ 2) := by
  have hint1 : Integrable (fun z ↦ cauchyHeatKernel1D (x - z) y * f x) volume :=
    (integrable_cauchyHeatKernel1D_sub hy x).mul_const (f x)
  have hint2 := integrable_cauchyHeatKernel1D_mul_of_memCauchyTail1D hcont htail hy x
  have hfx : f x = ∫ z, cauchyHeatKernel1D (x - z) y * f x := by
    rw [integral_mul_const, integral_cauchyHeatKernel1D_sub hy x, one_mul]
  rw [cauchyPoissonSemigroup1D_of_lt hy, sub_zero, div_eq_mul_inv, mul_comm]
  conv_lhs => rw [hfx, ← integral_sub hint1 hint2, ← integral_const_mul]
  rw [← integral_const_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hy_ne : y ≠ 0 := hy.ne'
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only [Pi.sub_apply]
  have hden : y ^ 2 + (x - z) ^ 2 ≠ 0 := by positivity
  rw [cauchyHeatKernel1D_eq_div hy_ne]; field_simp [hpi, hy_ne, hden]

private lemma setIntegral_Ioi_abelKernel_indicator {y a : ℝ} (hy : 0 < y) (ha : 0 < a) :
    ∫ s in Ioi (0 : ℝ), (Ioo 0 a).indicator (fun s ↦ 2 * s * y ^ 2 / (y ^ 2 + s ^ 2) ^ 2) s =
      a ^ 2 / (y ^ 2 + a ^ 2) := by
  have hderiv : ∀ s ∈ uIcc 0 a,
      HasDerivAt (fun r : ℝ ↦ r ^ 2 / (y ^ 2 + r ^ 2)) (2 * s * y ^ 2 / (y ^ 2 + s ^ 2) ^ 2) s := by
    intro s _
    have hd1 : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s :=
      ((hasDerivAt_id' s).pow 2).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun r : ℝ ↦ y ^ 2 + r ^ 2) (2 * s) s :=
      (((hasDerivAt_id' s).pow 2).const_add (y ^ 2)).congr_deriv (by ring)
    refine (hd1.div hd2 (by positivity)).congr_deriv ?_
    have hden : y ^ 2 + s ^ 2 ≠ 0 := by positivity
    field_simp [hden]; ring
  have hcont : Continuous (fun s : ℝ ↦ 2 * s * y ^ 2 / (y ^ 2 + s ^ 2) ^ 2) :=
    Continuous.div₀ (by fun_prop) (by fun_prop) fun _ ↦ by positivity
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 a)
  rw [intervalIntegral.integral_of_le ha.le] at hftc
  have hIoo_Ioc : (Ioo 0 a).indicator (fun s ↦ 2 * s * y ^ 2 / (y ^ 2 + s ^ 2) ^ 2) =ᵐ[volume]
      (Ioc 0 a).indicator (fun s ↦ 2 * s * y ^ 2 / (y ^ 2 + s ^ 2) ^ 2) := by
    filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := a))] with s hs
    have hne : s ≠ a := mem_singleton_iff.not.mp hs
    by_cases hs_mem : s ∈ Ioo 0 a
    · rw [indicator_of_mem hs_mem, indicator_of_mem (Ioo_subset_Ioc_self hs_mem)]
    · rw [indicator_of_notMem hs_mem, indicator_of_notMem fun h : s ∈ Ioc 0 a ↦
        hs_mem ⟨h.1, lt_of_le_of_ne h.2 hne⟩]
  rw [setIntegral_congr_ae measurableSet_Ioi (hIoo_Ioc.mono fun _ h _ ↦ h),
    ← integral_indicator measurableSet_Ioi, indicator_indicator,
    inter_eq_right.mpr Ioc_subset_Ioi_self, integral_indicator measurableSet_Ioc, hftc]
  simp

private lemma integrableOn_and_integral_Ioi_abelWeight {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun u : ℝ ↦ 2 * u * y ^ 2 / (y ^ 2 + u ^ 2) ^ 2) (Ioi 0) volume ∧
      ∫ u in Ioi (0 : ℝ), 2 * u * y ^ 2 / (y ^ 2 + u ^ 2) ^ 2 = 1 := by
  have hcont : Continuous (fun u : ℝ ↦ 2 * u * y ^ 2 / (y ^ 2 + u ^ 2) ^ 2) :=
    Continuous.div₀ (by fun_prop) (by fun_prop) fun _ ↦ by positivity
  have hderiv : ∀ u : ℝ, HasDerivAt (fun r : ℝ ↦ -(y ^ 2 / (y ^ 2 + r ^ 2)))
      (2 * u * y ^ 2 / (y ^ 2 + u ^ 2) ^ 2) u := by
    intro u
    have hd : HasDerivAt (fun r : ℝ ↦ y ^ 2 + r ^ 2) (2 * u) u :=
      (((hasDerivAt_id' u).pow 2).const_add (y ^ 2)).congr_deriv (by ring)
    refine (((hasDerivAt_const u (y ^ 2)).div hd (by positivity)).neg).congr_deriv ?_
    have hden : y ^ 2 + u ^ 2 ≠ 0 := by positivity
    field_simp [hden]; ring
  have hlim_top : Tendsto (fun r : ℝ ↦ -(y ^ 2 / (y ^ 2 + r ^ 2))) atTop (𝓝 0) := by
    have hden_top : Tendsto (fun r : ℝ ↦ y ^ 2 + r ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left atTop (y ^ 2) (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa using (tendsto_const_nhds.div_atTop hden_top).neg
  have hint_pos : IntegrableOn (fun u : ℝ ↦
    2 * u * y ^ 2 / (y ^ 2 + u ^ 2) ^ 2) (Ioi 0) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded 1 0
      (fun b ↦ hcont.integrableOn_Ioc) tendsto_id ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    dsimp only [id_eq]
    rw [intervalIntegral.integral_of_le hb]
    have hnn : ∀ u ∈ Ioc 0 b, ‖2 * u * y ^ 2 / (y ^ 2 + u ^ 2) ^ 2‖ =
        2 * u * y ^ 2 / (y ^ 2 + u ^ 2) ^ 2 := fun u hu ↦
      Real.norm_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg two_pos.le hu.1.le) (sq_nonneg y))
        (sq_nonneg _))
    rw [setIntegral_congr_fun measurableSet_Ioc hnn, ← intervalIntegral.integral_of_le hb,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
        (hcont.intervalIntegrable 0 b)]
    simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero, div_self (pow_ne_zero 2 hy.ne')]
    linarith [show 0 ≤ y ^ 2 / (y ^ 2 + b ^ 2) by positivity]
  have hcont_zero : ContinuousWithinAt (fun r : ℝ ↦ -(y ^ 2 / (y ^ 2 + r ^ 2))) (Ici 0) 0 :=
    (Continuous.neg (Continuous.div₀ continuous_const (by fun_prop) fun _ ↦ by positivity)
      ).continuousWithinAt
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont_zero (fun u _ ↦
    hderiv u) hint_pos hlim_top
  simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero, div_self (pow_ne_zero 2 hy.ne'),
    sub_neg_eq_add, zero_add] at hftc
  exact ⟨hint_pos, hftc⟩

/-- Exact Fubini–Abel identity expressing the forward difference quotient
`(f(x) - P_0[f](x, y)) / y` (`y > 0`) as a weighted average of truncated principal-value
half-Laplacians `I_s f(x)`. -/
public theorem abelPoissonDiffQuot_eq_integral_Ioi {f : ℝ → ℝ} (hcont : Continuous f)
    (htail : MemCauchyTail1D f) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    (f x - cauchyPoissonSemigroup1D 0 f x y) / y =
      ∫ s in Set.Ioi 0, truncHalfLaplacian1D s f x * (2 * s * y ^ 2 / (y ^ 2 + s ^ 2) ^ 2) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < |x - q.2|}
  let Ψ : ℝ → ℝ → ℝ := fun s z ↦ S.indicator (fun q ↦
    ((f x - f q.2) / |x - q.2| ^ 2) * (2 * q.1 * y ^ 2 / (y ^ 2 + q.1 ^ 2) ^ 2)) (s, z)
  have hS_open : IsOpen S :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst (continuous_const.sub continuous_snd).abs)
  have hΨ_meas : AEStronglyMeasurable (Function.uncurry Ψ) (μ.prod volume) := by
    have hbase : ContinuousOn (fun q : ℝ × ℝ ↦
        ((f x - f q.2) / |x - q.2| ^ 2) * (2 * q.1 * y ^ 2 / (y ^ 2 + q.1 ^ 2) ^ 2)) S :=
      (ContinuousOn.div (continuous_const.sub (hcont.comp continuous_snd)).continuousOn
        (((continuous_const.sub continuous_snd).abs.pow 2).continuousOn) fun q hq ↦
          pow_ne_zero 2 (hq.1.trans hq.2).ne').mul
        (Continuous.div₀ (by fun_prop) (by fun_prop) fun _ ↦ by positivity).continuousOn
    have hmeas_vol : AEStronglyMeasurable (Function.uncurry Ψ) (volume.prod volume) :=
      (aestronglyMeasurable_indicator_iff (μ := volume.prod volume) hS_open.measurableSet).mpr
        (hbase.aestronglyMeasurable (μ := volume.prod volume) hS_open.measurableSet)
    exact hmeas_vol.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hslice_z : ∀ z : ℝ, (fun s ↦ Ψ s z) =
      (Ioo 0 |x - z|).indicator (fun s ↦
        ((f x - f z) / |x - z| ^ 2) * (2 * s * y ^ 2 / (y ^ 2 + s ^ 2) ^ 2)) := by
    intro z; ext s; by_cases hs : s ∈ Ioo 0 |x - z|
    · have hmem : (s, z) ∈ S := hs; simp [Ψ, indicator_of_mem hmem, indicator_of_mem hs]
    · have hnot : (s, z) ∉ S := hs; simp [Ψ, indicator_of_notMem hnot, indicator_of_notMem hs]
  have hslice_s : ∀ s ∈ Ioi (0 : ℝ), (fun z ↦ Ψ s z) =
      (pvExterior1D x s).indicator (fun z ↦
        ((f x - f z) / |x - z| ^ 2) * (2 * s * y ^ 2 / (y ^ 2 + s ^ 2) ^ 2)) := by
    intro s hs; ext z; by_cases hz : z ∈ pvExterior1D x s
    · have hmem : (s, z) ∈ S := ⟨hs, mem_pvExterior1D.mp hz⟩
      simp [Ψ, indicator_of_mem hmem, indicator_of_mem hz]
    · have hnot : (s, z) ∉ S := fun h ↦ hz (mem_pvExterior1D.mpr h.2)
      simp [Ψ, indicator_of_notMem hnot, indicator_of_notMem hz]
  have hint_diff : Integrable (fun z : ℝ ↦ (f x - f z) / (y ^ 2 + (x - z) ^ 2)) volume := by
    have h1 := (integrable_cauchyHeatKernel1D_sub hy x).mul_const (f x)
    have h2 := integrable_cauchyHeatKernel1D_mul_of_memCauchyTail1D hcont htail hy x
    refine ((h1.sub h2).const_mul (Real.pi * y⁻¹)).congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.sub_apply]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hy_ne : y ≠ 0 := hy.ne'
    have hden : y ^ 2 + (x - z) ^ 2 ≠ 0 := by positivity
    rw [cauchyHeatKernel1D_eq_div hy_ne]; field_simp [hpi, hy_ne, hden]
  have hw_int := (integrableOn_and_integral_Ioi_abelWeight hy).1
  have hΨ_int : Integrable (Function.uncurry Ψ) (μ.prod volume) := by
    rw [integrable_prod_iff' hΨ_meas]
    have hnorm_meas : AEStronglyMeasurable (fun z ↦ ∫ s, ‖Ψ s z‖ ∂μ) volume := by
      have hΨ_swap : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ ‖Function.uncurry Ψ q‖)
          ((volume.prod μ).map Prod.swap) := by
        rw [Measure.prod_swap]
        exact hΨ_meas.norm
      exact (hΨ_swap.comp_measurable measurable_swap).integral_prod_right'
    refine ⟨Eventually.of_forall fun z ↦ ?_, ?_⟩
    · dsimp only [Function.uncurry]; rw [hslice_z z]
      rcases eq_or_ne z x with rfl | _
      · have hempty : Ioo (0 : ℝ) |z - z| = ∅ := by
          rw [sub_self, abs_zero]; exact Ioo_self (a := (0 : ℝ))
        rw [hempty, indicator_empty]; exact integrable_zero _ _ _
      · rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
          Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self]
        exact (hw_int.mono_set Ioo_subset_Ioi_self).const_mul ((f x - f z) / |x - z| ^ 2)
    · refine hint_diff.norm.mono' hnorm_meas (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      dsimp only [Function.uncurry]; simp_rw [congrFun (hslice_z z)]
      rcases eq_or_ne z x with rfl | hzx
      · have hempty : Ioo (0 : ℝ) |z - z| = ∅ := by
          rw [sub_self, abs_zero]; exact Ioo_self (a := (0 : ℝ))
        rw [hempty, indicator_empty]
        simp only [norm_zero, integral_zero, norm_nonneg]
      · have ha : 0 < |x - z| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hzx))
        have hnorm_eq : (fun s ↦ ‖(Ioo 0 |x - z|).indicator (fun s ↦
            ((f x - f z) / |x - z| ^ 2) * (2 * s * y ^ 2 / (y ^ 2 + s ^ 2) ^ 2)) s‖) =
            fun s ↦ (|f x - f z| / |x - z| ^ 2) *
              (Ioo 0 |x - z|).indicator (fun s ↦ 2 * s * y ^ 2 / (y ^ 2 + s ^ 2) ^ 2) s := by
          ext s; by_cases hs : s ∈ Ioo 0 |x - z|
          · rw [indicator_of_mem hs, indicator_of_mem hs, Real.norm_eq_abs, abs_mul, abs_div,
              abs_sq, abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg two_pos.le hs.1.le)
                (sq_nonneg y)) (sq_nonneg _))]
          · simp [indicator_of_notMem hs]
        change ∫ s in Ioi 0, _ ≤ _
        rw [hnorm_eq, integral_const_mul, setIntegral_Ioi_abelKernel_indicator hy ha,
          Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < y ^ 2 + (x - z) ^ 2),
          div_mul_div_comm, sq_abs]
        have ha_ne : (x - z) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hzx))
        field_simp [ha_ne]; rfl
  have hlhs : (∫ z : ℝ, ∫ s : ℝ, Ψ s z ∂μ) =
      ∫ z : ℝ, (f x - f z) / (y ^ 2 + (x - z) ^ 2) := by
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    change ∫ s in Ioi 0, Ψ s z = _; simp_rw [hslice_z z]
    rcases eq_or_ne z x with rfl | hzx
    · have hempty : Ioo (0 : ℝ) |z - z| = ∅ := by
        rw [sub_self, abs_zero]; exact Ioo_self (a := (0 : ℝ))
      rw [hempty, indicator_empty]; simp only [integral_zero, sub_self, zero_div]
    · have ha : 0 < |x - z| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hzx))
      rw [integral_indicator measurableSet_Ioo, MeasureTheory.integral_const_mul,
        ← integral_indicator measurableSet_Ioo, setIntegral_Ioi_abelKernel_indicator hy ha,
        div_mul_div_comm, sq_abs]
      have ha_ne : (x - z) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hzx))
      field_simp [ha_ne]
  have hrhs : (∫ s : ℝ, ∫ z : ℝ, Ψ s z ∂volume ∂μ) =
      Real.pi * ∫ s in Ioi 0,
        truncHalfLaplacian1D s f x * (2 * s * y ^ 2 / (y ^ 2 + s ^ 2) ^ 2) := by
    change ∫ s in Ioi 0, (∫ z : ℝ, Ψ s z) = _
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    simp_rw [hslice_s s hs]
    rw [integral_indicator (measurableSet_pvExterior1D x s), integral_mul_const,
      truncHalfLaplacian1D_def]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  rw [abelPoissonDiffQuot_eq_integral_univ hcont htail hy x, ← hlhs,
    ← integral_integral_swap hΨ_int, hrhs]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring

private lemma continuousOn_truncHalfLaplacian1D_Ioi {f : ℝ → ℝ} (hcont : Continuous f)
    (htail : MemCauchyTail1D f) (x : ℝ) :
    ContinuousOn (fun s : ℝ ↦ truncHalfLaplacian1D s f x) (Ioi 0) := by
  intro s₀ hs₀; have hs₀_pos : 0 < s₀ := mem_Ioi.mp hs₀
  let ε₀ : ℝ := s₀ / 2; have hε₀ : 0 < ε₀ := half_pos hs₀_pos
  let F : ℝ → ℝ → ℝ := fun s z ↦ (pvExterior1D x s).indicator (fun z ↦ f z / |x - z| ^ 2) z
  have hF_cont : ContinuousAt (fun s : ℝ ↦ ∫ z, F s z) s₀ := by
    refine MeasureTheory.continuousAt_of_dominated ?_ ?_
      ((htail.abs.integrableOn_div_sq_pvExterior1D x hε₀).integrable_indicator
        (measurableSet_pvExterior1D x ε₀)) ?_
    · refine Eventually.of_forall fun s ↦ ?_
      have hmeas_inv : Measurable (fun z : ℝ ↦ (|x - z| ^ 2)⁻¹) :=
        (((continuous_const.sub continuous_id).abs.pow 2).measurable).inv
      exact ((hcont.aestronglyMeasurable.mul hmeas_inv.aestronglyMeasurable).congr
        (Eventually.of_forall fun z ↦ (div_eq_mul_inv (f z) (|x - z| ^ 2)).symm)).indicator
        (measurableSet_pvExterior1D x s)
    · filter_upwards [Ioi_mem_nhds (half_lt_self hs₀_pos)] with s hs
      refine Eventually.of_forall fun z ↦ ?_
      by_cases hz : z ∈ pvExterior1D x s
      · dsimp only [F]
        rw [indicator_of_mem hz, indicator_of_mem (mem_pvExterior1D.mpr (hs.trans
          (mem_pvExterior1D.mp hz))), Real.norm_eq_abs, abs_div, abs_sq]
      · dsimp only [F]; rw [indicator_of_notMem hz, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ div_nonneg (abs_nonneg _) (sq_nonneg _)) z
    · have hnull : volume ({x - s₀, x + s₀} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
      filter_upwards [compl_mem_ae_iff.mpr hnull] with z hy
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hy
      have hne : |x - z| ≠ s₀ := fun heq ↦ by
        rcases eq_or_eq_neg_of_abs_eq heq with h1 | h2
        · exact hy.1 (by linarith)
        · exact hy.2 (by linarith)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hlt] with s hs
        exact indicator_of_notMem (by rw [mem_pvExterior1D, not_lt]; exact hs.out.le) _
      · refine (continuousAt_const (y := f z / |x - z| ^ 2)).congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds hgt] with s hs
        exact indicator_of_mem (mem_pvExterior1D.mpr hs.out) _
  have hc_rhs : ContinuousAt (fun s : ℝ ↦ Real.pi⁻¹ * (f x * (2 / s) - ∫ z, F s z)) s₀ :=
    continuousAt_const.mul ((continuousAt_const.mul (continuousAt_const.div continuousAt_id
      hs₀_pos.ne')).sub hF_cont)
  refine (hc_rhs.congr_of_eventuallyEq ?_).continuousWithinAt
  filter_upwards [Ioi_mem_nhds hs₀_pos] with s hs
  rw [truncHalfLaplacian1D_def,
    show (fun z ↦ (f x - f z) / |x - z| ^ 2) =
      fun z ↦ f x * (|x - z| ^ 2)⁻¹ - f z / |x - z| ^ 2 by ext z; ring,
    integral_sub ((integrableOn_inv_sq_pvExterior1D hs x).const_mul (f x))
      (htail.integrableOn_div_sq_pvExterior1D x hs),
    integral_const_mul, setIntegral_inv_sq_pvExterior1D hs x,
    ← integral_indicator (measurableSet_pvExterior1D x s)]

private lemma setIntegral_Ioi_comp_mul_left {y : ℝ} (hy : 0 < y) (g : ℝ → ℝ) :
    ∫ s in Ioi (0 : ℝ), g s = y * ∫ u in Ioi (0 : ℝ), g (y * u) := by
  have hind : (fun u : ℝ ↦ (Ioi (0 : ℝ)).indicator g (y * u)) =
      (Ioi (0 : ℝ)).indicator (fun u ↦ g (y * u)) := by
    ext u; by_cases hu : 0 < u
    · rw [indicator_of_mem (mem_Ioi.mpr hu), indicator_of_mem (mem_Ioi.mpr (mul_pos hy hu))]
    · have hyu : ¬ 0 < y * u := fun h ↦ hu (pos_of_mul_pos_right h hy.le)
      rw [indicator_of_notMem (by rwa [mem_Ioi]), indicator_of_notMem (by rwa [mem_Ioi])]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi, ← hind,
    Measure.integral_comp_mul_left (fun s ↦ (Ioi (0 : ℝ)).indicator g s) y,
    abs_inv, abs_of_pos hy, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hy.ne', one_mul]

private lemma exists_bound_truncHalfLaplacian1D_Ioi {f : ℝ → ℝ} {x L : ℝ}
    (hf : HasPVHalfLaplacian1DAt f x L) :
    ∃ B ≥ 0, ∀ s > 0, |truncHalfLaplacian1D s f x| ≤ B := by
  obtain ⟨δ₀, hδ₀, hnear⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf.tendsto 1 zero_lt_one
  let C_far : ℝ := Real.pi⁻¹ * ∫ z in pvExterior1D x δ₀, |(f x - f z) / |x - z| ^ 2|
  refine ⟨max (|L| + 1) C_far, le_trans (by positivity) (le_max_left _ _), fun s hs ↦ ?_⟩
  rcases lt_or_ge s δ₀ with hlt | hge
  · have hdist : dist (truncHalfLaplacian1D s f x) L < 1 :=
      hnear (mem_Ioi.mpr hs) (by rwa [Real.dist_eq, sub_zero, abs_of_pos hs])
    rw [Real.dist_eq] at hdist
    linarith [abs_sub_abs_le_abs_sub (truncHalfLaplacian1D s f x) L, le_max_left (|L| + 1) C_far]
  · have hnorm_le : ‖∫ z in pvExterior1D x s, (f x - f z) / |x - z| ^ 2‖ ≤
        ∫ z in pvExterior1D x δ₀, |(f x - f z) / |x - z| ^ 2| := by
      calc ‖∫ z in pvExterior1D x s, (f x - f z) / |x - z| ^ 2‖
          ≤ ∫ z in pvExterior1D x s, ‖(f x - f z) / |x - z| ^ 2‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ z in pvExterior1D x δ₀, ‖(f x - f z) / |x - z| ^ 2‖ :=
            setIntegral_mono_set (hf.integrableOn hδ₀).norm
              (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (Eventually.of_forall fun _ hz ↦
                mem_pvExterior1D.mpr (hge.trans_lt (mem_pvExterior1D.mp hz)))
        _ = ∫ z in pvExterior1D x δ₀, |(f x - f z) / |x - z| ^ 2| := by
            simp only [Real.norm_eq_abs]
    rw [truncHalfLaplacian1D_def, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos), ← Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr Real.pi_pos.le)).trans
      (le_max_right _ _)

/-- Pointwise Abel–Poisson boundary convergence: if `f` is continuous with `MemCauchyTail1D f`
and `HasPVHalfLaplacian1DAt f x (h x)`, then `(f x - P_0[f](x, y)) / y → h x` as `y → 0⁺`. -/
public theorem tendsto_abelPoissonDiffQuot {f h : ℝ → ℝ} (hcont : Continuous f)
    (htail : MemCauchyTail1D f) {x : ℝ} (hf : HasPVHalfLaplacian1DAt f x (h x)) :
    Filter.Tendsto (fun y ↦ (f x - cauchyPoissonSemigroup1D 0 f x y) / y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (h x)) := by
  obtain ⟨B, _, hB⟩ := exists_bound_truncHalfLaplacian1D_Ioi hf
  let w : ℝ → ℝ := fun u ↦ 2 * u / (1 + u ^ 2) ^ 2
  have hw_eq : w = fun u ↦ 2 * u * (1 : ℝ) ^ 2 / ((1 : ℝ) ^ 2 + u ^ 2) ^ 2 := by
    ext u; dsimp only [w]; ring
  obtain ⟨hw_int0, hw_int_one⟩ := integrableOn_and_integral_Ioi_abelWeight zero_lt_one
  rw [← hw_eq] at hw_int0 hw_int_one
  have hw_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ w u := fun u hu ↦
    div_nonneg (mul_nonneg two_pos.le hu.le) (sq_nonneg _)
  have hlim_int : Tendsto (fun y : ℝ ↦ ∫ u in Ioi (0 : ℝ), truncHalfLaplacian1D (y * u) f x * w u)
      (𝓝[>] 0) (𝓝 (∫ u in Ioi (0 : ℝ), h x * w u)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun u ↦ B * w u)
      ?_ ?_ (hw_int0.const_mul B) ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact (((continuousOn_truncHalfLaplacian1D_Ioi hcont htail x).comp
        (continuous_const.mul continuous_id).continuousOn fun u hu ↦
          mul_pos (mem_Ioi.mp hy) (mem_Ioi.mp hu)).mul
        (Continuous.div₀ (by fun_prop) (by fun_prop) fun _ ↦ by positivity).continuousOn
        ).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [self_mem_nhdsWithin] with y hy
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn u hu)]
      exact mul_le_mul_of_nonneg_right (hB (y * u) (mul_pos (mem_Ioi.mp hy) (mem_Ioi.mp hu)))
        (hw_nn u hu)
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_
      have hu_pos : 0 < u := mem_Ioi.mp hu
      have hscale : Tendsto (fun y : ℝ ↦ y * u) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_nhdsWithin_of_tendsto_nhds (by
            have hc : Continuous (fun y : ℝ ↦ y * u) := by fun_prop
            simpa using hc.tendsto 0))
          (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hy ↦ mul_pos (mem_Ioi.mp hy) hu_pos)
      exact (hf.tendsto.comp hscale).mul_const (w u)
  rw [integral_const_mul, hw_int_one, mul_one] at hlim_int
  refine hlim_int.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy_pos : 0 < y := mem_Ioi.mp hy
  rw [abelPoissonDiffQuot_eq_integral_Ioi hcont htail hy_pos x,
    setIntegral_Ioi_comp_mul_left hy_pos
      (fun s ↦ truncHalfLaplacian1D s f x * (2 * s * y ^ 2 / (y ^ 2 + s ^ 2) ^ 2)),
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  dsimp only [w]
  have hy_ne : y ≠ 0 := hy_pos.ne'
  have hden : y ^ 2 + (y * u) ^ 2 ≠ 0 := by positivity
  have hden1 : 1 + u ^ 2 ≠ 0 := by positivity
  field_simp [hy_ne, hden, hden1]

end AbelPoissonAndReflection

end PaperLib.PDE

end
