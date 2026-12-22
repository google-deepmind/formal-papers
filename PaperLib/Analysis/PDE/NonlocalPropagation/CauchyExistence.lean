module

public import PaperLib.Analysis.PDE.NonlocalPropagation.CauchyBarriers

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Cauchy Problem Existence, Uniqueness, and Perturbation Bounds

Finite-horizon Perron existence via the local bump lemma, global Cauchy existence and uniqueness
on $[0, \infty) \times \mathbb{R}$, exponential-Lipschitz comparison, spatial uniform continuity
propagation, and monostable constant-datum growth for one-dimensional nonlocal reaction-dispersal
equations $\partial_t u - \mathcal{D}_J[u] - \tilde{f}(u) = 0$ with symmetric nonnegative Lévy
kernel $J$ and reaction $f$ that is Lipschitz on $[0, 1]$ with $f(0) = f(1) = 0$.

## Main declarations

* `NonlocalPropagation.exists_nonlocalViscositySol_Icc`: finite-horizon existence of a continuous
  $[0, 1]$-valued viscosity solution on $[0, T] \times \mathbb{R}$ via Perron's method.
* `NonlocalPropagation.exists_isGlobalNonlocalViscositySol`,
  `NonlocalPropagation.existsUnique_isGlobalNonlocalViscositySol`: global Cauchy existence and
  uniqueness on $[0, \infty) \times \mathbb{R}$ for arbitrary continuous $u_0 \colon \mathbb{R}
  \to [0, 1]$.
* `NonlocalPropagation.IsGlobalNonlocalViscositySol.le_add_exp_mul`: additive exponential-Lipschitz
  comparison between global viscosity solutions.
* `NonlocalPropagation.IsGlobalNonlocalViscositySol.uniformContinuous_x`: propagation of spatial
  uniform continuity for global viscosity solutions.
* `NonlocalPropagation.IsGlobalNonlocalViscositySol.exists_const_growth_of_monostable`: uniform
  finite-time upward growth from constant lower bounds under monostable reactions.

## References

* Emeric Bouin, Jérôme Coville, Xi Zhang, *Acceleration or finite speed propagation in
  integro-differential equations with logarithmic Allee effect*, arXiv:2412.06505 (2024) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace NonlocalPropagation

open Filter _root_.MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### Private calculus, measurability, and congruence helpers -/

private lemma measurableSet_le_abs (r : ℝ) : MeasurableSet {y : ℝ | r ≤ |y|} :=
  measurableSet_le measurable_const continuous_abs.measurable

private lemma abs_lt_of_sq_lt {a ρ : ℝ} (hρ : 0 < ρ) (h : a ^ 2 < ρ ^ 2) : |a| < ρ := by
  rwa [← abs_of_pos hρ, ← sq_lt_sq]

private lemma abs_lt_of_sq_add_sq_lt {a b ρ : ℝ} (hρ : 0 < ρ) (h : a ^ 2 + b ^ 2 < ρ ^ 2) :
    |a| < ρ ∧ |b| < ρ :=
  ⟨abs_lt_of_sq_lt hρ (by linarith [sq_nonneg b]), abs_lt_of_sq_lt hρ (by linarith [sq_nonneg a])⟩

private lemma mul_div_eight_le {η a : ℝ} (hη : 0 < η) (ha : 0 ≤ a) :
    a * (η / (8 * (a + 1))) ≤ η / 8 := by
  rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith

private lemma tendsto_prod_Icc {T t₀ x₀ : ℝ} {tSeq xSeq : ℕ → ℝ}
    (ht_mem : ∀ k, tSeq k ∈ Set.Icc 0 T)
    (ht_tend : Tendsto tSeq atTop (𝓝 t₀)) (hx_tend : Tendsto xSeq atTop (𝓝 x₀)) (c : ℝ) :
    Tendsto (fun k ↦ (tSeq k, xSeq k + c)) atTop (𝓝[Set.Icc 0 T ×ˢ Set.univ] (t₀, x₀ + c)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (ht_tend.prodMk_nhds (hx_tend.add tendsto_const_nhds))
    (Eventually.of_forall fun k ↦ ⟨ht_mem k, trivial⟩)

private lemma isViscosityTestFn_add_quad {T t₀ x₀ c : ℝ} {φ : ℝ → ℝ → ℝ}
    (hφ : IsViscosityTestFn T φ) :
    IsViscosityTestFn T (fun t x ↦ φ t x + c * ((t - t₀) ^ 2 + (x - x₀) ^ 2)) :=
  hφ.add (((isViscosityTestFn_of_time T ((contDiff_id.sub contDiff_const).pow 2)).add
    (isViscosityTestFn_of_space T ((contDiff_id.sub contDiff_const).pow 2))).const_mul c)

private lemma hasDerivAt_quad_time (c t₀ x₀ t₁ x₁ : ℝ) :
    HasDerivAt (fun s ↦ c * ((s - t₀) ^ 2 + (x₁ - x₀) ^ 2)) (2 * c * (t₁ - t₀)) t₁ := by
  have hsq : HasDerivAt (fun s : ℝ ↦ (s - t₀) ^ 2) (2 * (t₁ - t₀)) t₁ := by
    simpa using ((hasDerivAt_id t₁).sub_const t₀).fun_pow 2
  simpa only [mul_left_comm, mul_comm, mul_assoc] using (hsq.add_const ((x₁ - x₀) ^ 2)).const_mul c

private lemma nonlocalInnerOp_add_quad {J : ℝ → ℝ} {r c d t₀ x₀ t₁ x₁ : ℝ} {φ : ℝ → ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) (hr : 0 < r) (hφ : ContDiff ℝ 2 (φ t₁)) :
    nonlocalInnerOp J r (fun x ↦ φ t₁ x + d + c * ((t₁ - t₀) ^ 2 + (x - x₀) ^ 2)) x₁ =
      nonlocalInnerOp J r (φ t₁) x₁ + c * ∫ y in Set.Ioo (-r) r, y ^ 2 * J y := by
  rw [nonlocalInnerOp_def, nonlocalInnerOp_def]
  have hcongr : (∫ y in Set.Ioo (-r) r,
      ((φ t₁ (x₁ + y) + d + c * ((t₁ - t₀) ^ 2 + (x₁ + y - x₀) ^ 2)) +
        (φ t₁ (x₁ - y) + d + c * ((t₁ - t₀) ^ 2 + (x₁ - y - x₀) ^ 2)) -
        2 * (φ t₁ x₁ + d + c * ((t₁ - t₀) ^ 2 + (x₁ - x₀) ^ 2))) * J y) =
    ∫ y in Set.Ioo (-r) r,
      ((φ t₁ (x₁ + y) + φ t₁ (x₁ - y) - 2 * φ t₁ x₁) * J y + (2 * c) * (y ^ 2 * J y)) :=
    setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ by ring
  rw [hcongr, integral_add (hJ.integrableOn_inner_of_contDiffOn_Icc (x := x₁) hr hφ.contDiffOn)
    ((hJ.integrableOn_sq_Ioo hr).const_mul (2 * c)), integral_const_mul]; ring

private lemma exists_seq_of_not_ball_ge {S : Set ℝ} {t₀ x₀ c : ℝ} {F : ℝ → ℝ → ℝ}
    (hnot : ∀ ρ > 0, ∃ t ∈ S, ∃ x, |t - t₀| < ρ ∧ |x - x₀| < ρ ∧ F t x < c) :
    ∃ p : ℕ → ℝ × ℝ, (∀ k, (p k).1 ∈ S) ∧ Tendsto (fun k ↦ (p k).1) atTop (𝓝 t₀) ∧
      Tendsto (fun k ↦ (p k).2) atTop (𝓝 x₀) ∧ ∀ k, F (p k).1 (p k).2 < c := by
  have hstep : ∀ k : ℕ, ∃ p : ℝ × ℝ, p.1 ∈ S ∧ |p.1 - t₀| < 1 / ((k : ℝ) + 1) ∧
      |p.2 - x₀| < 1 / ((k : ℝ) + 1) ∧ F p.1 p.2 < c := fun k ↦ by
    obtain ⟨t, ht, x, h1, h2, hlt⟩ := hnot (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨(t, x), ht, h1, h2, hlt⟩
  choose p hp_S hp_t hp_x hp_lt using hstep
  have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend : ∀ {z : ℕ → ℝ} {z₀ : ℝ},
      (∀ k, |z k - z₀| < 1 / ((k : ℝ) + 1)) → Tendsto z atTop (𝓝 z₀) := fun hz ↦
    Metric.tendsto_nhds.mpr fun ε hε ↦ by
      filter_upwards [Metric.tendsto_nhds.mp hinv ε hε] with k hk
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hk
      exact (Real.dist_eq _ _).trans_lt ((hz k).trans hk)
  exact ⟨p, hp_S, htend hp_t, htend hp_x, hp_lt⟩

private lemma deriv_nonneg_of_isMaxOn_Icc {g : ℝ → ℝ} {T t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ioc 0 T) (hd : DifferentiableAt ℝ g t₀)
    (hmax : ∀ s ∈ Set.Icc 0 T, g s ≤ g t₀) : 0 ≤ deriv g t₀ := by
  refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt).1 ?_
  filter_upwards [Ioo_mem_nhdsLT ht₀.1] with s hs
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax s ⟨hs.1.le, hs.2.le.trans ht₀.2⟩))
    (sub_neg.mpr hs.2).le

private lemma aestronglyMeasurable_of_upperSemicontinuousOn {T : ℝ} {u : ℝ → ℝ → ℝ}
    (husc : UpperSemicontinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : AEStronglyMeasurable (u t) volume := by
  have husc_x : UpperSemicontinuous (u t) := fun x y hy ↦ by
    simpa [upperSemicontinuousOn_univ_iff] using
      (husc.comp (continuous_const.prodMk continuous_id).continuousOn (t := Set.univ)
        fun z _ ↦ ⟨ht, trivial⟩) x trivial y hy
  exact (measurable_of_Iio fun a ↦ (husc_x.isOpen_preimage a).measurableSet).aestronglyMeasurable

private lemma aestronglyMeasurable_of_lowerSemicontinuousOn {T : ℝ} {v : ℝ → ℝ → ℝ}
    (hlsc : LowerSemicontinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : AEStronglyMeasurable (v t) volume := by
  rw [show v t = fun x ↦ -(-v t x) from funext fun x ↦ by ring]
  exact (aestronglyMeasurable_of_upperSemicontinuousOn (u := fun s x ↦ -v s x) hlsc.neg ht).neg

private lemma isNonlocalViscositySubsolOn_congr {J f : ℝ → ℝ} {T : ℝ} {Ω : Set (ℝ × ℝ)}
    {u v : ℝ → ℝ → ℝ} (hΩ : Ω ⊆ Set.Ioc 0 T ×ˢ Set.univ)
    (heq : ∀ t ∈ Set.Icc 0 T, ∀ x, u t x = v t x) (hu : IsNonlocalViscositySubsolOn J f T Ω u) :
    IsNonlocalViscositySubsolOn J f T Ω v := by
  obtain ⟨husc, ⟨M, hM⟩, hmeas, hvisc⟩ := isNonlocalViscositySubsolOn_iff.mp hu
  rw [isNonlocalViscositySubsolOn_iff]
  refine ⟨fun p hp y hy ↦ ?_, ⟨M, fun t ht x ↦ heq t ht x ▸ hM t ht x⟩,
    fun t ht ↦ (show u t = v t from funext fun x ↦ heq t (Set.Ioc_subset_Icc_self ht) x) ▸
      hmeas t ht, fun φ hφ t₀ x₀ hmem hmax r hr ↦ ?_⟩
  · filter_upwards [husc p hp y (by simpa [Function.uncurry, heq p.1 hp.1 p.2] using hy),
      self_mem_nhdsWithin] with q hq hqS
    simpa [Function.uncurry, heq q.1 hqS.1 q.2] using hq
  · have ht₀ : t₀ ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self (hΩ hmem).1
    have hineq := hvisc φ hφ t₀ x₀ hmem (fun t ht x ↦ by
      rw [heq t ht x, heq t₀ ht₀ x₀]; exact hmax t ht x) r hr
    rwa [show v t₀ = u t₀ from funext fun x ↦ (heq t₀ ht₀ x).symm]

private lemma isNonlocalViscositySupersolOn_congr {J f : ℝ → ℝ} {T : ℝ} {Ω : Set (ℝ × ℝ)}
    {u v : ℝ → ℝ → ℝ} (hΩ : Ω ⊆ Set.Ioc 0 T ×ˢ Set.univ)
    (heq : ∀ t ∈ Set.Icc 0 T, ∀ x, u t x = v t x) (hu : IsNonlocalViscositySupersolOn J f T Ω u) :
    IsNonlocalViscositySupersolOn J f T Ω v := by
  rw [isNonlocalViscositySupersolOn_iff_subsol_one_sub] at hu ⊢
  exact isNonlocalViscositySubsolOn_congr hΩ (fun t ht x ↦ by rw [heq t ht x]) hu

/-! ### Private analytic lemmas for Perron's method and horizon restriction -/

private lemma abs_secondDiff_le_on_Icc {g : ℝ → ℝ} {x r M₂ : ℝ}
    (hg : ContDiff ℝ 2 g) (hM₂ : ∀ z ∈ Set.Icc (x - r) (x + r), |deriv (deriv g) z| ≤ M₂)
    {y : ℝ} (hy : |y| ≤ r) :
    |g (x + y) + g (x - y) - 2 * g x| ≤ 2 * M₂ * y ^ 2 := by
  have hd1 : ∀ z, DifferentiableAt ℝ g z := fun z ↦ hg.differentiable (by norm_num) z
  have hd2 : ∀ z, DifferentiableAt ℝ (deriv g) z := fun z ↦
    ((hg.contDiffAt (x := z)).derivWithin
      (show (1 + 1 : WithTop ℕ∞) ≤ 2 by norm_num)).differentiableAt (by norm_num)
  by_cases hy0 : y = 0
  · subst hy0; simp [show g x + g x - 2 * g x = 0 by ring]
  · have hpos : 0 < |y| := abs_pos.mpr hy0
    have hev : g (x + y) + g (x - y) - 2 * g x = (g (x + |y|) - g x) - (g x - g (x - |y|)) := by
      rcases le_or_gt 0 y with hnn | hneg
      · rw [abs_of_nonneg hnn]; ring
      · rw [abs_of_neg hneg, sub_neg_eq_add, ← sub_eq_add_neg]; ring
    obtain ⟨ξ₁, hξ₁, hs₁⟩ := exists_hasDerivAt_eq_slope g (deriv g) (by linarith : x < x + |y|)
      hg.continuous.continuousOn fun z _ ↦ (hd1 z).hasDerivAt
    obtain ⟨ξ₂, hξ₂, hs₂⟩ := exists_hasDerivAt_eq_slope g (deriv g) (by linarith : x - |y| < x)
      hg.continuous.continuousOn fun z _ ↦ (hd1 z).hasDerivAt
    rw [eq_div_iff (by linarith : x + |y| - x ≠ 0)] at hs₁
    rw [eq_div_iff (by linarith : x - (x - |y|) ≠ 0)] at hs₂
    have hdiff_eq : g (x + y) + g (x - y) - 2 * g x = (deriv g ξ₁ - deriv g ξ₂) * |y| := by
      rw [hev]; linarith
    have hmv : |deriv g ξ₁ - deriv g ξ₂| ≤ M₂ * |ξ₁ - ξ₂| := by
      simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
        (s := Set.Icc (x - r) (x + r)) (fun z _ ↦ hd2 z)
        (fun z hz ↦ by simpa [Real.norm_eq_abs] using hM₂ z hz) (convex_Icc _ _)
        ⟨by linarith [hξ₂.1, hy, hpos], by linarith [hξ₂.2, hy, hpos]⟩
        ⟨by linarith [hξ₁.1, hy, hpos], by linarith [hξ₁.2, hy, hpos]⟩
    have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ x ⟨by linarith [hpos], by linarith [hpos]⟩)
    have hξ_dist : |ξ₁ - ξ₂| ≤ 2 * |y| :=
      abs_le.mpr ⟨by linarith [hξ₁.1, hξ₂.2], by linarith [hξ₁.2, hξ₂.1]⟩
    rw [hdiff_eq, abs_mul, abs_abs]
    exact (mul_le_mul_of_nonneg_right
      (hmv.trans (mul_le_mul_of_nonneg_left hξ_dist hM₂_nn)) (abs_nonneg y)).trans_eq
      (by rw [mul_assoc, mul_assoc, ← sq, sq_abs]; ring)

private lemma tendsto_nonlocalInnerOp_of_isViscosityTestFn {J : ℝ → ℝ} {T r t₀ x₀ : ℝ}
    {φ : ℝ → ℝ → ℝ} {tSeq xSeq : ℕ → ℝ}
    (hJ : IsSymmetricLevyKernel J) (hφ : IsViscosityTestFn T φ) (hr : 0 < r)
    (ht₀ : t₀ ∈ Set.Ioc 0 T) (htSeq : ∀ k, tSeq k ∈ Set.Ioc 0 T)
    (ht_tend : Tendsto tSeq atTop (𝓝 t₀)) (hx_tend : Tendsto xSeq atTop (𝓝 x₀)) :
    Tendsto (fun k ↦ nonlocalInnerOp J r (φ (tSeq k)) (xSeq k)) atTop
      (𝓝 (nonlocalInnerOp J r (φ t₀) x₀)) := by
  obtain ⟨hφ_cont, _, hφ_c2, _, hφ_d2⟩ := isViscosityTestFn_iff.mp hφ
  let K : Set (ℝ × ℝ) := Set.Icc (t₀ / 2) T ×ˢ Set.Icc (x₀ - r - 1) (x₀ + r + 1)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₂_raw, hM₂_raw⟩ := hK.exists_bound_of_continuousOn
    (hφ_d2.mono fun p hp ↦ ⟨⟨by linarith [hp.1.1, ht₀.1], hp.1.2⟩, trivial⟩)
  let M₂ : ℝ := max M₂_raw 0
  have hM₂ : ∀ p ∈ K, |deriv (deriv (φ p.1)) p.2| ≤ M₂ := fun p hp ↦
    (Real.norm_eq_abs _ ▸ hM₂_raw p hp).trans (le_max_left _ _)
  have hev_t : ∀ᶠ k in atTop, t₀ / 2 ≤ tSeq k := ht_tend (Ici_mem_nhds (by linarith [ht₀.1]))
  have hev_x : ∀ᶠ k in atTop, |xSeq k - x₀| ≤ 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hx_tend 1 zero_lt_one] with k hk
    simpa [Real.dist_eq] using hk.le
  simp only [nonlocalInnerOp_def]
  refine tendsto_const_nhds.mul <|
    tendsto_integral_filter_of_dominated_convergence (fun y ↦ (2 * M₂) * (y ^ 2 * J y)) ?_ ?_
      ((hJ.integrableOn_sq_Ioo hr).const_mul (2 * M₂)) ?_
  · refine Eventually.of_forall fun k ↦ ?_
    have hc := (hφ_c2 (tSeq k) (htSeq k)).continuous
    exact ((((hc.comp (continuous_const.add continuous_id)).add
      (hc.comp (continuous_const.sub continuous_id))).sub
        continuous_const).measurable.mul hJ.measurable).aestronglyMeasurable.restrict
  · filter_upwards [hev_t, hev_x] with k htk hxk
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun y hy ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg y), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hJ.nonneg y)
    refine abs_secondDiff_le_on_Icc (hφ_c2 (tSeq k) (htSeq k)) (fun z hz ↦ ?_) (abs_lt.mpr hy).le
    have hx_le := abs_le.mp hxk
    exact hM₂ (tSeq k, z) ⟨⟨htk, (htSeq k).2⟩, ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩
  · rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun y _ ↦ ?_
    have hpt := tendsto_prod_Icc (fun k ↦ Set.Ioc_subset_Icc_self (htSeq k)) ht_tend hx_tend
    have h1 := (hφ_cont (t₀, x₀ + y) ⟨Set.Ioc_subset_Icc_self ht₀, trivial⟩).tendsto.comp (hpt y)
    have h2 := (hφ_cont (t₀, x₀ - y) ⟨Set.Ioc_subset_Icc_self ht₀, trivial⟩).tendsto.comp
      (by simpa [sub_eq_add_neg] using hpt (-y))
    have h3 := (hφ_cont (t₀, x₀) ⟨Set.Ioc_subset_Icc_self ht₀, trivial⟩).tendsto.comp
      (by simpa using hpt 0)
    exact ((h1.add h2).sub (tendsto_const_nhds.mul h3)).mul_const (J y)

private lemma exists_ball_nonlocalInnerOp_ge {J : ℝ → ℝ} {T r t₀ δ : ℝ} (x₀ : ℝ) {φ : ℝ → ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) (hφ : IsViscosityTestFn T φ) (hr : 0 < r)
    (ht₀ : t₀ ∈ Set.Ioc 0 T) (hδ : 0 < δ) :
    ∃ ρ > 0, ∀ t ∈ Set.Ioc 0 T, ∀ x, |t - t₀| < ρ → |x - x₀| < ρ →
      nonlocalInnerOp J r (φ t₀) x₀ - δ ≤ nonlocalInnerOp J r (φ t) x := by
  by_contra hnot; push Not at hnot
  obtain ⟨p, hp_ioc, ht_tend, hx_tend, hp_lt⟩ := exists_seq_of_not_ball_ge hnot
  have hev : ∀ᶠ k in atTop, nonlocalInnerOp J r (φ t₀) x₀ - δ <
      nonlocalInnerOp J r (φ (p k).1) (p k).2 :=
    (tendsto_nonlocalInnerOp_of_isViscosityTestFn hJ hφ hr ht₀ hp_ioc ht_tend hx_tend)
      (Ioi_mem_nhds (by linarith))
  obtain ⟨k, hk⟩ := hev.exists
  exact (hp_lt k).not_ge hk.le

private lemma exists_ball_outer_integral_ge_of_lsc {J : ℝ → ℝ} {T r t₀ δ : ℝ} (x₀ : ℝ)
    {v : ℝ → ℝ → ℝ} (hJ : IsSymmetricLevyKernel J)
    (hlsc : LowerSemicontinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ Set.univ))
    (hmem : ∀ t ∈ Set.Icc 0 T, ∀ x, v t x ∈ Set.Icc 0 1)
    (hr : 0 < r) (ht₀ : t₀ ∈ Set.Icc 0 T) (hδ : 0 < δ) :
    ∃ ρ > 0, ∀ t ∈ Set.Icc 0 T, ∀ x, |t - t₀| < ρ → |x - x₀| < ρ →
      (∫ y in {y : ℝ | r ≤ |y|}, v t₀ (x₀ - y) * J y) - δ ≤
        ∫ y in {y : ℝ | r ≤ |y|}, v t (x - y) * J y := by
  by_contra hnot; push Not at hnot
  obtain ⟨p, hp_icc, ht_tend, hx_tend, hp_lt⟩ := exists_seq_of_not_ball_ge hnot
  let μ : Measure ℝ := volume.restrict {y : ℝ | r ≤ |y|}
  have hJ_int : Integrable J μ := hJ.integrableOn_outer_of_pos hr
  let g : ℕ → ℝ → ℝ := fun k y ↦ v (p k).1 ((p k).2 - y) * J y
  let g₀ : ℝ → ℝ := fun y ↦ v t₀ (x₀ - y) * J y
  have hg_nn : ∀ k y, 0 ≤ g k y := fun k y ↦ mul_nonneg (hmem _ (hp_icc k) _).1 (hJ.nonneg y)
  have hg₀_nn : ∀ y, 0 ≤ g₀ y := fun y ↦ mul_nonneg (hmem _ ht₀ _).1 (hJ.nonneg y)
  have hint_v : ∀ {t x}, t ∈ Set.Icc 0 T → Integrable (fun y ↦ v t (x - y) * J y) μ := fun ht ↦
    hJ_int.mono'
      ((((aestronglyMeasurable_of_lowerSemicontinuousOn hlsc ht).comp_measurePreserving
        (volume.measurePreserving_sub_left _)).mul hJ.aestronglyMeasurable).restrict)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hmem _ ht _).1 (hJ.nonneg y))]
        exact mul_le_of_le_one_left (hJ.nonneg y) (hmem _ ht _).2)
  have hg_int : ∀ k, Integrable (g k) μ := fun k ↦ hint_v (hp_icc k)
  have hg₀_int : Integrable g₀ μ := hint_v ht₀
  have hpt_liminf : ∀ y,
      ENNReal.ofReal (g₀ y) ≤ liminf (fun k ↦ ENNReal.ofReal (g k y)) atTop := fun y ↦ by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let δ' : ℝ := (ε : ℝ) / (J y + 1)
    have hδ' : 0 < δ' := div_pos (NNReal.coe_pos.mpr hε) (by linarith [hJ.nonneg y])
    have hpt : Tendsto (fun k ↦ ((p k).1, (p k).2 - y)) atTop
        (𝓝[Set.Icc 0 T ×ˢ Set.univ] (t₀, x₀ - y)) := by
      simpa [sub_eq_add_neg] using tendsto_prod_Icc hp_icc ht_tend hx_tend (-y)
    have hev_v : ∀ᶠ k in atTop, v t₀ (x₀ - y) - δ' < v (p k).1 ((p k).2 - y) :=
      hpt (hlsc (t₀, x₀ - y) ⟨ht₀, trivial⟩ (v t₀ (x₀ - y) - δ')
        (by dsimp [Function.uncurry]; linarith))
    have hli : ENNReal.ofReal (g₀ y - (ε : ℝ)) ≤
        liminf (fun k ↦ ENNReal.ofReal (g k y)) atTop :=
      Filter.le_liminf_of_le (by isBoundedDefault) (by
        filter_upwards [hev_v] with k hk
        refine ENNReal.ofReal_le_ofReal ?_
        have hmul : δ' * J y ≤ (ε : ℝ) := by
          dsimp [δ']; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [hJ.nonneg y])]
          nlinarith [NNReal.coe_nonneg ε, hJ.nonneg y]
        dsimp [g, g₀]; nlinarith [mul_le_mul_of_nonneg_right hk.le (hJ.nonneg y)])
    have hsplit : ENNReal.ofReal (g₀ y) ≤ ENNReal.ofReal (g₀ y - (ε : ℝ)) + (ε : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
    exact hsplit.trans (add_le_add hli le_rfl)
  have hfatou : ENNReal.ofReal (∫ y, g₀ y ∂μ) ≤
      liminf (fun k ↦ ENNReal.ofReal (∫ y, g k y ∂μ)) atTop := by
    rw [ofReal_integral_eq_lintegral_ofReal hg₀_int (Eventually.of_forall hg₀_nn)]
    calc ∫⁻ y, ENNReal.ofReal (g₀ y) ∂μ
      _ ≤ ∫⁻ y, liminf (fun k ↦ ENNReal.ofReal (g k y)) atTop ∂μ := lintegral_mono hpt_liminf
      _ ≤ liminf (fun k ↦ ∫⁻ y, ENNReal.ofReal (g k y) ∂μ) atTop :=
          lintegral_liminf_le' fun k ↦ (hg_int k).aemeasurable.ennreal_ofReal
      _ = liminf (fun k ↦ ENNReal.ofReal (∫ y, g k y ∂μ)) atTop := by
          congr 1; ext k
          exact (ofReal_integral_eq_lintegral_ofReal (hg_int k)
            (Eventually.of_forall (hg_nn k))).symm
  have hI0_gt : δ < ∫ y, g₀ y ∂μ := by
    by_contra hle; push Not at hle
    have hlt := hp_lt 0; change (∫ y, g 0 y ∂μ) < (∫ y, g₀ y ∂μ) - δ at hlt
    have h0_nn : 0 ≤ ∫ y, g 0 y ∂μ := integral_nonneg (hg_nn 0); linarith
  have hlt_li : ENNReal.ofReal ((∫ y, g₀ y ∂μ) - δ) <
      liminf (fun k ↦ ENNReal.ofReal (∫ y, g k y ∂μ)) atTop :=
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)).trans_le hfatou
  obtain ⟨k, hk⟩ := (Filter.eventually_lt_of_lt_liminf hlt_li (by isBoundedDefault)).exists
  have hlt := hp_lt k; change (∫ y, g k y ∂μ) < (∫ y, g₀ y ∂μ) - δ at hlt
  exact hk.not_ge (ENNReal.ofReal_le_ofReal hlt.le)

private lemma integrableOn_diff_annulus {J g : ℝ → ℝ} {a b x : ℝ}
    (hJ : IsSymmetricLevyKernel J) (hg : Continuous g) (ha : 0 < a) :
    IntegrableOn (fun y ↦ (g (x - y) - g x) * J y)
      (Set.Ioo (-b) b ∩ {y : ℝ | a ≤ |y|}) volume := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn (s := Set.Icc (x - b) (x + b)))
  refine (((hJ.integrableOn_outer_of_pos ha).mono_set Set.inter_subset_right).const_mul
    (M + |g x|)).mono' ((((hg.comp (continuous_const.sub continuous_id)).sub
      continuous_const).measurable.mul hJ.measurable).aestronglyMeasurable.restrict) ?_
  rw [ae_restrict_iff' (measurableSet_Ioo.inter (measurableSet_le_abs a))]
  refine Eventually.of_forall fun y hy ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg y)]
  exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add
    (Real.norm_eq_abs _ ▸ hM (x - y) ⟨by linarith [hy.1.2], by linarith [hy.1.1]⟩) le_rfl))
    (hJ.nonneg y)

private lemma nonlocalInnerOp_sub_eq_annulus {J g : ℝ → ℝ} {a b x : ℝ}
    (hJ : IsSymmetricLevyKernel J) (hg : ContDiff ℝ 2 g) (ha : 0 < a) (hab : a ≤ b) :
    nonlocalInnerOp J b g x - nonlocalInnerOp J a g x =
      ∫ y in (Set.Ioo (-b) b ∩ {y : ℝ | a ≤ |y|}), (g (x - y) - g x) * J y := by
  let A : Set ℝ := Set.Ioo (-b) b ∩ {y : ℝ | a ≤ |y|}
  have hmeasA : MeasurableSet A := measurableSet_Ioo.inter (measurableSet_le_abs a)
  have hdisj : Disjoint (Set.Ioo (-a) a) A :=
    Set.disjoint_iff.mpr fun y ⟨hy1, _, hy2⟩ ↦ (abs_lt.mpr hy1).not_ge hy2
  have hunion : Set.Ioo (-b) b = Set.Ioo (-a) a ∪ A := by
    ext y; simp only [A, Set.mem_union, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_ofPred_eq]
    exact ⟨fun hy ↦ (lt_or_ge |y| a).imp abs_lt.mp fun hge ↦ ⟨hy, hge⟩,
      fun h ↦ h.elim (fun hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩) And.left⟩
  have hint_b := hJ.integrableOn_inner_of_contDiffOn_Icc (x := x) (ha.trans_le hab) hg.contDiffOn
  have hsplit : nonlocalInnerOp J b g x - nonlocalInnerOp J a g x =
      (1 / 2) * ∫ y in A, (g (x + y) + g (x - y) - 2 * g x) * J y := by
    rw [nonlocalInnerOp_def, nonlocalInnerOp_def, hunion,
      setIntegral_union hdisj hmeasA (hint_b.mono_set (hunion ▸ Set.subset_union_left))
        (hint_b.mono_set (hunion ▸ Set.subset_union_right))]; ring
  have hint_m := integrableOn_diff_annulus (b := b) (x := x) hJ hg.continuous ha
  have hpreA : Neg.neg ⁻¹' A = A := by
    ext y; simp only [A, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_ofPred_eq,
      abs_neg]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h3⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h3⟩⟩
  have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
    Measure.measurePreserving_neg volume
  have hint_p : IntegrableOn (fun y ↦ (g (x + y) - g x) * J y) A volume := by
    have hcomp := (hmp.integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hint_m
    rw [hpreA] at hcomp
    exact hcomp.congr_fun (fun y _ ↦ by dsimp; rw [sub_neg_eq_add, hJ.symm y]) hmeasA
  have hsym : (∫ y in A, (g (x + y) - g x) * J y) = ∫ y in A, (g (x - y) - g x) * J y := by
    have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun y ↦ (g (x - y) - g x) * J y) A
    rw [hpreA] at h1; rw [← h1]
    exact setIntegral_congr_fun hmeasA fun y _ ↦ by rw [sub_neg_eq_add, hJ.symm y]
  have hadd := integral_add hint_p hint_m
  rw [show (fun y ↦ (g (x + y) - g x) * J y + (g (x - y) - g x) * J y) =
      fun y ↦ (g (x + y) + g (x - y) - 2 * g x) * J y from funext fun y ↦ by ring, hsym] at hadd
  change nonlocalInnerOp J b g x - nonlocalInnerOp J a g x = ∫ y in A, (g (x - y) - g x) * J y
  rw [hsplit, hadd]; ring

private lemma nonlocalInner_add_outer_le_of_sandwich {J ψ w χ : ℝ → ℝ} {r r' x : ℝ}
    (hJ : IsSymmetricLevyKernel J) (hψ : ContDiff ℝ 2 ψ) (hχ : ContDiff ℝ 2 χ)
    (hw_meas : AEStronglyMeasurable w volume) (hw_bdd : ∃ M, ∀ y, |w y| ≤ M)
    (hr : 0 < r) (hr' : 0 < r')
    (hψw : ∀ y, ψ y - ψ x ≤ w y - w x) (hwχ : ∀ y, w y - w x ≤ χ y - χ x) :
    nonlocalInnerOp J r ψ x + nonlocalOuterOp J r w x ≤
      nonlocalInnerOp J r' χ x + nonlocalOuterOp J r' w x := by
  have hinner_mono : ∀ ρ > 0, nonlocalInnerOp J ρ ψ x ≤ nonlocalInnerOp J ρ χ x := fun ρ hρ ↦ by
    rw [show nonlocalInnerOp J ρ ψ x = nonlocalInnerOp J ρ (fun z ↦ ψ z + (χ x - ψ x)) x by
      simp only [nonlocalInnerOp_def]; congr 2; ext y; ring]
    exact nonlocalInnerOp_mono_of_contact hJ.nonneg
      (hJ.integrableOn_inner_of_contDiffOn_Icc hρ (hψ.add contDiff_const).contDiffOn)
      (hJ.integrableOn_inner_of_contDiffOn_Icc hρ hχ.contDiffOn)
      (fun y _ ↦ ⟨by linarith [hψw (x + y), hwχ (x + y)], by linarith [hψw (x - y), hwχ (x - y)]⟩)
      (by ring)
  have houter_split : ∀ a b, 0 < a → a ≤ b →
      nonlocalOuterOp J a w x - nonlocalOuterOp J b w x =
        ∫ y in (Set.Ioo (-b) b ∩ {y : ℝ | a ≤ |y|}), (w (x - y) - w x) * J y := by
    intro a b ha hab
    let A : Set ℝ := Set.Ioo (-b) b ∩ {y : ℝ | a ≤ |y|}
    have hdisj : Disjoint A {y : ℝ | b ≤ |y|} :=
      Set.disjoint_iff.mpr fun y ⟨⟨hy1, _⟩, hy2⟩ ↦ (abs_lt.mpr hy1).not_ge hy2
    have hunion : {y : ℝ | a ≤ |y|} = A ∪ {y : ℝ | b ≤ |y|} := by
      ext y; simp only [A, Set.mem_union, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ (lt_or_ge |y| b).imp (fun hlt ↦ ⟨abs_lt.mp hlt, h⟩) id,
        fun h ↦ h.elim And.right (le_trans hab)⟩
    have hint := hJ.integrableOn_outer_diff x ha hw_meas hw_bdd
    rw [nonlocalOuterOp_def, nonlocalOuterOp_def]
    conv_lhs =>
      rw [hunion, setIntegral_union hdisj (measurableSet_le_abs b)
        (hint.mono_set (hunion ▸ Set.subset_union_left))
        (hint.mono_set (hunion ▸ Set.subset_union_right))]
    ring
  rcases le_total r' r with hle | hle
  · have hann : nonlocalInnerOp J r ψ x - nonlocalInnerOp J r' ψ x ≤
        nonlocalOuterOp J r' w x - nonlocalOuterOp J r w x := by
      rw [nonlocalInnerOp_sub_eq_annulus hJ hψ hr' hle, houter_split r' r hr' hle]
      exact setIntegral_mono_on (integrableOn_diff_annulus hJ hψ.continuous hr')
        ((hJ.integrableOn_outer_diff x hr' hw_meas hw_bdd).mono_set Set.inter_subset_right)
        (measurableSet_Ioo.inter (measurableSet_le_abs r')) fun y _ ↦
        mul_le_mul_of_nonneg_right (hψw (x - y)) (hJ.nonneg y)
    linarith [hinner_mono r' hr']
  · have hann : nonlocalOuterOp J r w x - nonlocalOuterOp J r' w x ≤
        nonlocalInnerOp J r' χ x - nonlocalInnerOp J r χ x := by
      rw [houter_split r r' hr hle, nonlocalInnerOp_sub_eq_annulus hJ hχ hr hle]
      exact setIntegral_mono_on
        ((hJ.integrableOn_outer_diff x hr hw_meas hw_bdd).mono_set Set.inter_subset_right)
        (integrableOn_diff_annulus hJ hχ.continuous hr)
        (measurableSet_Ioo.inter (measurableSet_le_abs r)) fun y _ ↦
        mul_le_mul_of_nonneg_right (hwχ (x - y)) (hJ.nonneg y)
    linarith [hinner_mono r hr]

/-! ### Private Perron family helpers and finite-horizon Perron existence -/

private def perronSubsolFamily (J f u₀ : ℝ → ℝ) (T : ℝ) : Set (ℝ → ℝ → ℝ) :=
  {v | IsNonlocalViscositySubsol J f T v ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x, v t x ∈ Set.Icc 0 1) ∧ ∀ x, v 0 x ≤ u₀ x}

private def perronSup (J f u₀ : ℝ → ℝ) (T : ℝ) (t x : ℝ) : ℝ :=
  sSup ((fun v : ℝ → ℝ → ℝ ↦ v t x) '' perronSubsolFamily J f u₀ T)

private lemma perron_init_lo {J f u₀ : ℝ → ℝ} {Lf : ℝ≥0} {T : ℝ}
    (hJ : IsSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hT : 0 < T)
    (hu₀_cont : Continuous u₀) (hu₀_mem : ∀ x, u₀ x ∈ Set.Icc 0 1) :
    ∀ x₀, u₀ x₀ ≤ lscEnvelopeOn T (perronSup J f u₀ T) 0 x₀ := fun x₀ ↦ by
  have hba : ∀ t ∈ Set.Icc 0 T, ∀ x,
      BddAbove ((fun v : ℝ → ℝ → ℝ ↦ v t x) '' perronSubsolFamily J f u₀ T) :=
    fun t ht x ↦ ⟨1, fun _ ⟨v, hv, hvy⟩ ↦ hvy ▸ (hv.2.1 t ht x).2⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨η, hη, hcont_η⟩ := Metric.continuous_iff.mp hu₀_cont x₀ ε hε
  obtain ⟨_, _, hbar⟩ := smooth_lower_barrier_at hJ hLf.continuousOn hη
  let a : ℝ := max 0 (u₀ x₀ - ε)
  have ha : a ∈ Set.Icc 0 1 := ⟨le_max_left _ _, max_le zero_le_one (by linarith [(hu₀_mem x₀).2])⟩
  obtain ⟨B, hB_sub, hB_cont, hB_at, hB_le, hB_out⟩ := hbar T hT x₀ a ha
  let v : ℝ → ℝ → ℝ := fun t x ↦ max (B t x) 0
  have hv_sub : IsNonlocalViscositySubsol J f T v := hB_sub.max_zero hJ hf0
  have hv_in : v ∈ perronSubsolFamily J f u₀ T :=
    ⟨hv_sub, fun t ht x ↦ ⟨le_max_right _ _, nonlocal_viscosity_comparison hJ hLf hT hv_sub
      (isNonlocalViscositySupersol_iff.mpr (isNonlocalViscositySupersolOn_const hJ subset_rfl
        (by rw [reactionExt_of_one_le hf1 le_rfl])))
      (fun y ↦ max_le ((hB_le y).trans ha.2) zero_le_one) t ht x⟩,
      fun x ↦ max_le ((lt_or_ge |x - x₀| η).elim
        (fun hx ↦ by
          have h1 := hcont_η x (by rwa [Real.dist_eq]); rw [Real.dist_eq, abs_lt] at h1
          exact (hB_le x).trans (max_le (hu₀_mem x).1 (by linarith)))
        (fun hx ↦ (hB_out x hx).trans (hu₀_mem x).1)) (hu₀_mem x).1⟩
  have hv_le : v 0 x₀ ≤ lscEnvelopeOn T (perronSup J f u₀ T) 0 x₀ :=
    le_lscEnvelopeOn_of_lsc (hB_cont.sup continuousOn_const).lowerSemicontinuousOn
      (fun t ht x ↦ le_csSup (hba t ht x) ⟨v, hv_in, rfl⟩) ⟨le_rfl, hT.le⟩ x₀
  have hv0 : u₀ x₀ - ε ≤ v 0 x₀ := by
    dsimp [v]; rw [hB_at 0, mul_zero, sub_zero]
    exact (le_max_right 0 (u₀ x₀ - ε)).trans (le_max_left _ _)
  linarith

private lemma perron_init_hi {J f u₀ : ℝ → ℝ} {Lf : ℝ≥0} {T : ℝ}
    (hJ : IsSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1))
    (hf0 : f 0 = 0) (hT : 0 < T)
    (hu₀_cont : Continuous u₀) (hu₀_mem : ∀ x, u₀ x ∈ Set.Icc 0 1) :
    ∀ x₀, uscEnvelopeOn T (perronSup J f u₀ T) 0 x₀ ≤ u₀ x₀ := fun x₀ ↦ by
  have hℱ_ne : (perronSubsolFamily J f u₀ T).Nonempty :=
    ⟨fun _ _ ↦ 0, isNonlocalViscositySubsol_iff.mpr (isNonlocalViscositySubsolOn_const hJ subset_rfl
      (by rw [reactionExt_of_nonpos hf0 le_rfl])),
      fun _ _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun x ↦ (hu₀_mem x).1⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨η, hη, hcont_η⟩ := Metric.continuous_iff.mp hu₀_cont x₀ ε hε
  obtain ⟨_, _, hbar⟩ := smooth_upper_barrier_at hJ hLf.continuousOn hη
  let a : ℝ := min 1 (u₀ x₀ + ε)
  have ha : a ∈ Set.Icc 0 1 := ⟨le_min zero_le_one (by linarith [(hu₀_mem x₀).1]), min_le_left _ _⟩
  obtain ⟨B, hB_sup, hB_cont, hB_at, hB_ge, hB_out⟩ := hbar T hT x₀ a ha
  have hB_init : ∀ x, u₀ x ≤ B 0 x := fun x ↦ (lt_or_ge |x - x₀| η).elim
    (fun hx ↦ by
      have h1 := hcont_η x (by rwa [Real.dist_eq]); rw [Real.dist_eq, abs_lt] at h1
      exact (le_min (hu₀_mem x).2 (by linarith)).trans (hB_ge x))
    (fun hx ↦ (hu₀_mem x).2.trans (hB_out x hx))
  have huStar_le : uscEnvelopeOn T (perronSup J f u₀ T) 0 x₀ ≤ B 0 x₀ :=
    uscEnvelopeOn_le_of_usc hB_cont.upperSemicontinuousOn
      (fun t ht x ↦ csSup_le (hℱ_ne.image _) fun _ ⟨v, hv, hvy⟩ ↦
        hvy ▸ nonlocal_viscosity_comparison hJ hLf hT hv.1 hB_sup
          (fun y ↦ (hv.2.2 y).trans (hB_init y)) t ht x) ⟨le_rfl, hT.le⟩ x₀
  have hB0 : B 0 x₀ ≤ u₀ x₀ + ε := by rw [hB_at 0, mul_zero, add_zero]; exact min_le_right _ _
  linarith

private lemma perron_bump_visc_at_psi {J f : ℝ → ℝ} {Lf : ℝ≥0}
    {T r r' t₀ x₀ t₁ x₁ η γ δ ε₀ : ℝ} {uStar uSub φ₁ χ : ℝ → ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1))
    (hr : 0 < r) (hr' : 0 < r') (ht₀_icc : t₀ ∈ Set.Icc 0 T) (ht₁_ioc : t₁ ∈ Set.Ioc 0 T)
    (hφ₁ : IsViscosityTestFn T φ₁) (hχ : IsViscosityTestFn T χ)
    (hlsc_sub : LowerSemicontinuousOn (Function.uncurry uSub) (Set.Icc 0 T ×ˢ Set.univ))
    (huSub_bdd : ∀ t ∈ Set.Icc 0 T, ∀ x, |uSub t x| ≤ 1)
    (huSub_le_star : ∀ t ∈ Set.Icc 0 T, ∀ x, uSub t x ≤ uStar t x)
    (hη_eq : η = -(deriv (fun s ↦ φ₁ s x₀) t₀ - nonlocalInnerOp J r (φ₁ t₀) x₀ -
      nonlocalOuterOp J r (uSub t₀) x₀ - reactionExt f (uSub t₀ x₀)))
    (hγI : γ * (∫ y in Set.Ioo (-r) r, y ^ 2 * J y) ≤ η / 8)
    (hεJ : ε₀ ≤ η / (8 * ((∫ y in {y : ℝ | r ≤ |y|}, J y) + 1)))
    (hεL : ε₀ ≤ η / (8 * ((Lf : ℝ) + 1)))
    (hdt_ball : deriv (fun s ↦ φ₁ s x₁) t₁ - 2 * γ * (t₁ - t₀) ≤
      deriv (fun s ↦ φ₁ s x₀) t₀ + η / 8)
    (hin_ball : nonlocalInnerOp J r (φ₁ t₀) x₀ - η / 8 ≤ nonlocalInnerOp J r (φ₁ t₁) x₁)
    (hout_ball : (∫ y in {y : ℝ | r ≤ |y|}, uSub t₀ (x₀ - y) * J y) - η / 8 ≤
      ∫ y in {y : ℝ | r ≤ |y|}, uSub t₁ (x₁ - y) * J y)
    (hη_pos : 0 < η) :
    let ψ : ℝ → ℝ → ℝ := fun t x ↦ φ₁ t x + δ - γ * ((t - t₀) ^ 2 + (x - x₀) ^ 2)
    let w : ℝ → ℝ → ℝ := fun t x ↦ max (uStar t x) (ψ t x)
    IsViscosityTestFn T ψ → AEStronglyMeasurable (w t₁) volume → (∀ x, |w t₁ x| ≤ 1) →
    uStar t₁ x₁ < ψ t₁ x₁ → |ψ t₁ x₁ - uSub t₀ x₀| ≤ ε₀ →
    (∀ t ∈ Set.Icc 0 T, ∀ x, w t x - χ t x ≤ w t₁ x₁ - χ t₁ x₁) →
    deriv (fun s ↦ χ s x₁) t₁ - nonlocalInnerOp J r' (χ t₁) x₁ -
      nonlocalOuterOp J r' (w t₁) x₁ - reactionExt f (w t₁ x₁) ≤ 0 := by
  intro ψ w hψ_test hw_meas hw_bdd hgt_u hclose hmax₁
  have ht₁_icc : t₁ ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self ht₁_ioc
  obtain ⟨_, hφ₁_dt, hφ₁_c2, _, _⟩ := isViscosityTestFn_iff.mp hφ₁
  have hw_eq : w t₁ x₁ = ψ t₁ x₁ := max_eq_right hgt_u.le
  let I_sq : ℝ := ∫ y in Set.Ioo (-r) r, y ^ 2 * J y
  let J_out : ℝ := ∫ y in {y : ℝ | r ≤ |y|}, J y
  have hJout_nn : 0 ≤ J_out := integral_nonneg hJ.nonneg
  have hdt_χ : deriv (fun s ↦ χ s x₁) t₁ ≤ deriv (fun s ↦ ψ s x₁) t₁ := by
    have hnn := deriv_nonneg_of_isMaxOn_Icc ht₁_ioc
      (((isViscosityTestFn_iff.mp hψ_test).2.1 t₁ ht₁_ioc x₁).sub
        ((isViscosityTestFn_iff.mp hχ).2.1 t₁ ht₁_ioc x₁)) fun s hs ↦ by
        have h := hmax₁ s hs x₁; have hle : ψ s x₁ ≤ w s x₁ := le_max_right _ _
        dsimp only [Pi.sub_apply]; rw [hw_eq] at h; linarith
    rw [deriv_sub ((isViscosityTestFn_iff.mp hψ_test).2.1 t₁ ht₁_ioc x₁)
      ((isViscosityTestFn_iff.mp hχ).2.1 t₁ ht₁_ioc x₁)] at hnn
    linarith
  have hdt_ψ : deriv (fun s ↦ ψ s x₁) t₁ = deriv (fun s ↦ φ₁ s x₁) t₁ - 2 * γ * (t₁ - t₀) :=
    (((hφ₁_dt t₁ ht₁_ioc x₁).hasDerivAt.add_const δ).sub
      (hasDerivAt_quad_time γ t₀ x₀ t₁ x₁)).deriv
  have hin_ψ : nonlocalInnerOp J r (ψ t₁) x₁ = nonlocalInnerOp J r (φ₁ t₁) x₁ - γ * I_sq := by
    have h := nonlocalInnerOp_add_quad (c := -γ) (d := δ) (t₀ := t₀) (x₀ := x₀) (x₁ := x₁)
      hJ hr (hφ₁_c2 t₁ ht₁_ioc)
    have hψ_eq : ψ t₁ = fun x ↦ φ₁ t₁ x + δ + (-γ) * ((t₁ - t₀) ^ 2 + (x - x₀) ^ 2) := by
      ext x; dsimp [ψ]; ring
    rw [hψ_eq, h]; dsimp [I_sq]; ring
  have hsand := nonlocalInner_add_outer_le_of_sandwich hJ
    ((isViscosityTestFn_iff.mp hψ_test).2.2.1 t₁ ht₁_ioc)
    ((isViscosityTestFn_iff.mp hχ).2.2.1 t₁ ht₁_ioc) hw_meas ⟨1, hw_bdd⟩ hr hr'
    (fun y ↦ by rw [← hw_eq]; linarith [le_max_right (uStar t₁ y) (ψ t₁ y)])
    (fun y ↦ by linarith [hmax₁ t₁ ht₁_icc y])
  have hS_int : IntegrableOn J {y : ℝ | r ≤ |y|} volume := hJ.integrableOn_outer_of_pos hr
  have hint_mul : ∀ {g : ℝ → ℝ}, AEStronglyMeasurable g volume → (∀ y, |g y| ≤ 1) → ∀ x,
      IntegrableOn (fun y ↦ g (x - y) * J y) {y : ℝ | r ≤ |y|} volume := fun hg hbd x ↦
    hS_int.mono' ((hg.comp_measurePreserving
      (volume.measurePreserving_sub_left x)).mul hJ.aestronglyMeasurable).restrict
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg y)]
        exact mul_le_of_le_one_left (hJ.nonneg y) (hbd _))
  have hsp : ∀ {g : ℝ → ℝ} {x : ℝ}, IntegrableOn (fun y ↦ g (x - y) * J y) {y : ℝ | r ≤ |y|}
      volume → nonlocalOuterOp J r g x = (∫ y in {y : ℝ | r ≤ |y|}, g (x - y) * J y) -
        g x * J_out := fun hint ↦ by
    rw [nonlocalOuterOp_def, ← integral_const_mul, ← integral_sub hint (hS_int.const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
  have hint_w1 := hint_mul hw_meas hw_bdd x₁
  have hsp_w := hw_eq ▸ hsp hint_w1
  have hsp_v0 := hsp (hint_mul (aestronglyMeasurable_of_lowerSemicontinuousOn hlsc_sub ht₀_icc)
    (huSub_bdd t₀ ht₀_icc) x₀)
  have hw_ge_v : (∫ y in {y : ℝ | r ≤ |y|}, uSub t₁ (x₁ - y) * J y) ≤
      ∫ y in {y : ℝ | r ≤ |y|}, w t₁ (x₁ - y) * J y :=
    setIntegral_mono_on (hint_mul (aestronglyMeasurable_of_lowerSemicontinuousOn hlsc_sub ht₁_icc)
      (huSub_bdd t₁ ht₁_icc) x₁) hint_w1 (measurableSet_le_abs r) fun y _ ↦
      mul_le_mul_of_nonneg_right ((huSub_le_star t₁ ht₁_icc _).trans (le_max_left _ _))
        (hJ.nonneg y)
  have hJ_err : (ψ t₁ x₁ - uSub t₀ x₀) * J_out ≤ η / 8 :=
    (mul_le_mul_of_nonneg_right (((le_abs_self _).trans hclose).trans hεJ) hJout_nn).trans
      (by simpa [mul_comm] using mul_div_eight_le hη_pos hJout_nn)
  have hreac_bd : reactionExt f (uSub t₀ x₀) - η / 8 ≤ reactionExt f (ψ t₁ x₁) := by
    have hlip := abs_reactionExt_sub_le hLf (uSub t₀ x₀) (ψ t₁ x₁)
    rw [abs_sub_comm (uSub t₀ x₀) (ψ t₁ x₁)] at hlip
    have h1 := (mul_le_mul_of_nonneg_left (hclose.trans hεL) Lf.coe_nonneg).trans
      (mul_div_eight_le hη_pos Lf.coe_nonneg)
    linarith [le_abs_self (reactionExt f (uSub t₀ x₀) - reactionExt f (ψ t₁ x₁))]
  rw [hw_eq]; linarith

private lemma perron_lscEnvelope_isSupersol {J f u₀ : ℝ → ℝ} {Lf : ℝ≥0} {T : ℝ}
    (hJ : IsSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1))
    (hf1 : f 1 = 0) (hT : 0 < T)
    (hba : ∀ t ∈ Set.Icc 0 T, ∀ x,
      BddAbove ((fun v : ℝ → ℝ → ℝ ↦ v t x) '' perronSubsolFamily J f u₀ T))
    (hU_bdd : ∀ t ∈ Set.Icc 0 T, ∀ x, |perronSup J f u₀ T t x| ≤ 1)
    (huStar_sub : IsNonlocalViscositySubsol J f T (uscEnvelopeOn T (perronSup J f u₀ T)))
    (huStar_mem : ∀ t ∈ Set.Icc 0 T, ∀ x,
      uscEnvelopeOn T (perronSup J f u₀ T) t x ∈ Set.Icc 0 1)
    (huSub_mem : ∀ t ∈ Set.Icc 0 T, ∀ x,
      lscEnvelopeOn T (perronSup J f u₀ T) t x ∈ Set.Icc 0 1)
    (huStar_init : ∀ x, uscEnvelopeOn T (perronSup J f u₀ T) 0 x = u₀ x) :
    IsNonlocalViscositySupersol J f T (lscEnvelopeOn T (perronSup J f u₀ T)) := by
  let U := perronSup J f u₀ T
  let uStar := uscEnvelopeOn T U
  let uSub := lscEnvelopeOn T U
  have huSub_le_star : ∀ t ∈ Set.Icc 0 T, ∀ x, uSub t x ≤ uStar t x := fun t ht x ↦
    (lscEnvelopeOn_le hU_bdd ht x).trans (le_uscEnvelopeOn hU_bdd ht x)
  have hlsc_sub := lowerSemicontinuousOn_lscEnvelopeOn hU_bdd
  rw [isNonlocalViscositySupersol_iff, isNonlocalViscositySupersolOn_iff]
  refine ⟨hlsc_sub, ⟨1, fun t ht x ↦ abs_lscEnvelopeOn_le hU_bdd ht x⟩,
    fun t ht ↦ aestronglyMeasurable_of_lowerSemicontinuousOn hlsc_sub (Set.Ioc_subset_Icc_self ht),
    fun φ hφ t₀ x₀ hmem hmin r hr ↦ ?_⟩
  by_contra hneg; push Not at hneg
  have ht₀_ioc : t₀ ∈ Set.Ioc 0 T := hmem.1
  have ht₀_icc : t₀ ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self ht₀_ioc
  let φ₁ : ℝ → ℝ → ℝ := fun t x ↦ φ t x + (uSub t₀ x₀ - φ t₀ x₀)
  have hφ₁ : IsViscosityTestFn T φ₁ := hφ.add (isViscosityTestFn_const T _)
  have hφ₁_at : φ₁ t₀ x₀ = uSub t₀ x₀ := by dsimp [φ₁]; ring
  have hφ₁_le : ∀ t ∈ Set.Icc 0 T, ∀ x, φ₁ t x ≤ uSub t x := fun t ht x ↦ by
    dsimp [φ₁]; linarith [hmin t ht x]
  have hdt_eq : deriv (fun s ↦ φ₁ s x₀) t₀ = deriv (fun s ↦ φ s x₀) t₀ := by
    dsimp [φ₁]; exact deriv_add_const _
  have hin_eq : nonlocalInnerOp J r (φ₁ t₀) x₀ = nonlocalInnerOp J r (φ t₀) x₀ := by
    simp only [nonlocalInnerOp_def, φ₁]; congr 2; ext y; ring
  let η : ℝ := -(deriv (fun s ↦ φ₁ s x₀) t₀ - nonlocalInnerOp J r (φ₁ t₀) x₀ -
    nonlocalOuterOp J r (uSub t₀) x₀ - reactionExt f (uSub t₀ x₀))
  have hη : 0 < η := by dsimp [η]; rw [hdt_eq, hin_eq]; linarith
  have huSub_lt_one : uSub t₀ x₀ < 1 := by
    refine lt_of_le_of_ne (huSub_mem t₀ ht₀_icc x₀).2 fun heq1 ↦ ?_
    have hφ₁_max : ∀ t ∈ Set.Icc 0 T, ∀ x, φ₁ t x ≤ φ₁ t₀ x₀ := fun t ht x ↦ by
      rw [hφ₁_at, heq1]; exact (hφ₁_le t ht x).trans (huSub_mem t ht x).2
    have hdt_nn := deriv_nonneg_of_isMaxOn_Icc ht₀_ioc
      ((isViscosityTestFn_iff.mp hφ₁).2.1 t₀ ht₀_ioc x₀) fun s hs ↦ hφ₁_max s hs x₀
    have hin_np := nonlocalInnerOp_nonpos_of_le hJ.nonneg (r := r) fun y ↦ hφ₁_max t₀ ht₀_icc y
    have hout_np := nonlocalOuterOp_nonpos_of_le hJ.nonneg (r := r) fun y ↦
      heq1 ▸ (huSub_mem t₀ ht₀_icc y).2
    have hreac0 : reactionExt f (uSub t₀ x₀) = 0 := by rw [heq1, reactionExt_of_one_le hf1 le_rfl]
    dsimp [η] at hη; linarith
  let I_sq : ℝ := ∫ y in Set.Ioo (-r) r, y ^ 2 * J y
  have hIsq_nn : 0 ≤ I_sq := integral_nonneg fun y ↦ mul_nonneg (sq_nonneg y) (hJ.nonneg y)
  let J_out : ℝ := ∫ y in {y : ℝ | r ≤ |y|}, J y
  have hJout_nn : 0 ≤ J_out := integral_nonneg hJ.nonneg
  let γ : ℝ := η / (8 * (I_sq + 1))
  have hγ : 0 < γ := div_pos hη (by linarith)
  have hγI : γ * I_sq ≤ η / 8 := by simpa [mul_comm, γ] using mul_div_eight_le hη hIsq_nn
  let ε₀ : ℝ := min ((1 - uSub t₀ x₀) / 2)
    (min (η / (8 * (J_out + 1))) (η / (8 * ((Lf : ℝ) + 1))))
  have hε₀ : 0 < ε₀ :=
    lt_min (by linarith) (lt_min (div_pos hη (by linarith)) (div_pos hη (by positivity)))
  obtain ⟨hφ₁_cont, _, _, hφ₁_dtc, _⟩ := isViscosityTestFn_iff.mp hφ₁
  obtain ⟨ρ_a, hρa, hba_dt⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (hφ₁_dtc (t₀, x₀) ⟨ht₀_ioc, trivial⟩) (η / 16) (by positivity)
  let ρ₁ : ℝ := min ρ_a (η / (32 * γ))
  have hρ₁ : 0 < ρ₁ := lt_min hρa (by positivity)
  have hdt_ball : ∀ t ∈ Set.Ioc 0 T, ∀ x, |t - t₀| < ρ₁ → |x - x₀| < ρ₁ →
      deriv (fun s ↦ φ₁ s x) t - 2 * γ * (t - t₀) ≤ deriv (fun s ↦ φ₁ s x₀) t₀ + η / 8 := by
    intro t ht x h1 h2
    have hdt_close := hba_dt (x := (t, x)) ⟨ht, trivial⟩ (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (h1.trans_le (min_le_left _ _)) (h2.trans_le (min_le_left _ _)))
    rw [Real.dist_eq, abs_lt] at hdt_close
    have h2γ : |2 * γ * (t - t₀)| ≤ η / 16 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * γ)]
      exact (mul_le_mul_of_nonneg_left (h1.le.trans (min_le_right _ _)) (by positivity)).trans_eq
        (by field_simp [hγ.ne']; ring)
    linarith [neg_le_of_abs_le h2γ]
  obtain ⟨ρ₂, hρ₂, hba_v⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hφ₁_cont (t₀, x₀) ⟨ht₀_icc, trivial⟩) (ε₀ / 3) (by positivity)
  have hval_ball : ∀ t ∈ Set.Icc 0 T, ∀ x, |t - t₀| < ρ₂ → |x - x₀| < ρ₂ →
      |φ₁ t x - uSub t₀ x₀| ≤ ε₀ / 3 := fun t ht x h1 h2 ↦ by
    simpa [Real.dist_eq, Function.uncurry, hφ₁_at] using (hba_v (x := (t, x)) ⟨ht, trivial⟩
      (by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt h1 h2)).le
  obtain ⟨ρ₃, hρ₃, hin_ball⟩ := exists_ball_nonlocalInnerOp_ge x₀ hJ hφ₁ hr ht₀_ioc
    (show 0 < η / 8 by positivity)
  obtain ⟨ρ₄, hρ₄, hout_ball⟩ := exists_ball_outer_integral_ge_of_lsc x₀ hJ hlsc_sub huSub_mem
    hr ht₀_icc (show 0 < η / 8 by positivity)
  let ρ : ℝ := min (t₀ / 2) (min (min ρ₁ ρ₂) (min (min ρ₃ ρ₄) (√(ε₀ / (3 * γ)))))
  have hρ : 0 < ρ := lt_min (by linarith [ht₀_ioc.1])
    (lt_min (lt_min hρ₁ hρ₂) (lt_min (lt_min hρ₃ hρ₄) (Real.sqrt_pos.mpr (by positivity))))
  have hγρ2 : γ * ρ ^ 2 ≤ ε₀ / 3 := by
    have hsq := pow_le_pow_left₀ hρ.le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 3 * γ)).mp hsq]
  let δ : ℝ := γ * ρ ^ 2 / 2
  have hδ : 0 < δ := by positivity
  let ψ : ℝ → ℝ → ℝ := fun t x ↦ φ₁ t x + δ - γ * ((t - t₀) ^ 2 + (x - x₀) ^ 2)
  have hψ_test : IsViscosityTestFn T ψ :=
    (hφ₁.add (isViscosityTestFn_const T δ)).sub
      (((isViscosityTestFn_of_time T ((contDiff_id.sub contDiff_const).pow 2)).add
        (isViscosityTestFn_of_space T ((contDiff_id.sub contDiff_const).pow 2))).const_mul γ)
  have hψ_cont := (isViscosityTestFn_iff.mp hψ_test).1
  have hψ_outside : ∀ t ∈ Set.Icc 0 T, ∀ x,
      ρ ^ 2 ≤ (t - t₀) ^ 2 + (x - x₀) ^ 2 → ψ t x < uSub t x := fun t ht x hge ↦ by
    have h1 := hφ₁_le t ht x; dsimp [ψ, δ]; nlinarith only [h1, hge, sq_pos_of_pos hρ, hγ]
  have hψ_inside_close : ∀ t ∈ Set.Icc 0 T, ∀ x,
      (t - t₀) ^ 2 + (x - x₀) ^ 2 < ρ ^ 2 → |ψ t x - uSub t₀ x₀| ≤ ε₀ := fun t ht x hlt ↦ by
    obtain ⟨h1, h2⟩ := abs_lt_of_sq_add_sq_lt hρ hlt
    have hρ₂' : ρ ≤ ρ₂ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have hval := hval_ball t ht x (h1.trans_le hρ₂') (h2.trans_le hρ₂')
    rw [show ψ t x - uSub t₀ x₀ =
      (φ₁ t x - uSub t₀ x₀) + (δ - γ * ((t - t₀) ^ 2 + (x - x₀) ^ 2)) by dsimp [ψ]; ring]
    refine (abs_add_le _ _).trans ?_
    have hpen : |δ - γ * ((t - t₀) ^ 2 + (x - x₀) ^ 2)| ≤ 2 * ε₀ / 3 := by
      rw [abs_le]; constructor <;>
        (dsimp [δ]; nlinarith only [hlt, hγ, hγρ2, sq_nonneg (t - t₀), sq_nonneg (x - x₀)])
    linarith only [hval, hpen]
  let w : ℝ → ℝ → ℝ := fun t x ↦ max (uStar t x) (ψ t x)
  have hw_mem : ∀ t ∈ Set.Icc 0 T, ∀ x, w t x ∈ Set.Icc 0 1 := fun t ht x ↦
    ⟨(huStar_mem t ht x).1.trans (le_max_left _ _), max_le (huStar_mem t ht x).2
      ((lt_or_ge ((t - t₀) ^ 2 + (x - x₀) ^ 2) (ρ ^ 2)).elim
        (fun hlt ↦ by linarith only [(abs_le.mp (hψ_inside_close t ht x hlt)).2,
          (min_le_left _ _ : ε₀ ≤ (1 - uSub t₀ x₀) / 2), huSub_lt_one])
        (fun hge ↦ (hψ_outside t ht x hge).le.trans (huSub_mem t ht x).2))⟩
  have hw_bdd : ∀ t ∈ Set.Icc 0 T, ∀ x, |w t x| ≤ 1 := fun t ht x ↦
    abs_le.mpr ⟨by linarith [(hw_mem t ht x).1], (hw_mem t ht x).2⟩
  have hw_init : ∀ x, w 0 x ≤ u₀ x := fun x ↦ by
    have hge : ρ ^ 2 ≤ (0 - t₀) ^ 2 + (x - x₀) ^ 2 := by
      nlinarith only [(min_le_left _ _ : ρ ≤ t₀ / 2), hρ, sq_nonneg (x - x₀), ht₀_ioc.1]
    have hle := (hψ_outside 0 ⟨le_rfl, hT.le⟩ x hge).le.trans (huSub_le_star 0 ⟨le_rfl, hT.le⟩ x)
    dsimp [w]; rw [max_eq_left hle]; exact (huStar_init x).le
  have hw_usc : UpperSemicontinuousOn (Function.uncurry w) (Set.Icc 0 T ×ˢ Set.univ) :=
    (upperSemicontinuousOn_uscEnvelopeOn hU_bdd).sup hψ_cont.upperSemicontinuousOn
  have hw_meas : ∀ t ∈ Set.Ioc 0 T, AEStronglyMeasurable (w t) volume := fun t ht ↦
    aestronglyMeasurable_of_upperSemicontinuousOn hw_usc (Set.Ioc_subset_Icc_self ht)
  have hw_sub : IsNonlocalViscositySubsol J f T w := by
    rw [isNonlocalViscositySubsol_iff, isNonlocalViscositySubsolOn_iff]
    refine ⟨hw_usc, ⟨1, hw_bdd⟩, hw_meas, fun χ hχ t₁ x₁ hmem₁ hmax₁ r' hr' ↦ ?_⟩
    have ht₁_ioc : t₁ ∈ Set.Ioc 0 T := hmem₁.1
    have ht₁_icc : t₁ ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self ht₁_ioc
    rcases le_or_gt (ψ t₁ x₁) (uStar t₁ x₁) with hle_u | hgt_u
    · have hw_eq : w t₁ x₁ = uStar t₁ x₁ := max_eq_left hle_u
      have hineq := (isNonlocalViscositySubsolOn_iff.mp
        (isNonlocalViscositySubsol_iff.mp huStar_sub)).2.2.2 χ hχ t₁ x₁ hmem₁ (fun t ht x ↦
          (sub_le_sub_right (le_max_left _ _) _).trans ((hmax₁ t ht x).trans_eq (by rw [hw_eq])))
        r' hr'
      have hout_mono := nonlocalOuterOp_mono_of_contact hJ.nonneg
        (hJ.integrableOn_outer_diff x₁ hr' (aestronglyMeasurable_of_upperSemicontinuousOn
          (upperSemicontinuousOn_uscEnvelopeOn hU_bdd) ht₁_icc)
          ⟨1, fun x ↦ abs_uscEnvelopeOn_le hU_bdd ht₁_icc x⟩)
        (hJ.integrableOn_outer_diff x₁ hr' (hw_meas t₁ ht₁_ioc) ⟨1, hw_bdd t₁ ht₁_icc⟩)
        (fun y ↦ le_max_left (uStar t₁ y) (ψ t₁ y)) hw_eq.symm
      rw [hw_eq]; linarith only [hineq, hout_mono]
    · have hball : (t₁ - t₀) ^ 2 + (x₁ - x₀) ^ 2 < ρ ^ 2 := by
        by_contra hge; push Not at hge
        linarith only [hψ_outside t₁ ht₁_icc x₁ hge, huSub_le_star t₁ ht₁_icc x₁, hgt_u]
      obtain ⟨h1ρ, h2ρ⟩ := abs_lt_of_sq_add_sq_lt hρ hball
      have hρ₁' : ρ ≤ ρ₁ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
      have hρ₃' : ρ ≤ ρ₃ := (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
      have hρ₄' : ρ ≤ ρ₄ := (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
      exact perron_bump_visc_at_psi hJ hLf hr hr' ht₀_icc ht₁_ioc hφ₁ hχ hlsc_sub
        (fun t ht x ↦ abs_lscEnvelopeOn_le hU_bdd ht x) huSub_le_star rfl hγI
        ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
        (hdt_ball t₁ ht₁_ioc x₁ (h1ρ.trans_le hρ₁') (h2ρ.trans_le hρ₁'))
        (hin_ball t₁ ht₁_ioc x₁ (h1ρ.trans_le hρ₃') (h2ρ.trans_le hρ₃'))
        (hout_ball t₁ ht₁_icc x₁ (h1ρ.trans_le hρ₄') (h2ρ.trans_le hρ₄'))
        hη hψ_test (hw_meas t₁ ht₁_ioc) (hw_bdd t₁ ht₁_icc) hgt_u
        (hψ_inside_close t₁ ht₁_icc x₁ hball) hmax₁
  have hψ_le_sub : ψ t₀ x₀ ≤ uSub t₀ x₀ := le_lscEnvelopeOn_of_lsc hψ_cont.lowerSemicontinuousOn
    (fun t ht x ↦ (le_max_right (uStar t x) (ψ t x)).trans
      (le_csSup (hba t ht x) ⟨w, ⟨hw_sub, hw_mem, hw_init⟩, rfl⟩)) ht₀_icc x₀
  have hψ_at : ψ t₀ x₀ = uSub t₀ x₀ + δ := by dsimp [ψ]; rw [hφ₁_at]; ring
  linarith

/-- Finite-horizon Cauchy existence via Perron's method: for any symmetric nonnegative Lévy kernel
$J$, reaction $f$ Lipschitz on $[0, 1]$ with $f(0) = f(1) = 0$, horizon $T > 0$, and continuous
initial datum $u_0 \colon \mathbb{R} \to [0, 1]$, there exists a continuous $[0, 1]$-valued
viscosity solution $u$ on $[0, T] \times \mathbb{R}$ with $u(0, \cdot) = u_0$. -/
theorem exists_nonlocalViscositySol_Icc {J f u₀ : ℝ → ℝ} {Lf : ℝ≥0} {T : ℝ}
    (hJ : IsSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hT : 0 < T)
    (hu₀_cont : Continuous u₀) (hu₀_mem : ∀ x, u₀ x ∈ Set.Icc 0 1) :
    ∃ u : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x, u t x ∈ Set.Icc 0 1) ∧
      (∀ x, u 0 x = u₀ x) ∧
      IsNonlocalViscositySubsol J f T u ∧
      IsNonlocalViscositySupersol J f T u := by
  let ℱ := perronSubsolFamily J f u₀ T
  have h0_mem : (fun _ _ ↦ (0 : ℝ)) ∈ ℱ :=
    ⟨isNonlocalViscositySubsol_iff.mpr (isNonlocalViscositySubsolOn_const hJ subset_rfl
      (by rw [reactionExt_of_nonpos hf0 le_rfl])),
      fun _ _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun x ↦ (hu₀_mem x).1⟩
  have hℱ_bdd : ∀ v ∈ ℱ, ∀ t ∈ Set.Icc 0 T, ∀ x, |v t x| ≤ 1 := fun v hv t ht x ↦
    abs_le.mpr ⟨by linarith [(hv.2.1 t ht x).1], (hv.2.1 t ht x).2⟩
  let U := perronSup J f u₀ T
  have hba : ∀ t ∈ Set.Icc 0 T, ∀ x, BddAbove ((fun v : ℝ → ℝ → ℝ ↦ v t x) '' ℱ) := fun t ht x ↦
    ⟨1, fun _ ⟨v, hv, hvy⟩ ↦ hvy ▸ (hv.2.1 t ht x).2⟩
  have hU_mem : ∀ t ∈ Set.Icc 0 T, ∀ x, U t x ∈ Set.Icc 0 1 := fun t ht x ↦
    ⟨le_csSup (hba t ht x) ⟨_, h0_mem, rfl⟩,
      csSup_le (Set.Nonempty.image _ ⟨_, h0_mem⟩) fun _ ⟨v, hv, hvy⟩ ↦ hvy ▸ (hv.2.1 t ht x).2⟩
  have hU_bdd : ∀ t ∈ Set.Icc 0 T, ∀ x, |U t x| ≤ 1 := fun t ht x ↦
    abs_le.mpr ⟨by linarith [(hU_mem t ht x).1], (hU_mem t ht x).2⟩
  let uStar := uscEnvelopeOn T U
  let uSub := lscEnvelopeOn T U
  have huStar_sub : IsNonlocalViscositySubsol J f T uStar :=
    isNonlocalViscositySubsol_uscEnvelopeOn_sSup hJ hLf.continuousOn ⟨_, h0_mem⟩ ⟨1, hℱ_bdd⟩
      fun v hv ↦ hv.1
  have huSub_le_U : ∀ t ∈ Set.Icc 0 T, ∀ x, uSub t x ≤ U t x := fun t ht x ↦
    lscEnvelopeOn_le hU_bdd ht x
  have hU_le_uStar : ∀ t ∈ Set.Icc 0 T, ∀ x, U t x ≤ uStar t x := fun t ht x ↦
    le_uscEnvelopeOn hU_bdd ht x
  have huStar_mem : ∀ t ∈ Set.Icc 0 T, ∀ x, uStar t x ∈ Set.Icc 0 1 := fun t ht x ↦
    ⟨(hU_mem t ht x).1.trans (hU_le_uStar t ht x),
      uscEnvelopeOn_le_of_usc upperSemicontinuousOn_const (fun t' ht' x' ↦ (hU_mem t' ht' x').2)
        ht x⟩
  have huSub_mem : ∀ t ∈ Set.Icc 0 T, ∀ x, uSub t x ∈ Set.Icc 0 1 := fun t ht x ↦
    ⟨le_lscEnvelopeOn_of_lsc lowerSemicontinuousOn_const (fun t' ht' x' ↦ (hU_mem t' ht' x').1)
        ht x, (huSub_le_U t ht x).trans (hU_mem t ht x).2⟩
  have hinit_lo := perron_init_lo hJ hLf hf0 hf1 hT hu₀_cont hu₀_mem
  have hinit_hi := perron_init_hi hJ hLf hf0 hT hu₀_cont hu₀_mem
  have huStar_init : ∀ x, uStar 0 x = u₀ x := fun x ↦ le_antisymm (hinit_hi x)
    ((hinit_lo x).trans ((huSub_le_U 0 ⟨le_rfl, hT.le⟩ x).trans (hU_le_uStar 0 ⟨le_rfl, hT.le⟩ x)))
  have huSub_sup := perron_lscEnvelope_isSupersol hJ hLf hf1 hT hba hU_bdd huStar_sub huStar_mem
    huSub_mem huStar_init
  have hcomp := nonlocal_viscosity_comparison hJ hLf hT huStar_sub huSub_sup fun x ↦ by
    rw [huStar_init x]; exact hinit_lo x
  have heq_env : ∀ t ∈ Set.Icc 0 T, ∀ x, uStar t x = uSub t x := fun t ht x ↦
    le_antisymm (hcomp t ht x) ((huSub_le_U t ht x).trans (hU_le_uStar t ht x))
  have heq_U_star : ∀ t ∈ Set.Icc 0 T, ∀ x, uStar t x = U t x := fun t ht x ↦
    le_antisymm ((heq_env t ht x).le.trans (huSub_le_U t ht x)) (hU_le_uStar t ht x)
  exact ⟨U, continuousOn_of_uscEnvelopeOn_eq_lscEnvelopeOn hU_bdd heq_env, hU_mem,
    fun x ↦ (heq_U_star 0 ⟨le_rfl, hT.le⟩ x).symm.trans (huStar_init x),
    isNonlocalViscositySubsol_iff.mpr
      (isNonlocalViscositySubsolOn_congr subset_rfl heq_U_star
        (isNonlocalViscositySubsol_iff.mp huStar_sub)),
    isNonlocalViscositySupersol_iff.mpr
      (isNonlocalViscositySupersolOn_congr subset_rfl
        (fun t ht x ↦ (heq_env t ht x).symm.trans (heq_U_star t ht x))
        (isNonlocalViscositySupersol_iff.mp huSub_sup))⟩

/-! ### Private horizon-restriction lemmas for continuous viscosity solutions -/

private lemma isNonlocalViscositySubsol_mono_time_of_continuous {J f : ℝ → ℝ} {T₁ T₂ : ℝ}
    {u : ℝ → ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) (hf : ContinuousOn f (Set.Icc 0 1))
    (hT₁ : 0 < T₁) (hT₁₂ : T₁ ≤ T₂)
    (hcont : ContinuousOn (Function.uncurry u) (Set.Icc 0 T₂ ×ˢ Set.univ))
    (hu : IsNonlocalViscositySubsol J f T₂ u) :
    IsNonlocalViscositySubsol J f T₁ u := by
  obtain ⟨_, ⟨M₀, hM₀⟩, hmeas, _⟩ := isNonlocalViscositySubsolOn_iff.mp
    (isNonlocalViscositySubsol_iff.mp hu)
  let M : ℝ := max M₀ 0
  have hM : ∀ t ∈ Set.Icc 0 T₂, ∀ x, |u t x| ≤ M := fun t ht x ↦
    (hM₀ t ht x).trans (le_max_left _ _)
  have hcont₁ : ContinuousOn (Function.uncurry u) (Set.Icc 0 T₁ ×ˢ Set.univ) :=
    hcont.mono (Set.prod_mono (Set.Icc_subset_Icc_right hT₁₂) subset_rfl)
  rw [isNonlocalViscositySubsol_iff, isNonlocalViscositySubsolOn_iff]
  refine ⟨hcont₁.upperSemicontinuousOn,
    ⟨M, fun t ht x ↦ hM t ⟨ht.1, ht.2.trans hT₁₂⟩ x⟩,
    fun t ht ↦ hmeas t ⟨ht.1, ht.2.trans hT₁₂⟩, fun φ hφ t₀ x₀ hmem hmax r hr ↦ ?_⟩
  rcases lt_or_eq_of_le hmem.1.2 with hlt | ht₀_eq
  · have hsub_ioo := ((isNonlocalViscositySubsol_iff.mp hu).mono_domain
      (Set.prod_mono (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right hT₁₂))
        subset_rfl)).mono_time_of_subset_Ioo hT₁₂ subset_rfl
    exact (isNonlocalViscositySubsolOn_iff.mp hsub_ioo).2.2.2 φ hφ t₀ x₀
      ⟨⟨hmem.1.1, hlt⟩, trivial⟩ hmax r hr
  · subst ht₀_eq
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨_, hφ_dt, hφ_c2, hφ_dtc, _⟩ := isViscosityTestFn_iff.mp hφ
    let I_sq : ℝ := ∫ y in Set.Ioo (-r) r, y ^ 2 * J y
    have hIsq_nn : 0 ≤ I_sq := integral_nonneg fun y ↦ mul_nonneg (sq_nonneg y) (hJ.nonneg y)
    let ε : ℝ := η / (2 * (I_sq + 1))
    have hε : 0 < ε := div_pos hη (by linarith only [hIsq_nn])
    let φε : ℝ → ℝ → ℝ := fun t x ↦ φ t x + ε * ((t - t₀) ^ 2 + (x - x₀) ^ 2)
    have hφε_test : IsViscosityTestFn t₀ φε := isViscosityTestFn_add_quad hφ
    let R : ℝ := √(2 / ε) + 1
    have hR_pos : 0 < R := by positivity
    have hR_sq : 2 ≤ ε * R ^ 2 := by
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (show √(2 / ε) ≤ R from le_add_of_nonneg_right zero_le_one) 2
      rw [Real.sq_sqrt (by positivity)] at h2
      exact ((div_le_iff₀ hε).mp h2).trans_eq (mul_comm _ _)
    have hdiff_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2 - φε p.1 p.2)
        (Set.Icc 0 t₀ ×ˢ Set.univ) := hcont₁.sub (isViscosityTestFn_iff.mp hφε_test).1
    have hex_s : ∀ k : ℕ, ∃ s : ℝ, 0 < s ∧ s < t₀ / 2 ∧
        u t₀ x₀ - φ t₀ x₀ - 1 / ((k : ℝ) + 2) < u (t₀ - s) x₀ - φε (t₀ - s) x₀ := fun k ↦ by
      obtain ⟨δ, hδ, hba⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        (hdiff_cont (t₀, x₀) ⟨⟨hT₁.le, le_rfl⟩, trivial⟩) (1 / ((k : ℝ) + 2)) (by positivity)
      let s : ℝ := min (δ / 2) (t₀ / 4)
      have hs_pos : 0 < s := lt_min (half_pos hδ) (by linarith only [hT₁])
      refine ⟨s, hs_pos, (min_le_right _ _).trans_lt (by linarith only [hT₁]), ?_⟩
      have h1 := hba (x := (t₀ - s, x₀))
        ⟨⟨by linarith only [hT₁, min_le_right (δ / 2) (t₀ / 4)],
          by linarith only [hs_pos]⟩, trivial⟩ (by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, sub_sub_cancel_left,
            abs_neg, abs_of_pos hs_pos]
          exact max_lt ((min_le_left _ _).trans_lt (by linarith only [hδ])) hδ)
      rw [Real.dist_eq, abs_lt] at h1; dsimp only [φε] at h1 ⊢; linarith only [h1.1]
    choose sSeq hs_pos hs_lt hs_val using hex_s
    let αSeq : ℕ → ℝ := fun k ↦ sSeq k / ((k : ℝ) + 2)
    have hα_pos : ∀ k, 0 < αSeq k := fun k ↦ div_pos (hs_pos k) (by positivity)
    have hα_half_lt_s : ∀ k, αSeq k / 2 < sSeq k := fun k ↦ by
      dsimp [αSeq]; rw [div_div, div_lt_iff₀ (by positivity)]
      nlinarith only [hs_pos k, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hex_max : ∀ k : ℕ, ∃ p ∈ Set.Icc 0 (t₀ - αSeq k / 2) ×ˢ Set.Icc (x₀ - R) (x₀ + R),
        ∀ q ∈ Set.Icc 0 (t₀ - αSeq k / 2) ×ˢ Set.Icc (x₀ - R) (x₀ + R),
          u q.1 q.2 - φε q.1 q.2 - αSeq k / (t₀ - q.1) ≤
            u p.1 p.2 - φε p.1 p.2 - αSeq k / (t₀ - p.1) := fun k ↦ by
      let K : Set (ℝ × ℝ) := Set.Icc 0 (t₀ - αSeq k / 2) ×ˢ Set.Icc (x₀ - R) (x₀ + R)
      have hK_sub : K ⊆ Set.Icc 0 t₀ ×ˢ Set.univ := fun p hp ↦
        ⟨⟨hp.1.1, hp.1.2.trans (by linarith only [hα_pos k])⟩, trivial⟩
      exact (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
        ⟨(t₀ - sSeq k, x₀), ⟨⟨by linarith only [hT₁, hs_lt k], by linarith only [hα_half_lt_s k]⟩,
          ⟨by linarith only [hR_pos], by linarith only [hR_pos]⟩⟩⟩
        ((hdiff_cont.mono hK_sub).sub (continuousOn_const.div
          (continuous_const.sub continuous_fst).continuousOn
          fun p hp ↦ show t₀ - p.1 ≠ 0 by linarith only [hp.1.2, hα_pos k]))
    choose pSeq hp_mem hp_maxK using hex_max
    have hp_val_ge : ∀ k : ℕ, u t₀ x₀ - φ t₀ x₀ - 2 / ((k : ℝ) + 2) <
        u (pSeq k).1 (pSeq k).2 - φε (pSeq k).1 (pSeq k).2 -
          αSeq k / (t₀ - (pSeq k).1) := fun k ↦ by
      have h1 := hp_maxK k (t₀ - sSeq k, x₀)
        ⟨⟨by linarith only [hT₁, hs_lt k], by linarith only [hα_half_lt_s k]⟩,
          ⟨by linarith only [hR_pos], by linarith only [hR_pos]⟩⟩
      have h2 : αSeq k / (t₀ - (t₀ - sSeq k)) = 1 / ((k : ℝ) + 2) := by
        dsimp [αSeq]; rw [sub_sub_cancel]; field_simp [(hs_pos k).ne']
      dsimp only at h1
      linarith only [h1, h2, hs_val k,
        show (2 : ℝ) / ((k : ℝ) + 2) = 1 / ((k : ℝ) + 2) + 1 / ((k : ℝ) + 2) by ring]
    have hp_sq_lt : ∀ k : ℕ, ε * (((pSeq k).1 - t₀) ^ 2 + ((pSeq k).2 - x₀) ^ 2) <
        2 / ((k : ℝ) + 2) := fun k ↦ by
      have hm := hmax (pSeq k).1
        ⟨(hp_mem k).1.1, (hp_mem k).1.2.trans (by linarith only [hα_pos k])⟩ (pSeq k).2
      have hpen_nn : 0 ≤ αSeq k / (t₀ - (pSeq k).1) :=
        div_nonneg (hα_pos k).le (by linarith only [(hp_mem k).1.2, hα_pos k])
      have hv := hp_val_ge k; dsimp [φε] at hv; linarith only [hm, hpen_nn, hv]
    have htend_of_sq : ∀ {z : ℕ → ℝ} {z₀ : ℝ},
        (∀ k, ε * (z k - z₀) ^ 2 < 2 / ((k : ℝ) + 2)) → Tendsto z atTop (𝓝 z₀) := fun hz ↦ by
      have hinv : Tendsto (fun k : ℕ ↦ 2 / (ε * ((k : ℝ) + 2))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop hε)
      refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
      filter_upwards [Metric.tendsto_nhds.mp hinv (δ ^ 2) (sq_pos_of_pos hδ)] with k hk
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hk
      refine (Real.dist_eq _ _).trans_lt (abs_lt_of_sq_lt hδ ((lt_div_iff₀ (by positivity)).mpr ?_
        |>.trans hk))
      have h2 := (lt_div_iff₀ (by positivity)).mp (hz k); linarith only [h2]
    have ht_tend := htend_of_sq (z := fun k ↦ (pSeq k).1) fun k ↦
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hε.le).trans_lt
        (hp_sq_lt k)
    have hx_tend := htend_of_sq (z := fun k ↦ (pSeq k).2) fun k ↦
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hε.le).trans_lt
        (hp_sq_lt k)
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (ht_tend (Ioi_mem_nhds hT₁))
    let t' : ℕ → ℝ := fun k ↦ (pSeq (k + K₁)).1
    let x' : ℕ → ℝ := fun k ↦ (pSeq (k + K₁)).2
    have ht'_tend : Tendsto t' atTop (𝓝 t₀) := ht_tend.comp (tendsto_add_atTop_nat K₁)
    have hx'_tend : Tendsto x' atTop (𝓝 x₀) := hx_tend.comp (tendsto_add_atTop_nat K₁)
    have ht'_ioc : ∀ k, t' k ∈ Set.Ioc 0 t₀ := fun k ↦
      ⟨hK₁ (k + K₁) (Nat.le_add_left K₁ k),
        (hp_mem (k + K₁)).1.2.trans (by linarith only [hα_pos (k + K₁)])⟩
    have hineq_k : ∀ k : ℕ,
        deriv (fun s ↦ φ s (x' k)) (t' k) + 2 * ε * (t' k - t₀) -
          (nonlocalInnerOp J r (φ (t' k)) (x' k) + ε * I_sq) -
          nonlocalOuterOp J r (u (t' k)) (x' k) - reactionExt f (u (t' k) (x' k)) ≤ 0 := fun k ↦ by
      let n : ℕ := k + K₁
      let T' : ℝ := (t' k + t₀) / 2
      have ht'_lt_T' : t' k < T' := by dsimp [T', t']; linarith only [(hp_mem n).1.2, hα_pos n]
      have hT'_lt : T' < t₀ := by dsimp [T', t']; linarith only [(hp_mem n).1.2, hα_pos n]
      have hsub_T' := ((isNonlocalViscositySubsol_iff.mp hu).mono_domain
        (Set.prod_mono (Set.Ioo_subset_Ioc_self.trans
          (Set.Ioc_subset_Ioc_right (hT'_lt.le.trans hT₁₂))) subset_rfl)).mono_time_of_subset_Ioo
        (hT'_lt.le.trans hT₁₂) subset_rfl
      let ψk : ℝ → ℝ → ℝ := fun t x ↦ φε t x + αSeq n / (t₀ - t)
      have hpen_diff : ∀ t ∈ Set.Ioc 0 T',
          HasDerivAt (fun s : ℝ ↦ αSeq n / (t₀ - s)) (αSeq n / (t₀ - t) ^ 2) t := fun t ht ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ (t₀ - s)⁻¹) ((t₀ - t) ^ 2)⁻¹ t := by
          simpa using ((hasDerivAt_id t).const_sub t₀).fun_inv
            (by dsimp; linarith only [ht.2, hT'_lt])
        simpa [div_eq_mul_inv] using h1.const_mul (αSeq n)
      have hψk_test : IsViscosityTestFn T' ψk := by
        have hφε' := isViscosityTestFn_iff.mp (hφε_test.mono_time hT'_lt.le)
        rw [isViscosityTestFn_iff]
        refine ⟨hφε'.1.add (continuousOn_const.div
            (continuous_const.sub continuous_fst).continuousOn
            fun p hp ↦ show t₀ - p.1 ≠ 0 by linarith only [hp.1.2, hT'_lt]),
          fun t ht x ↦ (hφε'.2.1 t ht x).add (hpen_diff t ht).differentiableAt,
          fun t ht ↦ (hφε'.2.2.1 t ht).add contDiff_const, ?_, ?_⟩
        · have hd_cont : ContinuousOn (fun p : ℝ × ℝ ↦ αSeq n / (t₀ - p.1) ^ 2)
              (Set.Ioc 0 T' ×ˢ Set.univ) :=
            continuousOn_const.div ((continuous_const.sub continuous_fst).pow 2).continuousOn
              fun p hp ↦ pow_ne_zero 2 (by linarith only [hp.1.2, hT'_lt])
          refine (hφε'.2.2.2.1.add hd_cont).congr fun p hp ↦ by
            dsimp [ψk]
            rw [deriv_fun_add (hφε'.2.1 p.1 hp.1 p.2) (hpen_diff p.1 hp.1).differentiableAt,
              (hpen_diff p.1 hp.1).deriv]
        · exact hφε'.2.2.2.2.congr fun p _ ↦ by
            rw [show deriv (ψk p.1) = deriv (φε p.1) from
              funext fun z ↦ by dsimp [ψk]; exact deriv_add_const _]
      have hmax_T' : ∀ t ∈ Set.Icc 0 T', ∀ x,
          u t x - ψk t x ≤ u (t' k) (x' k) - ψk (t' k) (x' k) := fun t ht x ↦ by
        have hle1 : u t₀ x₀ - φ t₀ x₀ - 1 < u (t' k) (x' k) - ψk (t' k) (x' k) := by
          have h2 : (2 : ℝ) / ((n : ℝ) + 2) ≤ 1 :=
            (div_le_one (by positivity)).mpr (by linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
          have hv := hp_val_ge n; dsimp [ψk, t', x']; linarith only [h2, hv]
        by_cases hmemK : (t, x) ∈ Set.Icc 0 (t₀ - αSeq n / 2) ×ˢ Set.Icc (x₀ - R) (x₀ + R)
        · have hm := hp_maxK n (t, x) hmemK; dsimp [ψk, t', x']; linarith only [hm]
        · have hm0 := hmax t ⟨ht.1, ht.2.trans hT'_lt.le⟩ x
          rcases lt_or_ge (t₀ - αSeq n / 2) t with ht_hi | ht_lo
          · have hbig : 2 < αSeq n / (t₀ - t) :=
              (lt_div_iff₀ (by linarith only [ht.2, hT'_lt])).mpr (by linarith only [ht_hi])
            have hquad : 0 ≤ ε * ((t - t₀) ^ 2 + (x - x₀) ^ 2) :=
              mul_nonneg hε.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
            dsimp [ψk, φε] at hle1 ⊢; linarith only [hle1, hm0, hbig, hquad]
          · have hgtR : R < |x - x₀| := by
              by_contra hleR; push Not at hleR
              exact hmemK ⟨⟨ht.1, ht_lo⟩,
                ⟨by linarith only [(abs_le.mp hleR).1], by linarith only [(abs_le.mp hleR).2]⟩⟩
            have hsq_gt : R ^ 2 < (x - x₀) ^ 2 := by
              simpa [sq_abs] using sq_lt_sq' (by linarith only [hR_pos, hgtR]) hgtR
            have hpen_nn : 0 ≤ αSeq n / (t₀ - t) :=
              div_nonneg (hα_pos n).le (by linarith only [ht.2, hT'_lt])
            have hεx : 2 < ε * (x - x₀) ^ 2 :=
              hR_sq.trans_lt (mul_lt_mul_of_pos_left hsq_gt hε)
            have hεt : 0 ≤ ε * (t - t₀) ^ 2 := mul_nonneg hε.le (sq_nonneg _)
            dsimp [ψk, φε] at hle1 ⊢; linarith only [hle1, hm0, hεx, hεt, hpen_nn]
      have hvisc := (isNonlocalViscositySubsolOn_iff.mp hsub_T').2.2.2 ψk hψk_test (t' k) (x' k)
        ⟨⟨(ht'_ioc k).1, ht'_lt_T'⟩, trivial⟩ hmax_T' r hr
      have hdt_eq : deriv (fun s ↦ ψk s (x' k)) (t' k) =
          deriv (fun s ↦ φ s (x' k)) (t' k) + 2 * ε * (t' k - t₀) + αSeq n / (t₀ - t' k) ^ 2 :=
        (((hφ_dt (t' k) (ht'_ioc k) (x' k)).hasDerivAt.add
          (hasDerivAt_quad_time ε t₀ x₀ (t' k) (x' k))).add
          (hpen_diff (t' k) ⟨(ht'_ioc k).1, ht'_lt_T'.le⟩)).deriv
      have hin_eq : nonlocalInnerOp J r (ψk (t' k)) (x' k) =
          nonlocalInnerOp J r (φ (t' k)) (x' k) + ε * I_sq := by
        have h := nonlocalInnerOp_add_quad (c := ε) (d := αSeq n / (t₀ - t' k))
          (t₀ := t₀) (x₀ := x₀) (x₁ := x' k) hJ hr (hφ_c2 (t' k) (ht'_ioc k))
        have hψ_eq : ψk (t' k) =
            fun x ↦ φ (t' k) x + αSeq n / (t₀ - t' k) + ε * ((t' k - t₀) ^ 2 + (x - x₀) ^ 2) := by
          ext x; dsimp [ψk, φε]; ring
        rw [hψ_eq, h]
      have hpen_d_nn : 0 ≤ αSeq n / (t₀ - t' k) ^ 2 := div_nonneg (hα_pos n).le (sq_nonneg _)
      rw [hdt_eq, hin_eq] at hvisc; linarith only [hvisc, hpen_d_nn]
    have hpt := tendsto_prod_Icc (fun k ↦ Set.Ioc_subset_Icc_self (ht'_ioc k)) ht'_tend hx'_tend
    have hdt_tend : Tendsto (fun k ↦ deriv (fun s ↦ φ s (x' k)) (t' k) + 2 * ε * (t' k - t₀))
        atTop (𝓝 (deriv (fun s ↦ φ s x₀) t₀)) := by
      have h1 := (hφ_dtc (t₀, x₀) ⟨⟨hT₁, le_rfl⟩, trivial⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (ht'_tend.prodMk_nhds hx'_tend)
          (Eventually.of_forall fun k ↦ ⟨ht'_ioc k, trivial⟩))
      have h2 : Tendsto (fun k ↦ 2 * ε * (t' k - t₀)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := 2 * ε)).mul
          (ht'_tend.sub (tendsto_const_nhds (x := t₀)))
      simpa using h1.add h2
    have hin_tend : Tendsto (fun k ↦ nonlocalInnerOp J r (φ (t' k)) (x' k) + ε * I_sq)
        atTop (𝓝 (nonlocalInnerOp J r (φ t₀) x₀ + ε * I_sq)) :=
      (tendsto_nonlocalInnerOp_of_isViscosityTestFn hJ hφ hr ⟨hT₁, le_rfl⟩ ht'_ioc
        ht'_tend hx'_tend).add tendsto_const_nhds
    have hout_tend : Tendsto (fun k ↦ nonlocalOuterOp J r (u (t' k)) (x' k))
        atTop (𝓝 (nonlocalOuterOp J r (u t₀) x₀)) := by
      simp only [nonlocalOuterOp_def]
      refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ (2 * M) * J y) ?_ ?_
        ((hJ.integrableOn_outer_of_pos hr).const_mul (2 * M)) ?_
      · exact Eventually.of_forall fun k ↦
          ((((hmeas (t' k) ⟨(ht'_ioc k).1, (ht'_ioc k).2.trans hT₁₂⟩).comp_measurePreserving
            (volume.measurePreserving_sub_left (x' k))).sub
            aestronglyMeasurable_const).mul hJ.aestronglyMeasurable).restrict
      · refine Eventually.of_forall fun k ↦ Eventually.of_forall fun y ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg y)]
        have hk2 : t' k ∈ Set.Icc 0 T₂ := ⟨(ht'_ioc k).1.le, (ht'_ioc k).2.trans hT₁₂⟩
        exact mul_le_mul_of_nonneg_right
          ((abs_sub _ _).trans (by linarith only [hM _ hk2 (x' k - y), hM _ hk2 (x' k)]))
          (hJ.nonneg y)
      · refine Eventually.of_forall fun y ↦ ?_
        have h1 := (hcont₁ (t₀, x₀ - y) ⟨⟨hT₁.le, le_rfl⟩, trivial⟩).tendsto.comp
          (by simpa [sub_eq_add_neg] using hpt (-y))
        have h2 := (hcont₁ (t₀, x₀) ⟨⟨hT₁.le, le_rfl⟩, trivial⟩).tendsto.comp
          (by simpa using hpt 0)
        exact (h1.sub h2).mul_const (J y)
    have hreac_tend : Tendsto (fun k ↦ reactionExt f (u (t' k) (x' k))) atTop
        (𝓝 (reactionExt f (u t₀ x₀))) :=
      (continuous_reactionExt hf).continuousAt.tendsto.comp <|
        (hcont₁ (t₀, x₀) ⟨⟨hT₁.le, le_rfl⟩, trivial⟩).tendsto.comp (by simpa using hpt 0)
    have hlim : deriv (fun s ↦ φ s x₀) t₀ - (nonlocalInnerOp J r (φ t₀) x₀ + ε * I_sq) -
        nonlocalOuterOp J r (u t₀) x₀ - reactionExt f (u t₀ x₀) ≤ 0 :=
      le_of_tendsto (((hdt_tend.sub hin_tend).sub hout_tend).sub hreac_tend)
        (Eventually.of_forall hineq_k)
    have hεI : ε * I_sq ≤ η / 2 := by
      dsimp [ε]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hIsq_nn])]
      nlinarith only [hη, hIsq_nn]
    linarith only [hlim, hεI, hη]

private lemma isNonlocalViscositySupersol_mono_time_of_continuous {J f : ℝ → ℝ} {T₁ T₂ : ℝ}
    {v : ℝ → ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) (hf : ContinuousOn f (Set.Icc 0 1))
    (hT₁ : 0 < T₁) (hT₁₂ : T₁ ≤ T₂)
    (hcont : ContinuousOn (Function.uncurry v) (Set.Icc 0 T₂ ×ˢ Set.univ))
    (hv : IsNonlocalViscositySupersol J f T₂ v) :
    IsNonlocalViscositySupersol J f T₁ v := by
  rw [isNonlocalViscositySupersol_iff, isNonlocalViscositySupersolOn_iff_subsol_one_sub] at hv ⊢
  have hf' : ContinuousOn (fun s ↦ -f (1 - s)) (Set.Icc 0 1) :=
    (hf.comp (continuous_const.sub continuous_id).continuousOn
      fun s (hs : s ∈ Set.Icc 0 1) ↦ ⟨sub_nonneg.mpr hs.2, sub_le_self 1 hs.1⟩).neg
  have hcont' : ContinuousOn (Function.uncurry fun t x ↦ 1 - v t x) (Set.Icc 0 T₂ ×ˢ Set.univ) :=
    continuousOn_const.sub hcont
  exact isNonlocalViscositySubsol_iff.mp
    (isNonlocalViscositySubsol_mono_time_of_continuous hJ hf' hT₁ hT₁₂ hcont'
      (isNonlocalViscositySubsol_iff.mpr hv))

/-! ### Global Cauchy existence and uniqueness -/

/-- Global Cauchy existence on $[0, \infty) \times \mathbb{R}$: for any symmetric nonnegative Lévy
kernel $J$, reaction $f$ Lipschitz on $[0, 1]$ with $f(0) = f(1) = 0$, and continuous initial datum
$u_0 \colon \mathbb{R} \to [0, 1]$, there exists a global viscosity solution $u$ with initial datum
$u_0$. -/
theorem exists_isGlobalNonlocalViscositySol {J f u₀ : ℝ → ℝ} {Lf : ℝ≥0}
    (hJ : IsSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hu₀_cont : Continuous u₀) (hu₀_mem : ∀ x, u₀ x ∈ Set.Icc 0 1) :
    ∃ u : ℝ → ℝ → ℝ, IsGlobalNonlocalViscositySol J f u₀ u := by
  have hex : ∀ n : ℕ, ∃ u : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry u) (Set.Icc 0 ((n : ℝ) + 1) ×ˢ Set.univ) ∧
      (∀ t ∈ Set.Icc 0 ((n : ℝ) + 1), ∀ x, u t x ∈ Set.Icc 0 1) ∧
      (∀ x, u 0 x = u₀ x) ∧
      IsNonlocalViscositySubsol J f ((n : ℝ) + 1) u ∧
      IsNonlocalViscositySupersol J f ((n : ℝ) + 1) u := fun n ↦
    exists_nonlocalViscositySol_Icc hJ hLf hf0 hf1 (by positivity) hu₀_cont hu₀_mem
  choose uSeq hu_cont hu_mem hu_init hu_sub hu_sup using hex
  have hcompat : ∀ {m n : ℕ}, m ≤ n → ∀ t ∈ Set.Icc 0 ((m : ℝ) + 1), ∀ x,
      uSeq m t x = uSeq n t x := by
    intro m n hmn t ht x
    have hTm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hTmn : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    have hsub_n := isNonlocalViscositySubsol_mono_time_of_continuous hJ hLf.continuousOn
      hTm hTmn (hu_cont n) (hu_sub n)
    have hsup_n := isNonlocalViscositySupersol_mono_time_of_continuous hJ hLf.continuousOn
      hTm hTmn (hu_cont n) (hu_sup n)
    exact le_antisymm
      (nonlocal_viscosity_comparison hJ hLf hTm (hu_sub m) hsup_n
        (fun y ↦ by rw [hu_init m y, hu_init n y]) t ht x)
      (nonlocal_viscosity_comparison hJ hLf hTm hsub_n (hu_sup m)
        (fun y ↦ by rw [hu_init m y, hu_init n y]) t ht x)
  let u : ℝ → ℝ → ℝ := fun t x ↦ uSeq ⌊max t 0⌋₊ t x
  have hu_eq_on : ∀ (N : ℕ), ∀ t ∈ Set.Icc 0 ((N : ℝ) + 1), ∀ x, u t x = uSeq N t x := by
    intro N t ht x
    dsimp [u]; rw [max_eq_left ht.1]
    by_cases hle : ⌊t⌋₊ ≤ N
    · exact hcompat hle t ⟨ht.1, (Nat.lt_floor_add_one t).le⟩ x
    · push Not at hle
      have hge : (N : ℝ) + 1 ≤ t :=
        (by exact_mod_cast (hle : N + 1 ≤ ⌊t⌋₊) : (N : ℝ) + 1 ≤ (⌊t⌋₊ : ℝ)).trans
          (Nat.floor_le ht.1)
      have ht_eq : t = (N : ℝ) + 1 := le_antisymm ht.2 hge
      rw [ht_eq]
      have hfl : ⌊(N : ℝ) + 1⌋₊ = N + 1 := by
        rw [show (N : ℝ) + 1 = ((N + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
      rw [hfl]
      exact (hcompat (Nat.le_succ N) ((N : ℝ) + 1) ⟨by positivity, le_rfl⟩ x).symm
  refine ⟨u, isGlobalNonlocalViscositySol_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro ⟨t, x⟩ ⟨ht, _⟩
    let N : ℕ := ⌊t⌋₊ + 1
    have hlt : t < (N : ℝ) + 1 := by
      have := Nat.lt_floor_add_one t; dsimp [N]; push_cast; linarith
    have hopen : IsOpen (Set.Iio ((N : ℝ) + 1) ×ˢ (Set.univ : Set ℝ)) :=
      isOpen_Iio.prod isOpen_univ
    have hc_N : ContinuousWithinAt (Function.uncurry (uSeq N)) (Set.Ici 0 ×ˢ Set.univ) (t, x) :=
      (hu_cont N (t, x) ⟨⟨ht, hlt.le⟩, trivial⟩).mono_of_mem_nhdsWithin <|
        Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (hopen.mem_nhds ⟨hlt, trivial⟩)))
          fun ⟨_, _⟩ ⟨⟨hs0, _⟩, hs1, _⟩ ↦ ⟨⟨hs0, hs1.le⟩, trivial⟩
    refine hc_N.congr_of_eventuallyEq ?_ (hu_eq_on N t ⟨ht, hlt.le⟩ x)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hopen.mem_nhds ⟨hlt, trivial⟩)] with p hp1 hp2
    exact hu_eq_on N p.1 ⟨hp1.1, hp2.1.le⟩ p.2
  · intro T _
    let N : ℕ := ⌊T⌋₊
    have hTN : T ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one T).le
    refine ⟨1, fun t ht x ↦ ?_⟩
    rw [hu_eq_on N t ⟨ht.1, ht.2.trans hTN⟩ x]
    have hmem := hu_mem N t ⟨ht.1, ht.2.trans hTN⟩ x
    exact abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
  · exact fun x ↦ by rw [hu_eq_on 0 0 ⟨le_rfl, by norm_num⟩ x, hu_init 0 x]
  · intro T hT
    let N : ℕ := ⌊T⌋₊
    have hTN : T ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one T).le
    have heq : ∀ t ∈ Set.Icc 0 T, ∀ x, uSeq N t x = u t x := fun t ht x ↦
      (hu_eq_on N t ⟨ht.1, ht.2.trans hTN⟩ x).symm
    exact ⟨isNonlocalViscositySubsol_iff.mpr (isNonlocalViscositySubsolOn_congr subset_rfl heq
        (isNonlocalViscositySubsol_iff.mp (isNonlocalViscositySubsol_mono_time_of_continuous hJ
          hLf.continuousOn hT hTN (hu_cont N) (hu_sub N)))),
      isNonlocalViscositySupersol_iff.mpr (isNonlocalViscositySupersolOn_congr subset_rfl heq
        (isNonlocalViscositySupersol_iff.mp (isNonlocalViscositySupersol_mono_time_of_continuous hJ
          hLf.continuousOn hT hTN (hu_cont N) (hu_sup N))))⟩

/-- Global Cauchy existence and uniqueness on $[0, \infty) \times \mathbb{R}$: for any symmetric
nonnegative Lévy kernel $J$, reaction $f$ Lipschitz on $[0, 1]$ with $f(0) = f(1) = 0$, and
continuous initial datum $u_0 \colon \mathbb{R} \to [0, 1]$, there exists a global viscosity
solution $u$, and every global viscosity solution with initial datum $u_0$ agrees with $u$ on
$[0, \infty) \times \mathbb{R}$. -/
theorem existsUnique_isGlobalNonlocalViscositySol {J f u₀ : ℝ → ℝ} {Lf : ℝ≥0}
    (hJ : IsSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hu₀_cont : Continuous u₀) (hu₀_mem : ∀ x, u₀ x ∈ Set.Icc 0 1) :
    ∃ u : ℝ → ℝ → ℝ, IsGlobalNonlocalViscositySol J f u₀ u ∧
      ∀ v, IsGlobalNonlocalViscositySol J f u₀ v → ∀ t ≥ 0, ∀ x, v t x = u t x := by
  obtain ⟨u, hu⟩ := exists_isGlobalNonlocalViscositySol hJ hLf hf0 hf1 hu₀_cont hu₀_mem
  exact ⟨u, hu, fun v hv t ht x ↦ hv.unique hJ hLf hu t ht x⟩

/-! ### Exponential-Lipschitz comparison, spatial uniform continuity, and monostable growth -/

/-- Additive exponential-Lipschitz comparison for global viscosity solutions: if $u, v$ are global
viscosity solutions with $u_0(x) \le v_0(x) + \delta$ ($\delta \ge 0$), then
$u(t, x) \le v(t, x) + \delta e^{L_f t}$ for all $t \ge 0$ and $x \in \mathbb{R}$. -/
theorem IsGlobalNonlocalViscositySol.le_add_exp_mul {J f u₀ v₀ : ℝ → ℝ} {Lf : ℝ≥0}
    {u v : ℝ → ℝ → ℝ} {δ : ℝ}
    (hJ : IsSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1))
    (hu : IsGlobalNonlocalViscositySol J f u₀ u) (hv : IsGlobalNonlocalViscositySol J f v₀ v)
    (hδ : 0 ≤ δ) (hinit : ∀ x, u₀ x ≤ v₀ x + δ) :
    ∀ t ≥ 0, ∀ x, u t x ≤ v t x + δ * Real.exp ((Lf : ℝ) * t) := fun t ht x ↦ by
  obtain ⟨_, _, hu0, hu_visc⟩ := isGlobalNonlocalViscositySol_iff.mp hu
  obtain ⟨_, _, hv0, hv_visc⟩ := isGlobalNonlocalViscositySol_iff.mp hv
  have hT : 0 < t + 1 := by linarith
  simpa [mul_comm] using nonlocal_viscosity_comparison hJ hLf hT (hu_visc (t + 1) hT).1
    ((hv_visc (t + 1) hT).2.add_exp_mul hLf hδ)
    (fun y ↦ by rw [hu0 y, hv0 y]; simpa using hinit y) t ⟨ht, by linarith⟩ x

/-- Propagation of spatial uniform continuity: if $u$ is a global viscosity solution whose initial
datum $u_0$ is uniformly continuous on $\mathbb{R}$, then $u(t, \cdot)$ is uniformly continuous on
$\mathbb{R}$ for every $t \ge 0$. -/
theorem IsGlobalNonlocalViscositySol.uniformContinuous_x {J f u₀ : ℝ → ℝ} {Lf : ℝ≥0}
    {u : ℝ → ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1))
    (hu : IsGlobalNonlocalViscositySol J f u₀ u) (huc : UniformContinuous u₀) :
    ∀ t ≥ 0, UniformContinuous (u t) := fun t ht ↦ by
  rw [Metric.uniformContinuous_iff] at huc ⊢
  intro ε hε
  let δ₀ : ℝ := ε / (2 * Real.exp ((Lf : ℝ) * t))
  have hδ₀ : 0 < δ₀ := by positivity
  obtain ⟨δ, hδ, hstep⟩ := huc δ₀ hδ₀
  refine ⟨δ, hδ, fun x y hxy ↦ ?_⟩
  let h : ℝ := x - y
  have hh_lt : ∀ z, |u₀ (z + h) - u₀ z| < δ₀ := fun z ↦ by
    simpa [Real.dist_eq] using hstep (a := z + h) (b := z) (by
      rw [Real.dist_eq, add_sub_cancel_left]; simpa [Real.dist_eq, h] using hxy)
  have hup := (hu.translate_space h).le_add_exp_mul hJ hLf hu hδ₀.le
    (fun z ↦ by linarith [(abs_lt.mp (hh_lt z)).2]) t ht y
  have hlo := hu.le_add_exp_mul hJ hLf (hu.translate_space h) hδ₀.le
    (fun z ↦ by linarith [(abs_lt.mp (hh_lt z)).1]) t ht y
  have hmul : δ₀ * Real.exp ((Lf : ℝ) * t) = ε / 2 := by
    dsimp [δ₀]; field_simp [(Real.exp_pos _).ne']
  rw [show y + h = x by dsimp [h]; ring] at hup hlo
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Uniform finite-time upward growth from a constant lower bound under monostable reactions: if
$f$ is Lipschitz on $[0, 1]$ with $f(s) > 0$ on $(0, 1)$ and $L \in (0, 1)$, then there exist
$\tau > 0$ and $L' > L$ such that every global viscosity solution with $u_0 \ge L$ satisfies
$u(\tau, x) \ge L'$ for all $x \in \mathbb{R}$. -/
theorem IsGlobalNonlocalViscositySol.exists_const_growth_of_monostable
    {J f : ℝ → ℝ} {Lf : ℝ≥0} {L : ℝ}
    (hJ : IsSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1))
    (hf_pos : ∀ s ∈ Set.Ioo 0 1, 0 < f s) (hL : L ∈ Set.Ioo 0 1) :
    ∃ τ > 0, ∃ L' > L, ∀ (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      IsGlobalNonlocalViscositySol J f u₀ u → (∀ x, L ≤ u₀ x) → ∀ x, L' ≤ u τ x := by
  let L' : ℝ := (L + 1) / 2
  have hL'_gt : L < L' := by dsimp [L']; linarith [hL.2]
  have hL'_lt : L' < 1 := by dsimp [L']; linarith [hL.2]
  have hsub : Set.Icc L L' ⊆ Set.Icc 0 1 := fun s hs ↦ ⟨hL.1.le.trans hs.1, hs.2.trans hL'_lt.le⟩
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨L, ⟨le_rfl, hL'_gt.le⟩⟩
    (hLf.continuousOn.mono hsub)
  let m : ℝ := f s₀
  have hm_pos : 0 < m := hf_pos s₀ ⟨lt_of_lt_of_le hL.1 hs₀.1, lt_of_le_of_lt hs₀.2 hL'_lt⟩
  let τ : ℝ := (L' - L) / m
  have hτ_pos : 0 < τ := div_pos (by linarith) hm_pos
  refine ⟨τ, hτ_pos, L', hL'_gt, fun u₀ u hu hinit x ↦ ?_⟩
  let y : ℝ → ℝ → ℝ := fun t _ ↦ L + m * t
  have hy_sub : IsNonlocalViscositySubsol J f τ y := isNonlocalViscositySubsol_iff.mpr <|
    isNonlocalViscositySubsolOn_of_classical hJ subset_rfl
      ((continuous_const.add (continuous_const.mul continuous_fst)).continuousOn
        |>.upperSemicontinuousOn)
      ⟨|L| + m * τ, fun t ht _ ↦ (abs_add_le _ _).trans
        (add_le_add le_rfl (by rw [abs_of_nonneg (mul_nonneg hm_pos.le ht.1)]; nlinarith [ht.2]))⟩
      (fun _ _ ↦ aestronglyMeasurable_const)
      (fun t _ _ ↦ (((hasDerivAt_id t).const_mul m).const_add L).differentiableAt)
      (fun _ _ _ ↦ ⟨1, zero_lt_one, contDiffOn_const⟩) fun t _ ht ↦ by
        have hy_mem : y t x ∈ Set.Icc L L' := ⟨by dsimp [y]; nlinarith [ht.1.1.le], by
          have h1 := mul_le_mul_of_nonneg_left ht.1.2 hm_pos.le
          have h2 : m * τ = L' - L := by dsimp [τ]; field_simp [hm_pos.ne']
          dsimp [y]; linarith⟩
        have hmin_y : m ≤ f (y t x) := hmin hy_mem
        rw [show deriv (fun s ↦ y s x) t = m by simp [y], nonlocalPVOp_const,
          reactionExt_of_mem_Icc f (hsub hy_mem)]; linarith
  obtain ⟨_, _, hu0, hvisc⟩ := isGlobalNonlocalViscositySol_iff.mp hu
  have hle := nonlocal_viscosity_comparison hJ hLf hτ_pos hy_sub (hvisc τ hτ_pos).2
    (fun z ↦ by dsimp [y]; rw [hu0 z, mul_zero, add_zero]; exact hinit z) τ ⟨hτ_pos.le, le_rfl⟩ x
  rwa [show y τ x = L' by dsimp [y, τ]; field_simp [hm_pos.ne']; ring] at hle

end NonlocalPropagation
