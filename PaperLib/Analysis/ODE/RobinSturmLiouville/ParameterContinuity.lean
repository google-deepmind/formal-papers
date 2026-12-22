module

public import PaperLib.Analysis.ODE.RobinSturmLiouville.PrincipalEigenpair
public import PaperLib.Analysis.ODE.RobinSturmLiouville.Eigenpair

import PaperLib.Analysis.ODE.ParametricLinear
import PaperLib.Analysis.ODE.Sturm
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Trace Inequality and Parameter Continuity of Principal Robin Eigenpairs

This module establishes the 1D Sobolev/trace inequality and joint continuity of the canonical
principal Robin Sturm–Liouville eigenpair $(\lambda_0, \varphi_0)$ under simultaneous variations
of the coefficients $(p, r, w)$, Robin boundary parameters $(\kappa_a, \kappa_b)$, and interval
endpoints $(a, b)$, including uniform convergence of $(\varphi_0, \varphi_0')$.
All results hold under standard Lean axioms.

## Main declarations

* `ODE.sq_le_trace_integral`: quantitative 1D Sobolev/trace bound for `C^1([a, b])` functions.
* `ODE.tendsto_robinPrincipalEigenvalue`, `ODE.continuousOn_robinPrincipalEigenvalue_prod`,
  `ODE.tendsto_robinPrincipalEigenfun_uniform`, `ODE.tendstoUniformlyOn_robinPrincipalEigenfun`:
  joint continuity of the principal eigenvalue and uniform convergence of the normalized positive
  principal eigenfunction and its derivative.

## References

* Justin Gwee, Mihail Zervos, *A Risk-Sensitive Ergodic Singular Stochastic Control Problem*,
  arXiv:2509.09835 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff Matrix.Norms.Operator Topology

namespace ODE

/-! ### 1. One-Dimensional Sobolev/Trace Inequality and Uniform Convergence Helpers -/

section TraceAndHelpers

private lemma integral_nonneg_subinterval_le {a b c d : ℝ} {g : ℝ → ℝ}
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c ≤ d)
    (hg : ContinuousOn g (Icc a b)) (hg_nn : ∀ t ∈ Icc a b, 0 ≤ g t) :
    (∫ t in c..d, g t) ≤ ∫ t in a..b, g t := by
  have hi : ∀ {u v}, a ≤ u → u ≤ v → v ≤ b → IntervalIntegrable g volume u v := fun hau huv hvb ↦
    (hg.mono (Icc_subset_Icc hau hvb)).intervalIntegrable_of_Icc (μ := volume) huv
  have h1 := intervalIntegral.integral_nonneg (μ := volume) hc.1 fun t ht ↦
    hg_nn t ⟨ht.1, ht.2.trans (hcd.trans hd.2)⟩
  have h3 := intervalIntegral.integral_nonneg (μ := volume) hd.2 fun t ht ↦
    hg_nn t ⟨(hc.1.trans hcd).trans ht.1, ht.2⟩
  have hs : (∫ t in a..c, g t) + (∫ t in c..d, g t) + ∫ t in d..b, g t = ∫ t in a..b, g t := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hi le_rfl hc.1 (hcd.trans hd.2))
        (hi hc.1 hcd hd.2),
      intervalIntegral.integral_add_adjacent_intervals
        (hi le_rfl (hc.1.trans hcd) hd.2) (hi (hc.1.trans hcd) hd.2 le_rfl)]
  linarith only [h1, h3, hs]

/-- **One-dimensional Sobolev/trace inequality.** For `a < b`, `u ∈ C^1([a, b])`, `η > 0`, and
`x ∈ [a, b]`,
`u(x)^2 ≤ ((b - a)⁻¹ + η⁻¹) * ∫ t in a..b, u(t)^2 + η * ∫ t in a..b, u'(t)^2`. -/
theorem sq_le_trace_integral {u : ℝ → ℝ} {a b η : ℝ} (hab : a < b)
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (hη : 0 < η) {x : ℝ} (hx : x ∈ Icc a b) :
    u x ^ 2 ≤ ((b - a)⁻¹ + η⁻¹) * (∫ t in a..b, u t ^ 2) +
      η * ∫ t in a..b, derivWithin u (Icc a b) t ^ 2 := by
  have hc1 := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).1 hu
  have hsq : ContinuousOn (fun t ↦ u t ^ 2) (Icc a b) := hu.continuousOn.pow 2
  have hdu : ContinuousOn (fun t ↦ derivWithin u (Icc a b) t ^ 2) (Icc a b) := hc1.2.pow 2
  have hpr : ContinuousOn (fun t ↦ 2 * u t * derivWithin u (Icc a b) t) (Icc a b) :=
    (continuousOn_const.mul hu.continuousOn).mul hc1.2
  have hC : (∫ t in a..b, |2 * u t * derivWithin u (Icc a b) t|) ≤
      η⁻¹ * (∫ t in a..b, u t ^ 2) + η * ∫ t in a..b, derivWithin u (Icc a b) t ^ 2 := by
    have hpt : ∀ t ∈ Icc a b, |2 * u t * derivWithin u (Icc a b) t| ≤
        η⁻¹ * u t ^ 2 + η * derivWithin u (Icc a b) t ^ 2 := fun t _ ↦ by
      have h1 : 0 ≤ η⁻¹ * (|u t| - η * |derivWithin u (Icc a b) t|) ^ 2 := by positivity
      have h2 : η⁻¹ * (|u t| - η * |derivWithin u (Icc a b) t|) ^ 2 =
          η⁻¹ * u t ^ 2 + η * derivWithin u (Icc a b) t ^ 2 -
            2 * |u t| * |derivWithin u (Icc a b) t| := by
        rw [← sq_abs (u t), ← sq_abs (derivWithin u (Icc a b) t)]; field_simp [hη.ne']; ring
      rw [abs_mul, abs_mul, abs_of_pos two_pos] at *; linarith only [h1, h2]
    have hm := intervalIntegral.integral_mono_on hab.le
      ((continuous_abs.comp_continuousOn hpr).intervalIntegrable_of_Icc (μ := volume) hab.le)
      (((continuousOn_const.mul hsq).add
        (continuousOn_const.mul hdu)).intervalIntegrable_of_Icc (μ := volume) hab.le) hpt
    dsimp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply] at hm
    rwa [intervalIntegral.integral_add
        ((hsq.intervalIntegrable_of_Icc (μ := volume) hab.le).const_mul η⁻¹)
        ((hdu.intervalIntegrable_of_Icc (μ := volume) hab.le).const_mul η),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
  set C : ℝ := η⁻¹ * (∫ t in a..b, u t ^ 2) + η * ∫ t in a..b, derivWithin u (Icc a b) t ^ 2
  have hftc : ∀ {c d : ℝ}, c ∈ Icc a b → d ∈ Icc a b → c ≤ d →
      u d ^ 2 - u c ^ 2 = ∫ t in c..d, 2 * u t * derivWithin u (Icc a b) t := fun hc hd hcd ↦ by
    refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f := fun t ↦ u t ^ 2) hcd
      (fun t ht ↦ (hsq t ⟨hc.1.trans ht.1, ht.2.trans hd.2⟩).mono (Icc_subset_Icc hc.1 hd.2))
      (fun t ht ↦ ?_)
      ((hpr.mono (Icc_subset_Icc hc.1 hd.2)).intervalIntegrable_of_Icc hcd)).symm
    have hd_t : HasDerivAt u (derivWithin u (Icc a b) t) t :=
      (hc1.1 t ⟨hc.1.trans ht.1.le, ht.2.le.trans hd.2⟩).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds (hc.1.trans_lt ht.1) (ht.2.trans_le hd.2))
    simpa only [Pi.pow_def, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat] using
      (hd_t.pow 2).hasDerivWithinAt
  have hxy : ∀ y ∈ Icc a b, u x ^ 2 - C ≤ u y ^ 2 := fun y hy ↦ by
    have hda : |u x ^ 2 - u y ^ 2| ≤ ∫ t in a..b, |2 * u t * derivWithin u (Icc a b) t| := by
      rcases le_total y x with hyx | hxy
      · rw [hftc hy hx hyx]
        exact (intervalIntegral.abs_integral_le_integral_abs (μ := volume) hyx).trans
          (integral_nonneg_subinterval_le hy hx hyx
            (continuous_abs.comp_continuousOn hpr) fun _ _ ↦ abs_nonneg _)
      · rw [← abs_neg, neg_sub, hftc hx hy hxy]
        exact (intervalIntegral.abs_integral_le_integral_abs (μ := volume) hxy).trans
          (integral_nonneg_subinterval_le hx hy hxy
            (continuous_abs.comp_continuousOn hpr) fun _ _ ↦ abs_nonneg _)
    linarith only [(abs_le.1 (hda.trans hC)).2]
  have hint := intervalIntegral.integral_mono_on hab.le (intervalIntegrable_const (μ := volume))
    (hsq.intervalIntegrable_of_Icc (μ := volume) hab.le) hxy
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  have hba : 0 < b - a := sub_pos.2 hab
  have hdiv := mul_le_mul_of_nonneg_left hint (inv_nonneg.2 hba.le)
  rw [← mul_assoc, inv_mul_cancel₀ hba.ne', one_mul] at hdiv
  dsimp only [C] at hdiv; linarith only [hdiv]

private lemma abs_integral_le_of_le_on_Icc {A B u v C : ℝ} {g : ℝ → ℝ}
    (hu : u ∈ Icc A B) (hv : v ∈ Icc A B) (hbound : ∀ x ∈ Icc A B, |g x| ≤ C) :
    |∫ x in u..v, g x| ≤ C * |v - u| := by
  simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const (f := g)
    fun x hx ↦ hbound x (uIcc_subset_Icc hu hv (uIoc_subset_uIcc hx))

private lemma exists_bound_abs_on_Icc {A B : ℝ} (hAB : A ≤ B) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc A B)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc A B, |g x| ≤ M :=
  let ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn ⟨A, left_mem_Icc.2 hAB⟩
    (continuous_abs.comp_continuousOn hg)
  ⟨|g x₀|, abs_nonneg _, fun _ hx ↦ hx₀ hx⟩

private lemma tendstoUniformlyOn_Icc_of_continuousOn {X β : Type*}
    [TopologicalSpace X] [MetricSpace β]
    {U : Set X} {q₀ : X} (hq₀ : q₀ ∈ U) {A B : ℝ} {f : X → ℝ → β}
    (hf : ContinuousOn (fun q : X × ℝ ↦ f q.1 q.2) (U ×ˢ Icc A B)) :
    TendstoUniformlyOn f (f q₀) (𝓝[U] q₀) (Icc A B) := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  have hcov : ∀ x : Icc A B, ∃ V ∈ 𝓝[U] q₀, ∃ δ > 0,
      ∀ q ∈ V, ∀ y ∈ Icc A B, |y - x.val| < δ → dist (f q₀ x.val) (f q y) < ε / 2 := fun x ↦ by
    have hc := (hf (q₀, x.val) ⟨hq₀, x.property⟩).tendsto; rw [nhdsWithin_prod_eq] at hc
    rcases Filter.mem_prod_iff.1 (hc (Metric.ball_mem_nhds (f q₀ x.val) (half_pos hε))) with
      ⟨V, hV, W, hW, hVW⟩
    rcases Metric.mem_nhdsWithin_iff.1 hW with ⟨δ, hδ, hb⟩
    exact ⟨V, hV, δ, hδ, fun q hq y hy hyx ↦ by
      have hmem : (q, y) ∈ V ×ˢ W := ⟨hq, hb ⟨by simpa [Real.dist_eq] using hyx, hy⟩⟩
      have hball : f q y ∈ Metric.ball (f q₀ x.val) (ε / 2) := hVW hmem
      rw [dist_comm]; exact Metric.mem_ball.1 hball⟩
  choose V hV δ hδ hbd using hcov
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover
    (fun x : Icc A B ↦ Metric.ball x.val (δ x)) (fun _ ↦ Metric.isOpen_ball)
    fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, Metric.mem_ball_self (hδ ⟨y, hy⟩)⟩
  refine Filter.eventually_of_mem ((Filter.biInter_mem t.finite_toSet).2 fun x _ ↦ hV x)
    fun q hq y hy ↦ ?_
  rcases mem_iUnion₂.1 (ht hy) with ⟨x, hxt, hxb⟩
  have hyx : |y - x.val| < δ x := by simpa [Real.dist_eq] using hxb
  exact (dist_triangle_left (f q₀ y) (f q y) (f q₀ x.val)).trans_lt (by
    linarith only [hbd x q ((mem_iInter₂.1 hq) x hxt) y hy hyx,
      hbd x q₀ (mem_of_mem_nhdsWithin hq₀ (hV x)) y hy hyx])

private lemma tendstoUniformlyOn_comp_tendsto {P Q β : Type*} [PseudoMetricSpace β]
    {F : Filter P} {G : Filter Q} {s : Set ℝ} {φ : P → Q} (hφ : Tendsto φ F G)
    {f : Q → ℝ → β} {f₀ : ℝ → β} (hf : TendstoUniformlyOn f f₀ G s) :
    TendstoUniformlyOn (fun p x ↦ f (φ p) x) f₀ F s :=
  Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦
    hφ.eventually ((Metric.tendstoUniformlyOn_iff.1 hf) ε hε)

private lemma tendsto_integral_of_tendstoUniformlyOn_moving {P : Type*} {F : Filter P}
    {A B a₀ b₀ : ℝ} (hAB : A ≤ B) {a b : P → ℝ} {f : P → ℝ → ℝ} {f₀ : ℝ → ℝ}
    (ha : Tendsto a F (𝓝 a₀)) (hb : Tendsto b F (𝓝 b₀))
    (ha₀ : a₀ ∈ Icc A B) (hb₀ : b₀ ∈ Icc A B)
    (hsub : ∀ᶠ q in F, a q ∈ Icc A B ∧ b q ∈ Icc A B)
    (hf₀ : ContinuousOn f₀ (Icc A B))
    (hf_ev : ∀ᶠ q in F, ContinuousOn (f q) (uIcc (a q) (b q)))
    (hf_unif : ∀ ε > 0, ∀ᶠ q in F, ∀ x ∈ uIcc (a q) (b q), |f q x - f₀ x| < ε) :
    Tendsto (fun q ↦ ∫ x in a q..b q, f q x) F (𝓝 (∫ x in a₀..b₀, f₀ x)) := by
  obtain ⟨M, hM_nn, hM⟩ := exists_bound_abs_on_Icc hAB hf₀
  rw [Metric.tendsto_nhds]; intro ε hε
  have hδ : 0 < ε / (3 * (M + 1)) := by positivity
  have hL : 0 < ε / (3 * (B - A + 1)) := by have := sub_nonneg.2 hAB; positivity
  have hedge : ∀ {u v : ℝ}, u ∈ Icc A B → v ∈ Icc A B →
      |u - v| < ε / (3 * (M + 1)) → |∫ x in u..v, f₀ x| < ε / 3 := fun {u v} hu hv hduv ↦ by
    have hm1 : 0 < M + 1 := by linarith only [hM_nn]
    rw [abs_sub_comm] at hduv
    calc |∫ x in u..v, f₀ x| ≤ M * |v - u| := abs_integral_le_of_le_on_Icc hu hv hM
      _ ≤ (M + 1) * |v - u| := mul_le_mul_of_nonneg_right (by linarith only) (abs_nonneg _)
      _ < (M + 1) * (ε / (3 * (M + 1))) := mul_lt_mul_of_pos_left hduv hm1
      _ = ε / 3 := by field_simp [hm1.ne']
  filter_upwards [hsub, hf_ev,
    (Metric.tendsto_nhds.1 ha _ hδ).mono fun _ h ↦ by simpa [Real.dist_eq] using h,
    (Metric.tendsto_nhds.1 hb _ hδ).mono fun _ h ↦ by simpa [Real.dist_eq] using h,
    hf_unif _ hL] with q ⟨haq, hbq⟩ hfq hda hdb hdf
  have h1 : (∫ x in a q..b q, f q x) - (∫ x in a q..b q, f₀ x) = ∫ x in a q..b q, f q x - f₀ x :=
    (intervalIntegral.integral_sub (μ := volume) hfq.intervalIntegrable
      ((hf₀.mono (uIcc_subset_Icc haq hbq)).intervalIntegrable)).symm
  have h2 : (∫ x in a q..b q, f₀ x) - (∫ x in a₀..b₀, f₀ x) =
      (∫ x in a q..a₀, f₀ x) + ∫ x in b₀..b q, f₀ x := by
    have hi : ∀ {u v}, u ∈ Icc A B → v ∈ Icc A B → IntervalIntegrable f₀ volume u v :=
      fun hu hv ↦ (hf₀.mono (uIcc_subset_Icc hu hv)).intervalIntegrable (μ := volume)
    linarith only [intervalIntegral.integral_add_adjacent_intervals (hi haq ha₀) (hi ha₀ hb₀),
      intervalIntegral.integral_add_adjacent_intervals
        ((hi haq ha₀).trans (hi ha₀ hb₀)) (hi hb₀ hbq)]
  have hb1 : |∫ x in a q..b q, f q x - f₀ x| ≤ ε / 3 := by
    have hbd := abs_integral_le_of_le_on_Icc (A := min (a q) (b q)) (B := max (a q) (b q))
      left_mem_uIcc right_mem_uIcc fun x hx ↦ (hdf x hx).le
    have hba : |b q - a q| ≤ B - A + 1 :=
      abs_le.2 ⟨by linarith only [haq.2, hbq.1], by linarith only [haq.1, hbq.2]⟩
    have hBA : 0 < B - A + 1 := by linarith only [hAB]
    exact hbd.trans ((mul_le_mul_of_nonneg_left hba hL.le).trans_eq (by field_simp [hBA.ne']))
  have hb2 := hedge haq ha₀ hda
  have hb3 := by rw [abs_sub_comm] at hdb; exact hedge hb₀ hbq hdb
  rw [Real.dist_eq, show (∫ x in a q..b q, f q x) - (∫ x in a₀..b₀, f₀ x) =
    (∫ x in a q..b q, f q x - f₀ x) + (∫ x in a q..a₀, f₀ x) + ∫ x in b₀..b q, f₀ x by
    linarith only [h1, h2]]
  linarith only [hb1, hb2, hb3,
    abs_add_le (∫ x in a q..b q, f q x - f₀ x) (∫ x in a q..a₀, f₀ x),
    abs_add_le ((∫ x in a q..b q, f q x - f₀ x) + ∫ x in a q..a₀, f₀ x) (∫ x in b₀..b q, f₀ x)]

private lemma tendsto_integral_of_tendstoUniformlyOn {P : Type*} {F : Filter P}
    {A B a₀ b₀ : ℝ} (hAB : A ≤ B) {a b : P → ℝ} {f : P → ℝ → ℝ} {f₀ : ℝ → ℝ}
    (ha : Tendsto a F (𝓝 a₀)) (hb : Tendsto b F (𝓝 b₀))
    (ha₀ : a₀ ∈ Icc A B) (hb₀ : b₀ ∈ Icc A B)
    (hsub : ∀ᶠ q in F, a q ∈ Icc A B ∧ b q ∈ Icc A B)
    (hf₀ : ContinuousOn f₀ (Icc A B))
    (hf_ev : ∀ᶠ q in F, ContinuousOn (f q) (Icc A B))
    (hf_unif : TendstoUniformlyOn f f₀ F (Icc A B)) :
    Tendsto (fun q ↦ ∫ x in a q..b q, f q x) F (𝓝 (∫ x in a₀..b₀, f₀ x)) :=
  tendsto_integral_of_tendstoUniformlyOn_moving hAB ha hb ha₀ hb₀ hsub hf₀
    (hsub.and hf_ev |>.mono fun _ ⟨⟨haq, hbq⟩, hfq⟩ ↦ hfq.mono (uIcc_subset_Icc haq hbq))
    fun ε hε ↦ (hsub.and ((Metric.tendstoUniformlyOn_iff.1 hf_unif) ε hε)).mono
      fun _ ⟨⟨haq, hbq⟩, hq⟩ x hx ↦ by
        have := hq x (uIcc_subset_Icc haq hbq hx); rwa [Real.dist_eq, abs_sub_comm] at this

private lemma tendstoUniformlyOn_mul_bounded {P : Type*} {F : Filter P}
    {s : Set ℝ} {f g : P → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ} {M₁ M₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hf_bd : ∀ x ∈ s, |f₀ x| ≤ M₁) (hg_bd : ∀ x ∈ s, |g₀ x| ≤ M₂)
    (hf : TendstoUniformlyOn f f₀ F s) (hg : TendstoUniformlyOn g g₀ F s) :
    TendstoUniformlyOn (fun q x ↦ f q x * g q x) (fun x ↦ f₀ x * g₀ x) F s := by
  rw [Metric.tendstoUniformlyOn_iff] at hf hg ⊢; intro ε hε
  have hm1 : 0 < M₁ + 1 := by linarith only [hM₁]
  have hm2 : 0 < M₂ + 1 := by linarith only [hM₂]
  filter_upwards [hf _ (by positivity : 0 < ε / (2 * (M₂ + 1))),
    hg _ (lt_min one_pos (by positivity : 0 < ε / (2 * (M₁ + 1))))] with q hfq hgq x hx
  have hdf : |f q x - f₀ x| < ε / (2 * (M₂ + 1)) := by
    have := hfq x hx; rwa [Real.dist_eq, abs_sub_comm] at this
  have hdg : |g q x - g₀ x| < min 1 (ε / (2 * (M₁ + 1))) := by
    have := hgq x hx; rwa [Real.dist_eq, abs_sub_comm] at this
  have hgx : |g q x| ≤ M₂ + 1 := by
    have := abs_add_le (g₀ x) (g q x - g₀ x); rw [add_sub_cancel] at this
    linarith only [this, hg_bd x hx, hdg.trans_le (min_le_left _ _)]
  have ht1 : |(f q x - f₀ x) * g q x| < ε / 2 := by
    rw [abs_mul]
    exact ((mul_le_mul_of_nonneg_left hgx (abs_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right hdf hm2)).trans_eq (by field_simp [hm2.ne'])
  have ht2 : |f₀ x * (g q x - g₀ x)| < ε / 2 := by
    rw [abs_mul]
    exact ((mul_le_mul_of_nonneg_right ((hf_bd x hx).trans (by linarith only))
      (abs_nonneg _)).trans_lt (mul_lt_mul_of_pos_left
        (hdg.trans_le (min_le_right _ _)) hm1)).trans_eq (by field_simp [hm1.ne'])
  rw [Real.dist_eq, abs_sub_comm, show f q x * g q x - f₀ x * g₀ x =
      (f q x - f₀ x) * g q x + f₀ x * (g q x - g₀ x) by ring]
  exact (abs_add_le _ _).trans_lt (by linarith only [ht1, ht2])

private lemma tendstoUniformlyOn_mul_right {P : Type*} {F : Filter P}
    {A B : ℝ} (hAB : A ≤ B) {f : P → ℝ → ℝ} {f₀ g : ℝ → ℝ}
    (hf_cont : ContinuousOn f₀ (Icc A B)) (hg : ContinuousOn g (Icc A B))
    (hf : TendstoUniformlyOn f f₀ F (Icc A B)) :
    TendstoUniformlyOn (fun q x ↦ f q x * g x) (fun x ↦ f₀ x * g x) F (Icc A B) :=
  let ⟨_, hM₁, hf_bd⟩ := exists_bound_abs_on_Icc hAB hf_cont
  let ⟨_, hM₂, hg_bd⟩ := exists_bound_abs_on_Icc hAB hg
  tendstoUniformlyOn_mul_bounded hM₁ hM₂ hf_bd hg_bd hf
    (Metric.tendstoUniformlyOn_iff.2 fun _ hε ↦ Eventually.of_forall fun _ _ _ ↦ by
      simpa only [dist_self] using hε)

private lemma tendstoUniformlyOn_const_mul {P : Type*} {F : Filter P}
    {s : Set ℝ} {c : P → ℝ} {c₀ : ℝ} {g : P → ℝ → ℝ} {g₀ : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hg_bd : ∀ x ∈ s, |g₀ x| ≤ M)
    (hc : Tendsto c F (𝓝 c₀)) (hg : TendstoUniformlyOn g g₀ F s) :
    TendstoUniformlyOn (fun q x ↦ c q * g q x) (fun x ↦ c₀ * g₀ x) F s :=
  tendstoUniformlyOn_mul_bounded (abs_nonneg c₀) hM (fun _ _ ↦ le_rfl) hg_bd
    (hc.tendstoUniformlyOn_const s) hg

private lemma tendstoUniformlyOn_inv {P : Type*} {F : Filter P}
    {s : Set ℝ} {p : P → ℝ → ℝ} {p₀ : ℝ → ℝ} {pmin : ℝ}
    (hpmin : 0 < pmin) (hp₀ : ∀ x ∈ s, pmin ≤ p₀ x)
    (hp : TendstoUniformlyOn p p₀ F s) :
    TendstoUniformlyOn (fun q x ↦ (p q x)⁻¹) (fun x ↦ (p₀ x)⁻¹) F s := by
  rw [Metric.tendstoUniformlyOn_iff] at hp ⊢; intro ε hε
  filter_upwards [hp _ (lt_min (half_pos hpmin) (by positivity : 0 < ε * pmin ^ 2 / 2))] with
    q hq x hx
  have hdx : |p₀ x - p q x| < min (pmin / 2) (ε * pmin ^ 2 / 2) := by
    simpa [Real.dist_eq] using hq x hx
  have hp₀x := hp₀ x hx
  have hpqx : pmin / 2 < p q x := by
    linarith only [hp₀x, (abs_lt.1 (hdx.trans_le (min_le_left _ _))).2]
  have hdiff : (p₀ x)⁻¹ - (p q x)⁻¹ = (p q x - p₀ x) / (p₀ x * p q x) := by
    field_simp [(hpmin.trans_le hp₀x).ne', ((half_pos hpmin).trans hpqx).ne']
  rw [Real.dist_eq, hdiff, abs_div, abs_sub_comm, abs_mul,
    abs_of_pos (hpmin.trans_le hp₀x), abs_of_pos ((half_pos hpmin).trans hpqx)]
  have hdenom : pmin ^ 2 / 2 < p₀ x * p q x := by nlinarith only [hpmin, hp₀x, hpqx]
  exact ((div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hdenom.le).trans_lt
    (div_lt_div_of_pos_right (hdx.trans_le (min_le_right _ _)) (by positivity))).trans_eq
    (by field_simp [hpmin.ne'])

private lemma integral_mul_sub_le_const {a b C B : ℝ} {g₁ g₂ ψ : ℝ → ℝ} (hab : a ≤ b)
    (hg₁ : ContinuousOn g₁ (Icc a b)) (hg₂ : ContinuousOn g₂ (Icc a b))
    (hψ : ContinuousOn ψ (Icc a b)) (hψ_nn : ∀ x ∈ Icc a b, 0 ≤ ψ x)
    (hdiff : ∀ x ∈ Icc a b, g₁ x - g₂ x ≤ C) (hC : 0 ≤ C) (hB : ∫ x in a..b, ψ x ≤ B) :
    (∫ x in a..b, g₁ x * ψ x) - (∫ x in a..b, g₂ x * ψ x) ≤ C * B := by
  rw [← intervalIntegral.integral_sub (μ := volume) (f := fun x ↦ g₁ x * ψ x)
    (g := fun x ↦ g₂ x * ψ x) ((hg₁.mul hψ).intervalIntegrable_of_Icc (μ := volume) hab)
    ((hg₂.mul hψ).intervalIntegrable_of_Icc (μ := volume) hab)]
  have hm := intervalIntegral.integral_mono_on hab
    (((hg₁.mul hψ).sub (hg₂.mul hψ)).intervalIntegrable_of_Icc (μ := volume) hab)
    ((continuousOn_const.mul hψ).intervalIntegrable_of_Icc (μ := volume) hab) fun x hx ↦ by
      dsimp only [Pi.sub_apply, Pi.mul_apply]
      linarith only [mul_le_mul_of_nonneg_right (hdiff x hx) (hψ_nn x hx)]
  dsimp only [Pi.sub_apply, Pi.mul_apply] at hm
  rw [intervalIntegral.integral_const_mul] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left hB hC)

private lemma tendstoUniformlyOn_prodMk {P β γ : Type*} {F : Filter P}
    [PseudoMetricSpace β] [PseudoMetricSpace γ] {s : Set ℝ}
    {f : P → ℝ → β} {f₀ : ℝ → β} {g : P → ℝ → γ} {g₀ : ℝ → γ}
    (hf : TendstoUniformlyOn f f₀ F s) (hg : TendstoUniformlyOn g g₀ F s) :
    TendstoUniformlyOn (fun q x ↦ (f q x, g q x)) (fun x ↦ (f₀ x, g₀ x)) F s := by
  rw [Metric.tendstoUniformlyOn_iff] at hf hg ⊢
  exact fun ε hε ↦ (hf ε hε).and (hg ε hε) |>.mono fun q ⟨hq1, hq2⟩ x hx ↦
    Prod.dist_eq.trans_lt (max_lt (hq1 x hx) (hq2 x hx))

private lemma tendstoUniformlyOn_slope_of_hasDerivAt_continuousOn {a b θ₀ : ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hθ₀ : θ₀ ∈ U) {f df : ℝ → ℝ → ℝ}
    (hderiv : ∀ θ ∈ U, ∀ x ∈ Icc a b, HasDerivAt (fun t ↦ f t x) (df θ x) θ)
    (hdf_cont : ContinuousOn (fun q : ℝ × ℝ ↦ df q.1 q.2) (U ×ˢ Icc a b)) :
    TendstoUniformlyOn (fun θ x ↦ (f θ x - f θ₀ x) / (θ - θ₀)) (df θ₀) (𝓝[≠] θ₀) (Icc a b) := by
  have hdf_unif := tendstoUniformlyOn_Icc_of_continuousOn hθ₀ hdf_cont
  rw [nhdsWithin_eq_nhds.2 (hU.mem_nhds hθ₀), Metric.tendstoUniformlyOn_iff] at hdf_unif
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, hUb⟩ := Metric.isOpen_iff.1 hU θ₀ hθ₀
  obtain ⟨δ₂, hδ₂, hunif⟩ := Metric.mem_nhds_iff.1 (hdf_unif ε hε)
  refine Metric.mem_nhdsWithin_iff.2 ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun θ ⟨hθm, hθne⟩ x hx ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hθm
  have hud : ∀ t ∈ uIcc θ₀ θ, |t - θ₀| < min δ₁ δ₂ := fun t ht ↦ by
    rcases le_total θ₀ θ with h | h <;> simp only [uIcc_of_le, uIcc_of_ge, h] at ht
    · exact abs_lt.2
        ⟨by linarith only [ht.1, lt_min hδ₁ hδ₂], by linarith only [ht.2, (abs_lt.1 hθm).2]⟩
    · exact abs_lt.2
        ⟨by linarith only [ht.1, (abs_lt.1 hθm).1], by linarith only [ht.2, lt_min hδ₁ hδ₂]⟩
  have huU : ∀ t ∈ uIcc θ₀ θ, t ∈ U := fun t ht ↦
    hUb (by rw [Metric.mem_ball, Real.dist_eq]; exact (hud t ht).trans_le (min_le_left _ _))
  have hc : ContinuousOn (fun t ↦ f t x) (uIcc θ₀ θ) :=
    fun t ht ↦ (hderiv t (huU t ht) x hx).continuousAt.continuousWithinAt
  have hmvt : ∃ c ∈ uIcc θ₀ θ, df c x = (f θ x - f θ₀ x) / (θ - θ₀) := by
    rcases lt_or_gt_of_ne (ne_comm.1 hθne) with hlt | hgt
    · obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope (fun t ↦ f t x) (fun t ↦ df t x) hlt
        (by rwa [uIcc_of_le hlt.le] at hc)
        fun t ht ↦ hderiv t (huU t (Icc_subset_uIcc (Ioo_subset_Icc_self ht))) x hx
      exact ⟨c, Icc_subset_uIcc (Ioo_subset_Icc_self hc1), hc2⟩
    · obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope (fun t ↦ f t x) (fun t ↦ df t x) hgt
        (by rwa [uIcc_of_ge hgt.le] at hc)
        fun t ht ↦ hderiv t (huU t ((uIcc_of_ge hgt.le).symm ▸ Ioo_subset_Icc_self ht)) x hx
      exact ⟨c, (uIcc_of_ge hgt.le).symm ▸ Ioo_subset_Icc_self hc1,
        by rw [hc2, ← neg_sub (f θ x), ← neg_sub θ θ₀, neg_div_neg_eq]⟩
  rcases hmvt with ⟨c, hcm, hce⟩; rw [← hce]
  exact hunif (by
    rw [Metric.mem_ball, Real.dist_eq]; exact (hud c hcm).trans_le (min_le_right _ _)) x hx

private lemma tendstoUniformlyOn_of_hasDerivAt_continuousOn {a b θ₀ : ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hθ₀ : θ₀ ∈ U) {f df : ℝ → ℝ → ℝ}
    (hderiv : ∀ θ ∈ U, ∀ x ∈ Icc a b, HasDerivAt (fun t ↦ f t x) (df θ x) θ)
    (hdf_cont : ContinuousOn (fun q : ℝ × ℝ ↦ df q.1 q.2) (U ×ˢ Icc a b)) :
    TendstoUniformlyOn f (f θ₀) (𝓝 θ₀) (Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  by_cases hab : a ≤ b
  · obtain ⟨M, hM_nn, hM⟩ := exists_bound_abs_on_Icc hab
      (hdf_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨hθ₀, hx⟩)
    obtain ⟨δ₁, hδ₁, h1_ball⟩ := Metric.mem_nhdsWithin_iff.1 ((Metric.tendstoUniformlyOn_iff.1
      (tendstoUniformlyOn_slope_of_hasDerivAt_continuousOn hU hθ₀ hderiv hdf_cont)) 1 one_pos)
    refine Metric.eventually_nhds_iff.2 ⟨min δ₁ (ε / (M + 1)),
      lt_min hδ₁ (by positivity), fun θ hθ x hx ↦ ?_⟩
    rcases eq_or_ne θ θ₀ with rfl | hne
    · simpa [dist_self] using hε
    · have hslope := h1_ball ⟨lt_of_lt_of_le hθ (min_le_left _ _), hne⟩ x hx
      rw [Real.dist_eq, abs_sub_comm] at hslope
      have hbd : |(f θ x - f θ₀ x) / (θ - θ₀)| ≤ M + 1 := by
        have := abs_add_le (df θ₀ x) ((f θ x - f θ₀ x) / (θ - θ₀) - df θ₀ x)
        rw [add_sub_cancel] at this
        have hMx := hM x hx; dsimp only [Function.comp_apply, id_eq] at hMx
        linarith only [this, hMx, hslope]
      have hd_lt : |θ - θ₀| < ε / (M + 1) := by
        simpa [Real.dist_eq] using lt_of_lt_of_le hθ (min_le_right _ _)
      rw [Real.dist_eq, abs_sub_comm, show f θ x - f θ₀ x =
          ((f θ x - f θ₀ x) / (θ - θ₀)) * (θ - θ₀) by field_simp [sub_ne_zero.2 hne], abs_mul]
      exact ((mul_le_mul_of_nonneg_right hbd (abs_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left hd_lt (by positivity))).trans_eq
        (by field_simp [(by positivity : 0 < M + 1).ne'])
  · exact Eventually.of_forall fun θ x hx ↦ absurd (hx.1.trans hx.2) hab

end TraceAndHelpers

/-! ### 2. Joint Continuity of the Principal Eigenpair -/

section Continuity

private lemma eventually_uniform_pos_on_Icc {P : Type*} {F : Filter P}
    {A B : ℝ} (hAB : A ≤ B) {f : P → ℝ → ℝ} {f₀ : ℝ → ℝ}
    (hf₀_cont : ContinuousOn f₀ (Icc A B)) (hf₀_pos : ∀ x ∈ Icc A B, 0 < f₀ x)
    (hf_unif : TendstoUniformlyOn f f₀ F (Icc A B)) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ q in F, ∀ x ∈ Icc A B, m ≤ f q x := by
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨A, left_mem_Icc.2 hAB⟩ hf₀_cont
  have hm : 0 < f₀ x₀ := hf₀_pos x₀ hx₀
  refine ⟨f₀ x₀ / 2, half_pos hm, ((Metric.tendstoUniformlyOn_iff.1 hf_unif) _
    (half_pos hm)).mono fun q hq x hx ↦ ?_⟩
  have h1 := hq x hx; rw [Real.dist_eq] at h1
  have hmin_le : f₀ x₀ ≤ f₀ x := hmin hx
  linarith only [hmin_le, (abs_lt.1 h1).2]

private lemma eventually_uniform_bound_on_Icc {P : Type*} {F : Filter P}
    {A B : ℝ} (hAB : A ≤ B) {f : P → ℝ → ℝ} {f₀ : ℝ → ℝ}
    (hf₀_cont : ContinuousOn f₀ (Icc A B))
    (hf_unif : TendstoUniformlyOn f f₀ F (Icc A B)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ q in F, ∀ x ∈ Icc A B, |f q x| ≤ M := by
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_bound_abs_on_Icc hAB hf₀_cont
  refine ⟨M₀ + 1, by linarith only [hM₀_nn],
    ((Metric.tendstoUniformlyOn_iff.1 hf_unif) 1 one_pos).mono fun q hq x hx ↦ ?_⟩
  have h1 := hq x hx; rw [Real.dist_eq, abs_sub_comm] at h1
  have h2 := abs_add_le (f₀ x) (f q x - f₀ x); rw [add_sub_cancel] at h2
  linarith only [h2, hM₀ x hx, h1]

private lemma robinPrincipalEigenvalue_upper_quot {P : Type*} {F : Filter P} {q₀ : P}
    {p r w : P → ℝ → ℝ} {κa κb a b : P → ℝ} {A B pmin wmin rmax : ℝ}
    (hab₀ : a q₀ < b q₀) (hA₀ : A ≤ a q₀) (hB₀ : b q₀ ≤ B)
    (hp₀ : ContDiff ℝ 1 (p q₀)) (hp₀_pos : ∀ x : ℝ, 0 < p q₀ x)
    (hr₀ : ContinuousOn (r q₀) (Icc A B)) (hw₀ : ContinuousOn (w q₀) (Icc A B))
    (hw₀_pos : ∀ x ∈ Icc A B, 0 < w q₀ x)
    (hpmin : 0 < pmin) (hwmin : 0 < wmin) (hrmax_nn : 0 ≤ rmax)
    (ha : Tendsto a F (𝓝 (a q₀))) (hb : Tendsto b F (𝓝 (b q₀)))
    (hκa : Tendsto κa F (𝓝 (κa q₀))) (hκb : Tendsto κb F (𝓝 (κb q₀)))
    (hp_unif : TendstoUniformlyOn p (p q₀) F (Icc A B))
    (hr_unif : TendstoUniformlyOn r (r q₀) F (Icc A B))
    (hw_unif : TendstoUniformlyOn w (w q₀) F (Icc A B))
    (hp_ev_pos : ∀ᶠ q in F, ∀ x ∈ Icc A B, pmin ≤ p q x)
    (hw_ev_pos : ∀ᶠ q in F, ∀ x ∈ Icc A B, wmin ≤ w q x)
    (hr_ev_bd : ∀ᶠ q in F, ∀ x ∈ Icc A B, |r q x| ≤ rmax)
    (hreg_ev : ∀ᶠ q in F,
      a q < b q ∧ Icc (a q) (b q) ⊆ Icc A B ∧
        ContDiffOn ℝ 1 (p q) (Icc (a q) (b q)) ∧ ContinuousOn (r q) (Icc (a q) (b q)) ∧
        ContinuousOn (w q) (Icc (a q) (b q)) ∧
        (∀ x ∈ Icc (a q) (b q), 0 < p q x) ∧ (∀ x ∈ Icc (a q) (b q), 0 < w q x))
    (hlam_ge_ev : ∀ᶠ q in F,
      robinPrincipalEigenvalue (p q₀) (r q₀) (w q₀) (a q₀) (b q₀) (κa q₀) (κb q₀) - 1 ≤
        robinPrincipalEigenvalue (p q) (r q) (w q) (a q) (b q) (κa q) (κb q)) :
    ∀ ε > 0, ∀ᶠ q in F,
      robinPrincipalEigenvalue (p q) (r q) (w q) (a q) (b q) (κa q) (κb q) <
        robinPrincipalEigenvalue (p q₀) (r q₀) (w q₀) (a q₀) (b q₀) (κa q₀) (κb q₀) + ε := by
  have hAB : A ≤ B := hA₀.trans (hab₀.le.trans hB₀)
  have hsub₀ : Icc (a q₀) (b q₀) ⊆ Icc A B := Icc_subset_Icc hA₀ hB₀
  set lam₀ := robinPrincipalEigenvalue (p q₀) (r q₀) (w q₀) (a q₀) (b q₀) (κa q₀) (κb q₀)
  set Kκ : ℝ := max |κa q₀| |κb q₀| + 1
  have hKκ_pos : 0 < Kκ := by dsimp only [Kκ]; positivity
  have hκ_bd_ev : ∀ᶠ q in F, |κa q| ≤ Kκ ∧ |κb q| ≤ Kκ := by
    filter_upwards [hκa.eventually (Metric.ball_mem_nhds (κa q₀) one_pos),
      hκb.eventually (Metric.ball_mem_nhds (κb q₀) one_pos)] with q hqa hqb
    rw [Real.dist_eq] at hqa hqb
    exact ⟨by linarith only [abs_sub_abs_le_abs_sub (κa q) (κa q₀),
        le_max_left |κa q₀| |κb q₀|, hqa],
      by linarith only [abs_sub_abs_le_abs_sub (κb q) (κb q₀),
        le_max_right |κa q₀| |κb q₀|, hqb]⟩
  set L₀ : ℝ := (b q₀ - a q₀) / 2
  have hL₀_pos : 0 < L₀ := half_pos (sub_pos.2 hab₀)
  have hlen_ev : ∀ᶠ q in F, L₀ ≤ b q - a q :=
    ((hb.sub ha).eventually (Ioi_mem_nhds (by dsimp only [L₀]; linarith only [sub_pos.2 hab₀])))
      |>.mono fun _ h ↦ h.le
  set η : ℝ := pmin / (4 * Kκ)
  have hη_pos : 0 < η := div_pos hpmin (by positivity)
  set C_top : ℝ := 2 * Kκ * ((L₀⁻¹ + η⁻¹) * wmin⁻¹) + rmax * wmin⁻¹
  set C_E : ℝ := (C_top - (lam₀ - 1)) / (pmin / 2)
  set C_bd : ℝ := (L₀⁻¹ + η⁻¹) * wmin⁻¹ + η * max C_E 0
  have henergy_ev : ∀ᶠ q in F,
      let φq := robinPrincipalEigenfun (p q) (r q) (w q) (a q) (b q) (κa q) (κb q)
      (∫ x in a q..b q, φq x ^ 2) ≤ wmin⁻¹ ∧
      (∫ x in a q..b q, derivWithin φq (Icc (a q) (b q)) x ^ 2) ≤ max C_E 0 ∧
      φq (a q) ^ 2 ≤ C_bd ∧ φq (b q) ^ 2 ≤ C_bd := by
    filter_upwards [hreg_ev, hp_ev_pos, hw_ev_pos, hr_ev_bd, hκ_bd_ev, hlen_ev, hlam_ge_ev] with
      q ⟨hlt, hss, hpc, hrc, hwc, hpp, hwp⟩ hpp_ab hwp_ab hrc_bd ⟨hka, hkb⟩ hlen hlam_ge
    set φq := robinPrincipalEigenfun (p q) (r q) (w q) (a q) (b q) (κa q) (κb q)
    have hφq_c1 : ContDiffOn ℝ 1 φq (Icc (a q) (b q)) :=
      (contDiffOn_robinPrincipalEigenfun hlt hpc hrc hwc hpp hwp).of_le (by norm_num)
    have hφq_norm : ∫ x in a q..b q, w q x * φq x ^ 2 = 1 :=
      integral_robinPrincipalEigenfun_sq (κa := κa q) (κb := κb q) hlt hpc hrc hwc hpp hwp
    have hφq_sq : ContinuousOn (fun x ↦ φq x ^ 2) (Icc (a q) (b q)) := hφq_c1.continuousOn.pow 2
    have hdφq_sq : ContinuousOn (fun x ↦ derivWithin φq (Icc (a q) (b q)) x ^ 2)
        (Icc (a q) (b q)) :=
      ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hlt)).1 hφq_c1).2.pow 2
    have hL2_le : ∫ x in a q..b q, φq x ^ 2 ≤ wmin⁻¹ := by
      have hm := intervalIntegral.integral_mono_on hlt.le
        ((continuousOn_const.mul hφq_sq).intervalIntegrable_of_Icc (μ := volume) hlt.le)
        ((hwc.mul hφq_sq).intervalIntegrable_of_Icc (μ := volume) hlt.le)
        fun x hx ↦ mul_le_mul_of_nonneg_right (hwp_ab x (hss hx)) (sq_nonneg _)
      simp only [Pi.mul_apply, intervalIntegral.integral_const_mul, hφq_norm] at hm
      have h1 := mul_le_mul_of_nonneg_left hm (inv_nonneg.2 hwmin.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hwmin.ne', one_mul, mul_one] at h1
    set Eq : ℝ := ∫ x in a q..b q, derivWithin φq (Icc (a q) (b q)) x ^ 2
    have htr : ∀ x ∈ Icc (a q) (b q), φq x ^ 2 ≤ (L₀⁻¹ + η⁻¹) * wmin⁻¹ + η * Eq := fun x hx ↦ by
      have ht1 := mul_le_mul (show (b q - a q)⁻¹ + η⁻¹ ≤ L₀⁻¹ + η⁻¹ by
          linarith only [inv_anti₀ hL₀_pos hlen]) hL2_le
        (intervalIntegral.integral_nonneg (μ := volume) hlt.le fun _ _ ↦ sq_nonneg _)
        (add_nonneg (inv_nonneg.2 hL₀_pos.le) (inv_nonneg.2 hη_pos.le))
      linarith only [sq_le_trace_integral hlt hφq_c1 hη_pos hx, ht1]
    have hbd_end : ∀ {y : ℝ}, y ∈ Icc (a q) (b q) → ∀ {κ : ℝ}, |κ| ≤ Kκ →
        κ * φq y ^ 2 ≤ Kκ * ((L₀⁻¹ + η⁻¹) * wmin⁻¹ + η * Eq) := fun {y} hy {κ} hκ ↦
      (le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (φq y))]
        exact mul_le_mul hκ (htr y hy) (sq_nonneg _) hKκ_pos.le)
    have hr_le : ∫ x in a q..b q, r q x * φq x ^ 2 ≤ rmax * wmin⁻¹ := by
      have hm := intervalIntegral.integral_mono_on hlt.le
        ((hrc.mul hφq_sq).intervalIntegrable_of_Icc (μ := volume) hlt.le)
        ((continuousOn_const.mul hφq_sq).intervalIntegrable_of_Icc (μ := volume) hlt.le)
        fun x hx ↦ mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hrc_bd x (hss hx)))
          (sq_nonneg _)
      simp only [Pi.mul_apply, intervalIntegral.integral_const_mul] at hm
      exact hm.trans (mul_le_mul_of_nonneg_left hL2_le hrmax_nn)
    have hp_ge : pmin * Eq ≤ ∫ x in a q..b q, p q x * derivWithin φq (Icc (a q) (b q)) x ^ 2 := by
      simpa only [Pi.mul_apply, intervalIntegral.integral_const_mul] using
        intervalIntegral.integral_mono_on hlt.le
          ((continuousOn_const.mul hdφq_sq).intervalIntegrable_of_Icc (μ := volume) hlt.le)
          ((hpc.continuousOn.mul hdφq_sq).intervalIntegrable_of_Icc (μ := volume) hlt.le)
          fun x hx ↦ mul_le_mul_of_nonneg_right (hpp_ab x (hss hx)) (sq_nonneg _)
    have hray := robinPrincipalEigenvalue_eq_rayleighNumerator (κa := κa q) (κb := κb q)
      hlt hpc hrc hwc hpp hwp
    rw [robinRayleighNumerator_apply, intervalIntegral.integral_sub (μ := volume)
      (f := fun x ↦ r q x * φq x ^ 2)
      (g := fun x ↦ p q x * derivWithin φq (Icc (a q) (b q)) x ^ 2)
      ((hrc.mul hφq_sq).intervalIntegrable_of_Icc (μ := volume) hlt.le)
      ((hpc.continuousOn.mul hdφq_sq).intervalIntegrable_of_Icc (μ := volume) hlt.le)] at hray
    have hcalc : 2 * Kκ * ((L₀⁻¹ + η⁻¹) * wmin⁻¹ + η * Eq) =
        2 * Kκ * ((L₀⁻¹ + η⁻¹) * wmin⁻¹) + (pmin / 2) * Eq := by
      dsimp only [η]; field_simp [hKκ_pos.ne']; ring
    have hEq_le : Eq ≤ max C_E 0 := by
      have htop : robinPrincipalEigenvalue (p q) (r q) (w q) (a q) (b q) (κa q) (κb q) +
          (pmin / 2) * Eq ≤ C_top := by
        dsimp only [C_top]; linarith only [hray, hbd_end (left_mem_Icc.2 hlt.le) hka,
          hbd_end (right_mem_Icc.2 hlt.le) hkb, hr_le, hp_ge, hcalc]
      exact ((le_div_iff₀ (half_pos hpmin)).2 (by linarith only [htop, hlam_ge])).trans
        (le_max_left _ _)
    have h2 := mul_le_mul_of_nonneg_left hEq_le hη_pos.le
    exact ⟨hL2_le, hEq_le,
      by have h1 := htr _ (left_mem_Icc.2 hlt.le); dsimp only [C_bd]; linarith only [h1, h2],
      by have h1 := htr _ (right_mem_Icc.2 hlt.le); dsimp only [C_bd]; linarith only [h1, h2]⟩
  intro ε hε
  obtain ⟨p₀_max, hp₀_max_nn, hp₀_bd⟩ := exists_bound_abs_on_Icc hAB hp₀.continuous.continuousOn
  have hCbd_nn : 0 ≤ C_bd := by dsimp only [C_bd]; positivity
  set M_err : ℝ := 2 * C_bd + wmin⁻¹ + max C_E 0 + |lam₀| * wmin⁻¹ + 1
  have hM_err_pos : 0 < M_err := by dsimp only [M_err]; positivity
  set δ : ℝ := ε / (2 * M_err)
  have hδ_pos : 0 < δ := by positivity
  set s : P → ℝ := fun q ↦ (b q - a q) / (b q₀ - a q₀)
  have hs_tend : Tendsto s F (𝓝 1) := by
    simpa only [div_self (sub_pos.2 hab₀).ne'] using (hb.sub ha).div_const (b q₀ - a q₀)
  have hσ_props : ∀ {q : P}, a q < b q →
      MapsTo (fun y ↦ a q₀ + (s q)⁻¹ * (y - a q)) (Icc (a q) (b q)) (Icc (a q₀) (b q₀)) ∧
      ∀ y ∈ Icc (a q) (b q),
        |a q₀ + (s q)⁻¹ * (y - a q) - y| ≤ 2 * |a q - a q₀| + |b q - b q₀| := fun {q} hlt ↦ by
    have hba₀ : 0 < b q₀ - a q₀ := sub_pos.2 hab₀
    have hs_pos : 0 < s q := div_pos (sub_pos.2 hlt) hba₀
    have hmap : MapsTo (fun y ↦ a q₀ + (s q)⁻¹ * (y - a q))
        (Icc (a q) (b q)) (Icc (a q₀) (b q₀)) := fun y hy ↦
      ⟨by linarith only [mul_nonneg (inv_nonneg.2 hs_pos.le) (sub_nonneg.2 hy.1)],
       by have h2 : (s q)⁻¹ * (y - a q) ≤ b q₀ - a q₀ :=
            (mul_le_mul_of_nonneg_left (sub_le_sub_right hy.2 (a q))
              (inv_nonneg.2 hs_pos.le)).trans_eq
              (by dsimp only [s]; field_simp [hba₀.ne', (sub_pos.2 hlt).ne'])
          linarith only [h2]⟩
    refine ⟨hmap, fun y hy ↦ ?_⟩
    set t := (s q)⁻¹ * (y - a q)
    have ht_mem : 0 ≤ t ∧ t ≤ b q₀ - a q₀ :=
      ⟨mul_nonneg (inv_nonneg.2 hs_pos.le) (sub_nonneg.2 hy.1), by linarith only [(hmap hy).2]⟩
    have hid : a q₀ + t - y = (a q₀ - a q) + (1 - s q) * t := by
      have hy_eq : a q + s q * t = y := by dsimp only [t]; field_simp [hs_pos.ne']; ring
      rw [← hy_eq]; ring
    have hs1 : |1 - s q| * (b q₀ - a q₀) = |(b q₀ - b q) + (a q - a q₀)| := by
      rw [← abs_of_pos hba₀, ← abs_mul]; congr 1; dsimp only [s]; field_simp [hba₀.ne']; ring
    rw [hid]
    calc |(a q₀ - a q) + (1 - s q) * t|
        ≤ |a q₀ - a q| + |(1 - s q) * t| := abs_add_le _ _
      _ = |a q - a q₀| + |1 - s q| * |t| := by rw [abs_sub_comm (a q₀) (a q), abs_mul]
      _ ≤ |a q - a q₀| + |1 - s q| * (b q₀ - a q₀) := by
          rw [abs_of_nonneg ht_mem.1]
          exact add_le_add_right (mul_le_mul_of_nonneg_left ht_mem.2 (abs_nonneg _)) _
      _ ≤ 2 * |a q - a q₀| + |b q - b q₀| := by
          rw [hs1]; have := abs_add_le (b q₀ - b q) (a q - a q₀)
          rw [abs_sub_comm (b q₀)] at this; linarith only [this]
  have h_pull : ∀ {g₀ : ℝ → ℝ} {g : P → ℝ → ℝ} {δ₁ : ℝ}, 0 < δ₁ → ContinuousOn g₀ (Icc A B) →
      TendstoUniformlyOn g g₀ F (Icc A B) → ∀ᶠ q in F, a q < b q → Icc (a q) (b q) ⊆ Icc A B →
      ∀ y ∈ Icc (a q) (b q), |g q y - g₀ (a q₀ + (s q)⁻¹ * (y - a q))| < δ₁ :=
    fun {g₀ g δ₁} hδ₁ hg₀ hg_unif ↦ by
      obtain ⟨δx, hδx, huc⟩ := Metric.uniformContinuousOn_iff.1
        (isCompact_Icc.uniformContinuousOn_of_continuous hg₀) (δ₁ / 2) (half_pos hδ₁)
      filter_upwards
        [ha.eventually (Metric.ball_mem_nhds (a q₀) (div_pos hδx (by norm_num : (0 : ℝ) < 4))),
         hb.eventually (Metric.ball_mem_nhds (b q₀) (div_pos hδx (by norm_num : (0 : ℝ) < 4))),
         (Metric.tendstoUniformlyOn_iff.1 hg_unif) (δ₁ / 2) (half_pos hδ₁)] with
        q hqa hqb hgu hlt hss y hy
      rw [Real.dist_eq] at hqa hqb
      have hdist : dist y (a q₀ + (s q)⁻¹ * (y - a q)) < δx := by
        rw [Real.dist_eq, abs_sub_comm]
        exact ((hσ_props hlt).2 y hy).trans_lt (by linarith only [hqa, hqb, hδx])
      have h1 := huc y (hss hy) _ (hsub₀ ((hσ_props hlt).1 hy)) hdist
      have h2 := hgu y (hss hy); rw [Real.dist_eq] at h1 h2; rw [abs_sub_comm (g₀ y)] at h2
      exact (abs_sub_le _ (g₀ y) _).trans_lt (by linarith only [h1, h2])
  have hs2_ev : ∀ᶠ q in F, |s q ^ 2 - 1| * p₀_max < δ / 2 :=
    (((hs_tend.pow 2).sub_const 1).abs.mul_const p₀_max).eventually
      (Iio_mem_nhds (by simpa only [one_pow, sub_self, abs_zero, zero_mul] using half_pos hδ_pos))
  have hka_ev : ∀ᶠ q in F, |κa q - s q * κa q₀| < δ :=
    ((hκa.sub (hs_tend.mul_const (κa q₀))).abs).eventually
      (Iio_mem_nhds (by simpa only [one_mul, sub_self, abs_zero] using hδ_pos))
  have hkb_ev : ∀ᶠ q in F, |κb q - s q * κb q₀| < δ :=
    ((hκb.sub (hs_tend.mul_const (κb q₀))).abs).eventually
      (Iio_mem_nhds (by simpa only [one_mul, sub_self, abs_zero] using hδ_pos))
  filter_upwards [hreg_ev, henergy_ev, h_pull hδ_pos hr₀ hr_unif, h_pull hδ_pos hw₀ hw_unif,
    h_pull (half_pos hδ_pos) hp₀.continuous.continuousOn hp_unif, hs2_ev, hka_ev, hkb_ev] with
    q ⟨hlt, hss, hpc, hrc, hwc, hpp, hwp⟩ ⟨hL2_le, hEq_le, hfa_bd, hfb_bd⟩ herr_r0 herr_w0
    herr_p0 hs2 herr_ka herr_kb
  set sq := s q
  have hs_pos : 0 < sq := div_pos (sub_pos.2 hlt) (sub_pos.2 hab₀)
  set τ : ℝ → ℝ := fun x ↦ a q + sq * (x - a q₀)
  set σ : ℝ → ℝ := fun y ↦ a q₀ + sq⁻¹ * (y - a q)
  have hτ_a : τ (a q₀) = a q := by dsimp only [τ]; ring
  have hτ_b : τ (b q₀) = b q := by dsimp only [τ, sq, s]; field_simp [(sub_pos.2 hab₀).ne']; ring
  have hστ : ∀ x : ℝ, σ (τ x) = x := fun x ↦ by dsimp only [σ, τ]; field_simp [hs_pos.ne']; ring
  have hτ_map : MapsTo τ (Icc (a q₀) (b q₀)) (Icc (a q) (b q)) := fun x hx ↦
    ⟨by dsimp only [τ]; linarith only [mul_nonneg hs_pos.le (sub_nonneg.2 hx.1)],
     by have hsb : sq * (b q₀ - a q₀) = b q - a q := by
          dsimp only [sq, s]; field_simp [(sub_pos.2 hab₀).ne']
        dsimp only [τ]
        linarith only [mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 (a q₀)) hs_pos.le, hsb]⟩
  have hσ_map : MapsTo σ (Icc (a q) (b q)) (Icc (a q₀) (b q₀)) := (hσ_props hlt).1
  set φq := robinPrincipalEigenfun (p q) (r q) (w q) (a q) (b q) (κa q) (κb q)
  set v : ℝ → ℝ := fun x ↦ φq (τ x)
  have hφq_c1 : ContDiffOn ℝ 1 φq (Icc (a q) (b q)) :=
    (contDiffOn_robinPrincipalEigenfun hlt hpc hrc hwc hpp hwp).of_le (by norm_num)
  have hv_c1 : ContDiffOn ℝ 1 v (Icc (a q₀) (b q₀)) := hφq_c1.comp
    (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffOn hτ_map
  have huniq₀ := uniqueDiffOn_Icc hab₀
  have hv_deriv : ∀ x ∈ Icc (a q₀) (b q₀),
      derivWithin v (Icc (a q₀) (b q₀)) x = sq * derivWithin φq (Icc (a q) (b q)) (τ x) :=
    fun x hx ↦ by
      have hd_τ : HasDerivAt τ sq x :=
        ((((hasDerivAt_id' x).sub_const (a q₀)).const_mul sq).const_add (a q)).congr_deriv
          (mul_one sq)
      have hd_v := ((hφq_c1.differentiableOn one_ne_zero (τ x)
        (hτ_map hx)).hasDerivWithinAt).comp x hd_τ.hasDerivWithinAt hτ_map
      change HasDerivWithinAt v _ (Icc (a q₀) (b q₀)) x at hd_v
      rw [hd_v.derivWithin (huniq₀ x hx), mul_comm]
  have hvar_mul := mul_le_mul_of_nonneg_left
    (robinRayleighNumerator_le_robinPrincipalEigenvalue (κa := κa q₀) (κb := κb q₀) hab₀
      hp₀.contDiffOn (hr₀.mono hsub₀) (hw₀.mono hsub₀) (fun x _ ↦ hp₀_pos x)
      (fun x hx ↦ hw₀_pos x (hsub₀ hx)) hv_c1) hs_pos.le
  rw [robinRayleighNumerator_apply] at hvar_mul
  have hch_g : ∀ f_int : ℝ → ℝ,
      sq * ∫ x in a q₀..b q₀, f_int (τ x) = ∫ y in a q..b q, f_int y := fun f_int ↦ by
    have hsub_eq : (fun x ↦ f_int (τ x)) = fun x ↦ f_int (sq * x + (a q - sq * a q₀)) := by
      ext x; congr 1; dsimp only [τ]; ring
    rw [hsub_eq, intervalIntegral.integral_comp_mul_add f_int hs_pos.ne' (a q - sq * a q₀),
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul,
      show sq * a q₀ + (a q - sq * a q₀) = a q by ring,
      show sq * b q₀ + (a q - sq * a q₀) = b q by linarith only [hτ_b]]
  have hch_v : ∀ g : ℝ → ℝ,
      sq * ∫ x in a q₀..b q₀, g x * v x ^ 2 = ∫ y in a q..b q, g (σ y) * φq y ^ 2 := fun g ↦ by
    rw [show (fun x ↦ g x * v x ^ 2) = fun x ↦ (fun y ↦ g (σ y) * φq y ^ 2) (τ x) from
      funext fun x ↦ by dsimp only [v]; rw [hστ x]]
    exact hch_g (fun y ↦ g (σ y) * φq y ^ 2)
  have hch_dv :
      sq * ∫ x in a q₀..b q₀, p q₀ x * derivWithin v (Icc (a q₀) (b q₀)) x ^ 2 =
        ∫ y in a q..b q, (sq ^ 2 * p q₀ (σ y)) * derivWithin φq (Icc (a q) (b q)) y ^ 2 := by
    have heq : ∫ x in a q₀..b q₀, p q₀ x * derivWithin v (Icc (a q₀) (b q₀)) x ^ 2 =
        ∫ x in a q₀..b q₀,
          (fun y ↦ (sq ^ 2 * p q₀ (σ y)) * derivWithin φq (Icc (a q) (b q)) y ^ 2) (τ x) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        dsimp only; rw [hv_deriv x (uIcc_of_le hab₀.le ▸ hx), hστ x]; ring
    rw [heq]; exact hch_g (fun y ↦ (sq ^ 2 * p q₀ (σ y)) * derivWithin φq (Icc (a q) (b q)) y ^ 2)
  have hv_i1 := ((hr₀.mono hsub₀).mul (hv_c1.continuousOn.pow 2)).intervalIntegrable_of_Icc
    (μ := volume) hab₀.le
  have hv_i2 := ((hp₀.continuous.continuousOn.mono hsub₀).mul
    (((contDiffOn_one_iff_derivWithin huniq₀).1 hv_c1).2.pow 2)).intervalIntegrable_of_Icc
    (μ := volume) hab₀.le
  rw [mul_add, mul_add, intervalIntegral.integral_sub (μ := volume)
      (f := fun x ↦ r q₀ x * v x ^ 2)
      (g := fun x ↦ p q₀ x * derivWithin v (Icc (a q₀) (b q₀)) x ^ 2) hv_i1 hv_i2,
    mul_sub, hch_v (r q₀), hch_dv, ← mul_assoc sq lam₀, mul_comm sq lam₀, mul_assoc lam₀ sq,
    hch_v (w q₀), show v (a q₀) = φq (a q) by dsimp only [v]; rw [hτ_a],
    show v (b q₀) = φq (b q) by dsimp only [v]; rw [hτ_b]] at hvar_mul
  have hσ_cont : Continuous σ :=
    continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  have hφq_sq : ContinuousOn (fun y ↦ φq y ^ 2) (Icc (a q) (b q)) := hφq_c1.continuousOn.pow 2
  have hdφq_sq : ContinuousOn (fun y ↦ derivWithin φq (Icc (a q) (b q)) y ^ 2)
      (Icc (a q) (b q)) :=
    ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hlt)).1 hφq_c1).2.pow 2
  have hφq_ray := robinPrincipalEigenvalue_eq_rayleighNumerator (κa := κa q) (κb := κb q)
    hlt hpc hrc hwc hpp hwp
  rw [robinRayleighNumerator_apply, intervalIntegral.integral_sub (μ := volume)
    (f := fun y ↦ r q y * φq y ^ 2)
    (g := fun y ↦ p q y * derivWithin φq (Icc (a q) (b q)) y ^ 2)
    ((hrc.mul hφq_sq).intervalIntegrable_of_Icc (μ := volume) hlt.le)
    ((hpc.continuousOn.mul hdφq_sq).intervalIntegrable_of_Icc (μ := volume) hlt.le)] at hφq_ray
  have hφq_norm : ∫ y in a q..b q, w q y * φq y ^ 2 = 1 :=
    integral_robinPrincipalEigenfun_sq (κa := κa q) (κb := κb q) hlt hpc hrc hwc hpp hwp
  have herr_p : ∀ y ∈ Icc (a q) (b q), |sq ^ 2 * p q₀ (σ y) - p q y| < δ := fun y hy ↦ by
    have hp_s : |(sq ^ 2 - 1) * p q₀ (σ y)| < δ / 2 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hp₀_bd (σ y) (hsub₀ (hσ_map hy))) (abs_nonneg _)).trans_lt
        hs2
    have hpy := herr_p0 hlt hss y hy; rw [abs_sub_comm] at hpy
    have htri := abs_add_le ((sq ^ 2 - 1) * p q₀ (σ y)) (p q₀ (σ y) - p q y)
    rw [show (sq ^ 2 - 1) * p q₀ (σ y) + (p q₀ (σ y) - p q y) =
      sq ^ 2 * p q₀ (σ y) - p q y by ring] at htri
    linarith only [htri, hp_s, hpy]
  have hr₀σ : ContinuousOn (fun y ↦ r q₀ (σ y)) (Icc (a q) (b q)) :=
    (hr₀.mono hsub₀).comp hσ_cont.continuousOn hσ_map
  have hp₀σ : ContinuousOn (fun y ↦ p q₀ (σ y)) (Icc (a q) (b q)) :=
    hp₀.continuous.continuousOn.comp hσ_cont.continuousOn (mapsTo_univ _ _)
  have hw₀σ : ContinuousOn (fun y ↦ w q₀ (σ y)) (Icc (a q) (b q)) :=
    (hw₀.mono hsub₀).comp hσ_cont.continuousOn hσ_map
  have hint_r := integral_mul_sub_le_const hlt.le hrc hr₀σ hφq_sq (fun _ _ ↦ sq_nonneg _)
    (fun y hy ↦ (le_abs_self _).trans (herr_r0 hlt hss y hy).le) hδ_pos.le hL2_le
  have hint_p := integral_mul_sub_le_const (g₁ := fun y ↦ sq ^ 2 * p q₀ (σ y))
    hlt.le (continuousOn_const.mul hp₀σ) hpc.continuousOn hdφq_sq (fun _ _ ↦ sq_nonneg _)
    (fun y hy ↦ (le_abs_self _).trans (herr_p y hy).le) hδ_pos.le hEq_le
  have hint_w :
      lam₀ * (∫ y in a q..b q, w q₀ (σ y) * φq y ^ 2) - lam₀ ≤ |lam₀| * (δ * wmin⁻¹) := by
    have hpos_d := integral_mul_sub_le_const hlt.le hw₀σ hwc hφq_sq (fun _ _ ↦ sq_nonneg _)
      (fun y hy ↦ (le_abs_self _).trans (by rw [abs_sub_comm]; exact (herr_w0 hlt hss y hy).le))
      hδ_pos.le hL2_le
    have hneg_d := integral_mul_sub_le_const hlt.le hwc hw₀σ hφq_sq (fun _ _ ↦ sq_nonneg _)
      (fun y hy ↦ (le_abs_self _).trans (herr_w0 hlt hss y hy).le) hδ_pos.le hL2_le
    have habs_d : |(∫ y in a q..b q, w q₀ (σ y) * φq y ^ 2) -
        (∫ y in a q..b q, w q y * φq y ^ 2)| ≤ δ * wmin⁻¹ :=
      abs_le.2 ⟨by linarith only [hneg_d], hpos_d⟩
    rw [show lam₀ * (∫ y in a q..b q, w q₀ (σ y) * φq y ^ 2) - lam₀ =
      lam₀ * ((∫ y in a q..b q, w q₀ (σ y) * φq y ^ 2) -
        (∫ y in a q..b q, w q y * φq y ^ 2)) by rw [hφq_norm]; ring]
    exact (le_abs_self _).trans ((by rw [abs_mul] :
      |lam₀ * _| ≤ |lam₀| * _).trans (mul_le_mul_of_nonneg_left habs_d (abs_nonneg _)))
  have hbd_a : κa q * φq (a q) ^ 2 - sq * (κa q₀ * φq (a q) ^ 2) ≤ δ * C_bd :=
    by linarith only [(mul_le_mul_of_nonneg_right ((le_abs_self _).trans herr_ka.le)
      (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left hfa_bd hδ_pos.le)]
  have hbd_b : κb q * φq (b q) ^ 2 - sq * (κb q₀ * φq (b q) ^ 2) ≤ δ * C_bd :=
    by linarith only [(mul_le_mul_of_nonneg_right ((le_abs_self _).trans herr_kb.le)
      (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left hfb_bd hδ_pos.le)]
  have hM : δ * C_bd + δ * C_bd + δ * wmin⁻¹ + δ * max C_E 0 + |lam₀| * (δ * wmin⁻¹) < ε := by
    have h1 : δ * M_err = 2 * δ * C_bd + δ * wmin⁻¹ + δ * max C_E 0 +
        δ * (|lam₀| * wmin⁻¹) + δ := by dsimp only [M_err]; ring
    have h2 : δ * M_err = ε / 2 := by dsimp only [δ]; field_simp [hM_err_pos.ne']
    linarith only [h1, h2, hδ_pos, hε]
  linarith only [hφq_ray, hvar_mul, hint_r, hint_p, hint_w, hbd_a, hbd_b, hM]

/-- **Joint continuity of the principal Robin eigenvalue** `ODE.robinPrincipalEigenvalue` with
respect to simultaneous variations of the coefficients `(p, r, w)`, Robin parameters `(κa, κb)`,
and interval endpoints `(a, b)` along any filter `F` converging to `q₀`. -/
theorem tendsto_robinPrincipalEigenvalue {P : Type*} {F : Filter P} {q₀ : P}
    {p r w : P → ℝ → ℝ} {κa κb a b : P → ℝ} {A B : ℝ}
    (hab₀ : a q₀ < b q₀) (hA₀ : A ≤ a q₀) (hB₀ : b q₀ ≤ B)
    (hp₀ : ContDiff ℝ 1 (p q₀)) (hp₀_pos : ∀ x : ℝ, 0 < p q₀ x)
    (hr₀ : ContinuousOn (r q₀) (Icc A B)) (hw₀ : ContinuousOn (w q₀) (Icc A B))
    (hw₀_pos : ∀ x ∈ Icc A B, 0 < w q₀ x)
    (ha : Tendsto a F (𝓝 (a q₀))) (hb : Tendsto b F (𝓝 (b q₀)))
    (hsub : ∀ᶠ q in F, A ≤ a q ∧ b q ≤ B)
    (hκa : Tendsto κa F (𝓝 (κa q₀))) (hκb : Tendsto κb F (𝓝 (κb q₀)))
    (hp_ev : ∀ᶠ q in F, ContDiffOn ℝ 1 (p q) (Icc A B))
    (hr_ev : ∀ᶠ q in F, ContinuousOn (r q) (Icc A B))
    (hw_ev : ∀ᶠ q in F, ContinuousOn (w q) (Icc A B))
    (hp_unif : TendstoUniformlyOn p (p q₀) F (Icc A B))
    (hr_unif : TendstoUniformlyOn r (r q₀) F (Icc A B))
    (hw_unif : TendstoUniformlyOn w (w q₀) F (Icc A B)) :
    Tendsto
      (fun q ↦ robinPrincipalEigenvalue (p q) (r q) (w q) (a q) (b q) (κa q) (κb q))
      F (𝓝 (robinPrincipalEigenvalue (p q₀) (r q₀) (w q₀) (a q₀) (b q₀) (κa q₀) (κb q₀))) := by
  have hAB : A ≤ B := hA₀.trans (hab₀.le.trans hB₀)
  have hsub₀ : Icc (a q₀) (b q₀) ⊆ Icc A B := Icc_subset_Icc hA₀ hB₀
  obtain ⟨pmin, hpmin, hp_ev_pos⟩ := eventually_uniform_pos_on_Icc hAB
    hp₀.continuous.continuousOn (fun x _ ↦ hp₀_pos x) hp_unif
  obtain ⟨wmin, hwmin, hw_ev_pos⟩ := eventually_uniform_pos_on_Icc hAB hw₀ hw₀_pos hw_unif
  obtain ⟨rmax, hrmax_nn, hr_ev_bd⟩ := eventually_uniform_bound_on_Icc hAB hr₀ hr_unif
  have hab_lt_ev : ∀ᶠ q in F, a q < b q := by
    filter_upwards
      [ha.eventually (Iio_mem_nhds (by linarith only [hab₀] : a q₀ < (a q₀ + b q₀) / 2)),
       hb.eventually (Ioi_mem_nhds (by linarith only [hab₀] : (a q₀ + b q₀) / 2 < b q₀))] with
      q hqa hqb
    exact hqa.trans hqb
  have hreg_ev : ∀ᶠ q in F,
      a q < b q ∧ Icc (a q) (b q) ⊆ Icc A B ∧
        ContDiffOn ℝ 1 (p q) (Icc (a q) (b q)) ∧ ContinuousOn (r q) (Icc (a q) (b q)) ∧
        ContinuousOn (w q) (Icc (a q) (b q)) ∧
        (∀ x ∈ Icc (a q) (b q), 0 < p q x) ∧ (∀ x ∈ Icc (a q) (b q), 0 < w q x) := by
    filter_upwards [hab_lt_ev, hsub, hp_ev, hr_ev, hw_ev, hp_ev_pos, hw_ev_pos] with
      q hlt ⟨hAq, hqB⟩ hpc hrc hwc hpp hwp
    have hss := Icc_subset_Icc hAq hqB
    exact ⟨hlt, hss, hpc.mono hss, hrc.mono hss, hwc.mono hss,
      fun x hx ↦ hpmin.trans_le (hpp x (hss hx)), fun x hx ↦ hwmin.trans_le (hwp x (hss hx))⟩
  have hlower : ∀ ε > 0, ∀ᶠ q in F,
      robinPrincipalEigenvalue (p q₀) (r q₀) (w q₀) (a q₀) (b q₀) (κa q₀) (κb q₀) - ε <
        robinPrincipalEigenvalue (p q) (r q) (w q) (a q) (b q) (κa q) (κb q) := by
    set lam₀ := robinPrincipalEigenvalue (p q₀) (r q₀) (w q₀) (a q₀) (b q₀) (κa q₀) (κb q₀)
    set φ₀ := robinPrincipalEigenfun (p q₀) (r q₀) (w q₀) (a q₀) (b q₀) (κa q₀) (κb q₀)
    have hφ₀_c1 : ContDiff ℝ 1 φ₀ :=
      (contDiff_two_robinPrincipalEigenfun hab₀ hp₀ (hr₀.mono hsub₀) (hw₀.mono hsub₀)
        hp₀_pos fun x hx ↦ hw₀_pos x (hsub₀ hx)).of_le (by norm_num)
    have hφ₀_cont := hφ₀_c1.continuous
    have hdφ₀_cont : Continuous (deriv φ₀) := (contDiff_one_iff_deriv.1 hφ₀_c1).2
    have hφ₀_norm := integral_robinPrincipalEigenfun_sq (κa := κa q₀) (κb := κb q₀) hab₀
      hp₀.contDiffOn (hr₀.mono hsub₀) (hw₀.mono hsub₀) (fun x _ ↦ hp₀_pos x)
      fun x hx ↦ hw₀_pos x (hsub₀ hx)
    have hφ₀_ray := robinPrincipalEigenvalue_eq_rayleighNumerator (κa := κa q₀) (κb := κb q₀)
      hab₀ hp₀.contDiffOn (hr₀.mono hsub₀) (hw₀.mono hsub₀) (fun x _ ↦ hp₀_pos x)
      fun x hx ↦ hw₀_pos x (hsub₀ hx)
    rw [robinRayleighNumerator_eq_deriv (p q₀) (r q₀) hab₀.le (κa q₀) (κb q₀) φ₀] at hφ₀_ray
    have hsub_ev : ∀ᶠ q in F, a q ∈ Icc A B ∧ b q ∈ Icc A B := by
      filter_upwards [hsub, hreg_ev] with q ⟨hAq, hqB⟩ hreg
      exact ⟨⟨hAq, hreg.1.le.trans hqB⟩, ⟨hAq.trans hreg.1.le, hqB⟩⟩
    have hnum : Tendsto (fun q ↦ κa q * φ₀ (a q) ^ 2 + κb q * φ₀ (b q) ^ 2 +
        ∫ x in a q..b q, (r q x * φ₀ x ^ 2 - p q x * deriv φ₀ x ^ 2)) F (𝓝 lam₀) := by
      have hint := tendsto_integral_of_tendstoUniformlyOn hAB ha hb ⟨hA₀, hab₀.le.trans hB₀⟩
        ⟨hA₀.trans hab₀.le, hB₀⟩ hsub_ev
        ((hr₀.mul (hφ₀_cont.continuousOn.pow 2)).sub
          (hp₀.continuous.continuousOn.mul (hdφ₀_cont.continuousOn.pow 2)))
        (by filter_upwards [hp_ev, hr_ev] with q hpc hrc
            exact (hrc.mul (hφ₀_cont.continuousOn.pow 2)).sub
              (hpc.continuousOn.mul (hdφ₀_cont.continuousOn.pow 2)))
        ((tendstoUniformlyOn_mul_right hAB hr₀ (hφ₀_cont.continuousOn.pow 2) hr_unif).sub
          (tendstoUniformlyOn_mul_right hAB hp₀.continuous.continuousOn
            (hdφ₀_cont.continuousOn.pow 2) hp_unif))
      simpa only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Function.comp_apply, ← hφ₀_ray] using
        ((hκa.mul ((hφ₀_cont.continuousAt.tendsto.comp ha).pow 2)).add
          (hκb.mul ((hφ₀_cont.continuousAt.tendsto.comp hb).pow 2))).add hint
    have hden : Tendsto (fun q ↦ ∫ x in a q..b q, w q x * φ₀ x ^ 2) F (𝓝 1) := by
      rw [← hφ₀_norm]
      exact tendsto_integral_of_tendstoUniformlyOn hAB ha hb ⟨hA₀, hab₀.le.trans hB₀⟩
        ⟨hA₀.trans hab₀.le, hB₀⟩ hsub_ev (hw₀.mul (hφ₀_cont.continuousOn.pow 2))
        (hw_ev.mono fun q hwc ↦ hwc.mul (hφ₀_cont.continuousOn.pow 2))
        (tendstoUniformlyOn_mul_right hAB hw₀ (hφ₀_cont.continuousOn.pow 2) hw_unif)
    have hquot := by simpa only [div_one] using hnum.div hden one_ne_zero
    intro ε hε
    filter_upwards [hreg_ev,
      hden.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hquot.eventually (Ioi_mem_nhds (by linarith only [hε] : lam₀ - ε < lam₀))] with
      q ⟨hlt, _, hpc, hrc, hwc, hpp, hwp⟩ hden_pos hq_gt
    exact hq_gt.trans_le ((div_le_iff₀ (by linarith only [hden_pos])).2
      (robinRayleighNumerator_le_robinPrincipalEigenvalue_of_contDiff (κa := κa q) (κb := κb q)
        hlt hpc hrc hwc hpp hwp hφ₀_c1))
  have hupper := robinPrincipalEigenvalue_upper_quot hab₀ hA₀ hB₀ hp₀ hp₀_pos hr₀ hw₀ hw₀_pos
    hpmin hwmin hrmax_nn ha hb hκa hκb hp_unif hr_unif hw_unif hp_ev_pos hw_ev_pos hr_ev_bd
    hreg_ev ((hlower 1 one_pos).mono fun _ h ↦ h.le)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hlower ε hε, hupper ε hε] with q hlow hup
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith only [hlow], by linarith only [hup]⟩

/-- Joint continuity of `(a, b, θ) ↦ ODE.robinPrincipalEigenvalue (p θ) (r θ) (w θ) a b (κa q)
(κb q)` on `{q : ℝ × ℝ × ℝ | q.1 < q.2.1 ∧ q.2.2 ∈ U}`. -/
theorem continuousOn_robinPrincipalEigenvalue_prod {U : Set ℝ}
    {p r w : ℝ → ℝ → ℝ} {κa κb : ℝ × ℝ × ℝ → ℝ}
    (hp_cont : ContinuousOn (fun q : ℝ × ℝ ↦ p q.1 q.2) (U ×ˢ univ))
    (hr_cont : ContinuousOn (fun q : ℝ × ℝ ↦ r q.1 q.2) (U ×ˢ univ))
    (hw_cont : ContinuousOn (fun q : ℝ × ℝ ↦ w q.1 q.2) (U ×ˢ univ))
    (hp_c1 : ∀ θ ∈ U, ContDiff ℝ 1 (p θ))
    (hp_pos : ∀ θ ∈ U, ∀ x : ℝ, 0 < p θ x)
    (hw_pos : ∀ θ ∈ U, ∀ x : ℝ, 0 < w θ x)
    (hκa_cont : ContinuousOn κa {q : ℝ × ℝ × ℝ | q.1 < q.2.1 ∧ q.2.2 ∈ U})
    (hκb_cont : ContinuousOn κb {q : ℝ × ℝ × ℝ | q.1 < q.2.1 ∧ q.2.2 ∈ U}) :
    ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦
        robinPrincipalEigenvalue (p q.2.2) (r q.2.2) (w q.2.2) q.1 q.2.1 (κa q) (κb q))
      {q : ℝ × ℝ × ℝ | q.1 < q.2.1 ∧ q.2.2 ∈ U} := by
  rintro ⟨a₀, b₀, θ₀⟩ ⟨hab₀, hθ₀⟩
  set S : Set (ℝ × ℝ × ℝ) := {q : ℝ × ℝ × ℝ | q.1 < q.2.1 ∧ q.2.2 ∈ U}
  have hθ_tend : Tendsto (fun q : ℝ × ℝ × ℝ ↦ q.2.2) (𝓝[S] (a₀, b₀, θ₀)) (𝓝[U] θ₀) :=
    ((continuous_snd.comp continuous_snd).continuousWithinAt).tendsto_nhdsWithin fun _ hq ↦ hq.2
  have ha_tend : Tendsto (fun q : ℝ × ℝ × ℝ ↦ q.1) (𝓝[S] (a₀, b₀, θ₀)) (𝓝 a₀) :=
    continuous_fst.continuousWithinAt
  have hb_tend : Tendsto (fun q : ℝ × ℝ × ℝ ↦ q.2.1) (𝓝[S] (a₀, b₀, θ₀)) (𝓝 b₀) :=
    (continuous_fst.comp continuous_snd).continuousWithinAt
  have hsub : ∀ᶠ q in 𝓝[S] (a₀, b₀, θ₀), a₀ - 1 ≤ q.1 ∧ q.2.1 ≤ b₀ + 1 :=
    (ha_tend.eventually (Ici_mem_nhds (by linarith only))).and
      (hb_tend.eventually (Iic_mem_nhds (by linarith only)))
  have hrw₀ : ∀ {g : ℝ → ℝ → ℝ}, ContinuousOn (fun q : ℝ × ℝ ↦ g q.1 q.2) (U ×ˢ univ) →
      ContinuousOn (g θ₀) (Icc (a₀ - 1) (b₀ + 1)) := fun hg ↦
    (hg.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ _ ↦ ⟨hθ₀, trivial⟩).mono (subset_univ _)
  refine tendsto_robinPrincipalEigenvalue (q₀ := (a₀, b₀, θ₀)) hab₀ (by linarith only)
    (by linarith only) (hp_c1 θ₀ hθ₀) (hp_pos θ₀ hθ₀) (hrw₀ hr_cont)
    (hrw₀ hw_cont) (fun x _ ↦ hw_pos θ₀ hθ₀ x) ha_tend hb_tend hsub
    (hκa_cont (a₀, b₀, θ₀) ⟨hab₀, hθ₀⟩) (hκb_cont (a₀, b₀, θ₀) ⟨hab₀, hθ₀⟩)
    (eventually_mem_nhdsWithin.mono fun q hq ↦ (hp_c1 q.2.2 hq.2).contDiffOn)
    (eventually_mem_nhdsWithin.mono fun q hq ↦
      hr_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ _ ↦ ⟨hq.2, trivial⟩)
    (eventually_mem_nhdsWithin.mono fun q hq ↦
      hw_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ _ ↦ ⟨hq.2, trivial⟩)
    (tendstoUniformlyOn_comp_tendsto hθ_tend (tendstoUniformlyOn_Icc_of_continuousOn hθ₀
      (hp_cont.mono (prod_mono Subset.rfl (subset_univ _)))))
    (tendstoUniformlyOn_comp_tendsto hθ_tend (tendstoUniformlyOn_Icc_of_continuousOn hθ₀
      (hr_cont.mono (prod_mono Subset.rfl (subset_univ _)))))
    (tendstoUniformlyOn_comp_tendsto hθ_tend (tendstoUniformlyOn_Icc_of_continuousOn hθ₀
      (hw_cont.mono (prod_mono Subset.rfl (subset_univ _)))))

private noncomputable def slMatCLM : ℝ × ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ Matrix.of fun i j ↦
        if i = 0 ∧ j = 1 then v.1 else if i = 1 ∧ j = 0 then -v.2 else 0
      map_add' := fun v w ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
      map_smul' := fun c v ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp }

private def matEntryCLM (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply j).comp (continuous_apply i)

private lemma robinPrincipalEigenfun_eq_propagator {A B : ℝ} (hAB : A ≤ B)
    {p' r' w' : ℝ → ℝ} {a' b' κa' κb' : ℝ} (hab : a' < b') (hsub : Icc a' b' ⊆ Icc A B)
    (hp : ContDiffOn ℝ 1 p' (Icc a' b')) (hr : ContinuousOn r' (Icc a' b'))
    (hw : ContinuousOn w' (Icc a' b')) (hp_pos : ∀ x ∈ Icc a' b', 0 < p' x)
    (hw_pos : ∀ x ∈ Icc a' b', 0 < w' x)
    {M_fun : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hM_cont : ContinuousOn M_fun (Icc A B))
    (hM_eq : ∀ x ∈ Icc A B,
      M_fun x = slMatCLM ((p' x)⁻¹,
        r' x - robinPrincipalEigenvalue p' r' w' a' b' κa' κb' * w' x)) :
    let P := fun x ↦ TauCeti.linearPropagator (TauCeti.extendIcc A B hAB M_fun) x a'
    let U := fun x ↦ P x 0 0 - κa' * P x 0 1
    let U₁ := fun x ↦ P x 1 0 - κa' * P x 1 1
    let φ' := robinPrincipalEigenfun p' r' w' a' b' κa' κb'
    0 < (∫ x in a'..b', w' x * U x ^ 2) ∧
    φ' a' = ((∫ x in a'..b', w' x * U x ^ 2)⁻¹).sqrt ∧
    ∀ x ∈ Icc a' b',
      φ' x = φ' a' * U x ∧ derivWithin φ' (Icc a' b') x = (φ' a' * U₁ x) / p' x := by
  intro P U U₁ φ'
  set lam' := robinPrincipalEigenvalue p' r' w' a' b' κa' κb'
  have hP_self : P a' = 1 :=
    TauCeti.linearPropagator_self (TauCeti.continuous_extendIcc_of_continuousOn hAB hM_cont) a'
  have hU_sol : IsSturmLiouvilleSolOn p' (fun x ↦ r' x - lam' * w' x) U U₁ (Icc a' b') := by
    rw [isSturmLiouvilleSolOn_iff]
    intro x hx
    have hP := TauCeti.hasDerivAt_linearPropagator_extendIcc_left hAB hM_cont (hsub hx) a'
    refine ⟨hp_pos x hx,
      (((matEntryCLM 0 0).hasFDerivAt.comp_hasDerivAt x hP).sub
        (((matEntryCLM 0 1).hasFDerivAt.comp_hasDerivAt x hP).const_mul
          κa')).hasDerivWithinAt.congr_deriv ?_,
      (((matEntryCLM 1 0).hasFDerivAt.comp_hasDerivAt x hP).sub
        (((matEntryCLM 1 1).hasFDerivAt.comp_hasDerivAt x hP).const_mul
          κa')).hasDerivWithinAt.congr_deriv ?_⟩
    · change (M_fun x * P x) 0 0 - κa' * (M_fun x * P x) 0 1 = U₁ x / p' x
      rw [hM_eq x (hsub hx)]
      simp only [U₁, slMatCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, div_eq_inv_mul]
      norm_num; ring
    · change (M_fun x * P x) 1 0 - κa' * (M_fun x * P x) 1 1 = -((r' x - lam' * w' x) * U x)
      rw [hM_eq x (hsub hx)]
      simp only [U, slMatCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
      norm_num; ring
  have heig := isRobinSturmLiouvilleEigenpair_robinPrincipal (κa := κa') (κb := κb')
    hab hp hr hw hp_pos hw_pos
  have ha_mem : a' ∈ Icc a' b' := left_mem_Icc.2 hab.le
  have hmatch : ∀ x ∈ Icc a' b',
      φ' x = φ' a' * U x ∧ p' x * derivWithin φ' (Icc a' b') x = φ' a' * U₁ x :=
    eq_on_Icc_of_isSturmLiouvilleSolOn hp.continuousOn (hr.sub (continuousOn_const.mul hw))
      (heig.isSturmLiouvilleSolOn hp hp_pos) (hU_sol.const_mul (φ' a')) ha_mem
      (by simp only [U, hP_self, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, sub_zero, mul_one])
      (by have hbc := heig.left_bc
          change p' a' * derivWithin φ' (Icc a' b') a' + κa' * φ' a' = 0 at hbc
          simp only [U₁, hP_self, Matrix.one_apply_eq,
            Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), zero_sub]
          linarith only [hbc])
  have hnorm := integral_robinPrincipalEigenfun_sq (κa := κa') (κb := κb')
    hab hp hr hw hp_pos hw_pos
  have hI_eq : φ' a' ^ 2 * ∫ x in a'..b', w' x * U x ^ 2 = 1 := by
    have hcongr : ∫ x in a'..b', w' x * φ' x ^ 2 =
        ∫ x in a'..b', φ' a' ^ 2 * (w' x * U x ^ 2) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [(hmatch x (uIcc_of_le hab.le ▸ hx)).1]; ring
    rwa [hcongr, intervalIntegral.integral_const_mul] at hnorm
  have hca_pos := robinPrincipalEigenfun_pos (κa := κa') (κb := κb') hab hp hr hw hp_pos hw_pos
    a' ha_mem
  have hI_pos : 0 < ∫ x in a'..b', w' x * U x ^ 2 := by
    by_contra hle; push Not at hle
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (φ' a')) hle, hI_eq]
  have hca_eq : φ' a' = ((∫ x in a'..b', w' x * U x ^ 2)⁻¹).sqrt := by
    have hinv : (∫ x in a'..b', w' x * U x ^ 2)⁻¹ = φ' a' ^ 2 := by
      field_simp [hI_pos.ne']; linarith only [hI_eq]
    rw [hinv, Real.sqrt_sq hca_pos.le]
  refine ⟨hI_pos, hca_eq, fun x hx ↦ ⟨(hmatch x hx).1, ?_⟩⟩
  have h2 := (hmatch x hx).2
  field_simp [(hp_pos x hx).ne']; linarith only [h2]

/-- **Uniform convergence of the principal Robin eigenfunction and its derivative** under
simultaneous variations of `(p, r, w, a, b, κa, κb)` along a filter `F` converging to `q₀`.
On the moving interval `[a q, b q]`, both `φ_q` and its within-interval derivative converge
uniformly to `φ₀ ∘ Set.projIcc (a q₀) (b q₀) _` and
`(deriv φ₀) ∘ Set.projIcc (a q₀) (b q₀) _`. -/
theorem tendsto_robinPrincipalEigenfun_uniform {P : Type*} {F : Filter P} {q₀ : P}
    {p r w : P → ℝ → ℝ} {κa κb a b : P → ℝ} {A B : ℝ}
    (hab₀ : a q₀ < b q₀) (hA₀ : A ≤ a q₀) (hB₀ : b q₀ ≤ B)
    (hp₀ : ContDiff ℝ 1 (p q₀)) (hp₀_pos : ∀ x : ℝ, 0 < p q₀ x)
    (hr₀ : ContinuousOn (r q₀) (Icc A B)) (hw₀ : ContinuousOn (w q₀) (Icc A B))
    (hw₀_pos : ∀ x ∈ Icc A B, 0 < w q₀ x)
    (ha : Tendsto a F (𝓝 (a q₀))) (hb : Tendsto b F (𝓝 (b q₀)))
    (hsub : ∀ᶠ q in F, A ≤ a q ∧ b q ≤ B)
    (hκa : Tendsto κa F (𝓝 (κa q₀))) (hκb : Tendsto κb F (𝓝 (κb q₀)))
    (hp_ev : ∀ᶠ q in F, ContDiffOn ℝ 1 (p q) (Icc A B))
    (hr_ev : ∀ᶠ q in F, ContinuousOn (r q) (Icc A B))
    (hw_ev : ∀ᶠ q in F, ContinuousOn (w q) (Icc A B))
    (hp_unif : TendstoUniformlyOn p (p q₀) F (Icc A B))
    (hr_unif : TendstoUniformlyOn r (r q₀) F (Icc A B))
    (hw_unif : TendstoUniformlyOn w (w q₀) F (Icc A B)) :
    ∀ ε > 0, ∀ᶠ q in F, ∀ x ∈ Icc (a q) (b q),
      |robinPrincipalEigenfun (p q) (r q) (w q) (a q) (b q) (κa q) (κb q) x -
          robinPrincipalEigenfun (p q₀) (r q₀) (w q₀) (a q₀) (b q₀) (κa q₀) (κb q₀)
            (Set.projIcc (a q₀) (b q₀) hab₀.le x)| < ε ∧
      |derivWithin (robinPrincipalEigenfun (p q) (r q) (w q) (a q) (b q) (κa q) (κb q))
            (Icc (a q) (b q)) x -
          deriv (robinPrincipalEigenfun (p q₀) (r q₀) (w q₀) (a q₀) (b q₀) (κa q₀) (κb q₀))
            (Set.projIcc (a q₀) (b q₀) hab₀.le x)| < ε := by
  have hAB : A ≤ B := hA₀.trans (hab₀.le.trans hB₀)
  have hsub₀ : Icc (a q₀) (b q₀) ⊆ Icc A B := Icc_subset_Icc hA₀ hB₀
  set lam : P → ℝ := fun q ↦ robinPrincipalEigenvalue (p q) (r q) (w q) (a q) (b q) (κa q) (κb q)
  set φ : P → ℝ → ℝ := fun q ↦ robinPrincipalEigenfun (p q) (r q) (w q) (a q) (b q) (κa q) (κb q)
  set φ₀ : ℝ → ℝ := φ q₀
  have hlam : Tendsto lam F (𝓝 (lam q₀)) :=
    tendsto_robinPrincipalEigenvalue hab₀ hA₀ hB₀ hp₀ hp₀_pos hr₀ hw₀ hw₀_pos
      ha hb hsub hκa hκb hp_ev hr_ev hw_ev hp_unif hr_unif hw_unif
  obtain ⟨xp, _, hxp_min⟩ := isCompact_Icc.exists_isMinOn ⟨A, left_mem_Icc.2 hAB⟩
    (hp₀.continuous.continuousOn (s := Icc A B))
  have hp₀_min : 0 < p q₀ xp := hp₀_pos xp
  obtain ⟨pmin, hpmin, hp_ev_pos⟩ := eventually_uniform_pos_on_Icc hAB
    hp₀.continuous.continuousOn (fun x _ ↦ hp₀_pos x) hp_unif
  obtain ⟨wmin, hwmin, hw_ev_pos⟩ := eventually_uniform_pos_on_Icc hAB hw₀ hw₀_pos hw_unif
  obtain ⟨Mw, hMw_nn, hMw_bd⟩ := exists_bound_abs_on_Icc hAB hw₀
  have hinv_unif := tendstoUniformlyOn_inv hp₀_min (fun x hx ↦ hxp_min hx) hp_unif
  set M_raw : P → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun q x ↦ slMatCLM ((p q x)⁻¹, r q x - lam q * w q x)
  have hM_raw_unif : TendstoUniformlyOn M_raw (M_raw q₀) F (Icc A B) :=
    slMatCLM.uniformContinuous.comp_tendstoUniformlyOn (tendstoUniformlyOn_prodMk hinv_unif
      (hr_unif.sub (tendstoUniformlyOn_const_mul hMw_nn hMw_bd hlam hw_unif)))
  have hM₀_cont : ContinuousOn (M_raw q₀) (Icc A B) :=
    slMatCLM.continuous.comp_continuousOn
      ((hp₀.continuous.continuousOn.inv₀ fun x _ ↦ (hp₀_pos x).ne').prodMk
        (hr₀.sub (continuousOn_const.mul hw₀)))
  let M₀ : C(Icc A B, Matrix (Fin 2) (Fin 2) ℝ) := ⟨fun x ↦ M_raw q₀ x.val, hM₀_cont.domRestrict⟩
  classical
  let M : P → C(Icc A B, Matrix (Fin 2) (Fin 2) ℝ) := fun q ↦
    if h : ContinuousOn (M_raw q) (Icc A B) then ⟨fun x ↦ M_raw q x.val, h.domRestrict⟩ else M₀
  have hM_cont_ev : ∀ᶠ q in F, ContinuousOn (M_raw q) (Icc A B) := by
    filter_upwards [hp_ev, hr_ev, hw_ev, hp_ev_pos] with q hpc hrc hwc hpp
    exact slMatCLM.continuous.comp_continuousOn
      ((hpc.continuousOn.inv₀ fun x hx ↦ (hpmin.trans_le (hpp x hx)).ne').prodMk
        (hrc.sub (continuousOn_const.mul hwc)))
  have hM_tend : Tendsto M F (𝓝 M₀) := by
    refine ContinuousMap.tendsto_iff_tendstoUniformly.2
      (Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_)
    filter_upwards [hM_cont_ev, (Metric.tendstoUniformlyOn_iff.1 hM_raw_unif) ε hε] with
      q hqc hq x
    change dist (M₀ x) (M q x) < ε; dsimp only [M]; rw [dite_eq_left hqc]; exact hq x.val x.property
  let G : C(Icc A B, Matrix (Fin 2) (Fin 2) ℝ) × ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun y x ↦ TauCeti.linearPropagator
      (TauCeti.extendIcc A B hAB (fun t ↦ y.1 (Set.projIcc A B hAB t))) x y.2
  have hG_cont : ContinuousOn (fun z : (C(Icc A B, Matrix (Fin 2) (Fin 2) ℝ) × ℝ) × ℝ ↦
      G z.1 z.2) (univ ×ˢ Icc A B) := by
    have hcoeff : ContinuousOn (fun z : C(Icc A B, Matrix (Fin 2) (Fin 2) ℝ) × ℝ ↦
        z.1 (Set.projIcc A B hAB z.2)) (univ ×ˢ Icc A B) :=
      (continuous_eval.comp (continuous_fst.prodMk
        ((continuous_projIcc : Continuous (Set.projIcc A B hAB)).comp
          continuous_snd))).continuousOn
    have hprop := TauCeti.continuousOn_parametric_linearPropagator_extendIcc
      (U := (univ : Set (C(Icc A B, Matrix (Fin 2) (Fin 2) ℝ))))
      (M := fun y t ↦ y (Set.projIcc A B hAB t)) hAB hcoeff
    exact hprop.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).continuousOn
      fun _ _ ↦ ⟨trivial, trivial⟩
  have hG_unif_0 := tendstoUniformlyOn_Icc_of_continuousOn (mem_univ (M₀, a q₀)) hG_cont
  rw [nhdsWithin_univ] at hG_unif_0
  have hG_unif := tendstoUniformlyOn_comp_tendsto (hM_tend.prodMk_nhds ha) hG_unif_0
  have hG₀_cont : ContinuousOn (G (M₀, a q₀)) (Icc A B) :=
    hG_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨trivial, hx⟩
  set U : P → ℝ → ℝ := fun q x ↦ G (M q, a q) x 0 0 - κa q * G (M q, a q) x 0 1
  set U₁ : P → ℝ → ℝ := fun q x ↦ G (M q, a q) x 1 0 - κa q * G (M q, a q) x 1 1
  set U₀ : ℝ → ℝ := fun x ↦ G (M₀, a q₀) x 0 0 - κa q₀ * G (M₀, a q₀) x 0 1
  set U₁₀ : ℝ → ℝ := fun x ↦ G (M₀, a q₀) x 1 0 - κa q₀ * G (M₀, a q₀) x 1 1
  have hentry_unif : ∀ i j : Fin 2, TendstoUniformlyOn (fun q x ↦ G (M q, a q) x i j)
      (fun x ↦ G (M₀, a q₀) x i j) F (Icc A B) :=
    fun i j ↦ (matEntryCLM i j).uniformContinuous.comp_tendstoUniformlyOn hG_unif
  have hentry_cont : ∀ i j : Fin 2, ContinuousOn (fun x ↦ G (M₀, a q₀) x i j) (Icc A B) :=
    fun i j ↦ (matEntryCLM i j).continuous.comp_continuousOn hG₀_cont
  obtain ⟨M01, hM01_nn, hM01_bd⟩ := exists_bound_abs_on_Icc hAB (hentry_cont 0 1)
  obtain ⟨M11, hM11_nn, hM11_bd⟩ := exists_bound_abs_on_Icc hAB (hentry_cont 1 1)
  have hU_unif : TendstoUniformlyOn U U₀ F (Icc A B) := (hentry_unif 0 0).sub
    (tendstoUniformlyOn_const_mul hM01_nn hM01_bd hκa (hentry_unif 0 1))
  have hU₁_unif : TendstoUniformlyOn U₁ U₁₀ F (Icc A B) := (hentry_unif 1 0).sub
    (tendstoUniformlyOn_const_mul hM11_nn hM11_bd hκa (hentry_unif 1 1))
  have hU₀_cont : ContinuousOn U₀ (Icc A B) :=
    (hentry_cont 0 0).sub ((continuousOn_const (c := κa q₀)).mul (hentry_cont 0 1))
  have hU₁₀_cont : ContinuousOn U₁₀ (Icc A B) :=
    (hentry_cont 1 0).sub ((continuousOn_const (c := κa q₀)).mul (hentry_cont 1 1))
  have hprop₀ := robinPrincipalEigenfun_eq_propagator (κa' := κa q₀) (κb' := κb q₀) hAB hab₀
    hsub₀ hp₀.contDiffOn (hr₀.mono hsub₀) (hw₀.mono hsub₀) (fun x _ ↦ hp₀_pos x)
    (fun x hx ↦ hw₀_pos x (hsub₀ hx)) (M_fun := fun t ↦ M₀ (Set.projIcc A B hAB t))
    (M₀.continuous.comp continuous_projIcc).continuousOn
    (fun x hx ↦ by simp only [Set.projIcc_of_mem hAB hx]; dsimp only [M₀, M_raw, lam]; rfl)
  have hab_lt_ev : ∀ᶠ q in F, a q < b q :=
    ((ha.eventually (Iio_mem_nhds (by linarith only [hab₀] : a q₀ < (a q₀ + b q₀) / 2))).and
      (hb.eventually (Ioi_mem_nhds (by linarith only [hab₀] :
        (a q₀ + b q₀) / 2 < b q₀)))).mono fun _ h ↦ h.1.trans h.2
  have hsub_ab_ev : ∀ᶠ q in F, a q ∈ Icc A B ∧ b q ∈ Icc A B :=
    (hsub.and hab_lt_ev).mono fun _ ⟨⟨hAq, hqB⟩, hlt⟩ ↦
      ⟨⟨hAq, hlt.le.trans hqB⟩, ⟨hAq.trans hlt.le, hqB⟩⟩
  have hprop_ev : ∀ᶠ q in F, a q < b q ∧ Icc (a q) (b q) ⊆ Icc A B ∧
      φ q (a q) = ((∫ x in a q..b q, w q x * U q x ^ 2)⁻¹).sqrt ∧ ∀ x ∈ Icc (a q) (b q),
        φ q x = φ q (a q) * U q x ∧
        derivWithin (φ q) (Icc (a q) (b q)) x = (φ q (a q) * U₁ q x) / p q x := by
    filter_upwards [hab_lt_ev, hsub, hp_ev, hr_ev, hw_ev, hp_ev_pos, hw_ev_pos, hM_cont_ev] with
      q hlt ⟨hAq, hqB⟩ hpc hrc hwc hpp hwp hMc
    have hss := Icc_subset_Icc hAq hqB
    have hpr := robinPrincipalEigenfun_eq_propagator (κa' := κa q) (κb' := κb q) hAB hlt hss
      (hpc.mono hss) (hrc.mono hss) (hwc.mono hss) (fun x hx ↦ hpmin.trans_le (hpp x (hss hx)))
      (fun x hx ↦ hwmin.trans_le (hwp x (hss hx))) (M_fun := fun t ↦ M q (Set.projIcc A B hAB t))
      ((M q).continuous.comp continuous_projIcc).continuousOn (fun x hx ↦ by
        simp only [Set.projIcc_of_mem hAB hx]; dsimp only [M]; rw [dite_eq_left hMc]
        dsimp only [M_raw, lam]; rfl)
    exact ⟨hlt, hss, hpr.2.1, hpr.2.2⟩
  have hc_tend : Tendsto (fun q ↦ φ q (a q)) F (𝓝 (φ₀ (a q₀))) := by
    obtain ⟨MU, hMU_nn, hMU_bd⟩ := exists_bound_abs_on_Icc hAB hU₀_cont
    have hU2_unif : TendstoUniformlyOn (fun q x ↦ U q x ^ 2) (fun x ↦ U₀ x ^ 2) F (Icc A B) := by
      simpa only [sq] using
        tendstoUniformlyOn_mul_bounded hMU_nn hMU_nn hMU_bd hMU_bd hU_unif hU_unif
    obtain ⟨MU2, hMU2_nn, hMU2_bd⟩ := exists_bound_abs_on_Icc hAB (hU₀_cont.pow 2)
    have hU_cont_ev : ∀ᶠ q in F, ContinuousOn (U q) (Icc A B) := hM_cont_ev.mono fun q _ ↦
      have hGq := hG_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ ⟨trivial, hx⟩
      ((matEntryCLM 0 0).continuous.comp_continuousOn hGq).sub
        (continuousOn_const.mul ((matEntryCLM 0 1).continuous.comp_continuousOn hGq))
    have hI_tend := tendsto_integral_of_tendstoUniformlyOn hAB ha hb ⟨hA₀, hab₀.le.trans hB₀⟩
      ⟨hA₀.trans hab₀.le, hB₀⟩ hsub_ab_ev (hw₀.mul (hU₀_cont.pow 2))
      (by filter_upwards [hw_ev, hU_cont_ev] with q hwc hUc; exact hwc.mul (hUc.pow 2))
      (tendstoUniformlyOn_mul_bounded hMw_nn hMU2_nn hMw_bd hMU2_bd hw_unif hU2_unif)
    have hsqrt_tend := Real.continuous_sqrt.continuousAt.tendsto.comp (hI_tend.inv₀ hprop₀.1.ne')
    have hca₀ : φ₀ (a q₀) = ((∫ x in a q₀..b q₀, w q₀ x * U₀ x ^ 2)⁻¹).sqrt := hprop₀.2.1
    dsimp only [Pi.mul_apply, Pi.pow_apply] at hsqrt_tend
    rw [← hca₀] at hsqrt_tend
    exact hsqrt_tend.congr' (hprop_ev.mono fun q hq ↦ hq.2.2.1.symm)
  set ψ₀ : ℝ → ℝ := fun x ↦ φ₀ (a q₀) * U₀ x
  set dψ₀ : ℝ → ℝ := fun x ↦ (φ₀ (a q₀) * U₁₀ x) / p q₀ x
  obtain ⟨MU₀, hMU₀_nn, hMU₀_bd⟩ := exists_bound_abs_on_Icc hAB hU₀_cont
  obtain ⟨MU₁₀, hMU₁₀_nn, hMU₁₀_bd⟩ := exists_bound_abs_on_Icc hAB hU₁₀_cont
  have hψ_unif := tendstoUniformlyOn_const_mul hMU₀_nn hMU₀_bd hc_tend hU_unif
  have hdψ_unif :
      TendstoUniformlyOn (fun q x ↦ (φ q (a q) * U₁ q x) / p q x) dψ₀ F (Icc A B) := by
    have h1 := tendstoUniformlyOn_mul_bounded (mul_nonneg (abs_nonneg _) hMU₁₀_nn)
      (inv_nonneg.2 hp₀_min.le)
      (fun x hx ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hMU₁₀_bd x hx) (abs_nonneg _))
      (fun x hx ↦ by
        rw [abs_of_pos (inv_pos.2 (hp₀_pos x))]; exact inv_anti₀ hp₀_min (hxp_min hx))
      (tendstoUniformlyOn_const_mul hMU₁₀_nn hMU₁₀_bd hc_tend hU₁_unif) hinv_unif
    dsimp only [dψ₀]; simpa only [div_eq_mul_inv] using h1
  have hφ₀_diff : Differentiable ℝ φ₀ :=
    (contDiff_two_robinPrincipalEigenfun hab₀ hp₀ (hr₀.mono hsub₀) (hw₀.mono hsub₀) hp₀_pos
      fun x hx ↦ hw₀_pos x (hsub₀ hx)).differentiable (by norm_num)
  have hψ₀_eq : ∀ y ∈ Icc (a q₀) (b q₀), ψ₀ y = φ₀ y ∧ dψ₀ y = deriv φ₀ y := fun y hy ↦
    ⟨(hprop₀.2.2 y hy).1.symm, by
      rw [← (hφ₀_diff y).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab₀ y hy)]
      exact (hprop₀.2.2 y hy).2.symm⟩
  intro ε hε
  obtain ⟨δ₁, hδ₁, huc₁⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous
      ((continuousOn_const (c := φ₀ (a q₀))).mul hU₀_cont)) (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, huc₂⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (((continuousOn_const (c := φ₀ (a q₀))).mul hU₁₀_cont).div hp₀.continuous.continuousOn
        fun x _ ↦ (hp₀_pos x).ne')) (ε / 2) (half_pos hε)
  have hab_close : ∀ᶠ q in F, |a q - a q₀| + |b q - b q₀| < min δ₁ δ₂ := by
    filter_upwards [ha.eventually (Metric.ball_mem_nhds (a q₀) (half_pos (lt_min hδ₁ hδ₂))),
      hb.eventually (Metric.ball_mem_nhds (b q₀) (half_pos (lt_min hδ₁ hδ₂)))] with q hqa hqb
    rw [Real.dist_eq] at hqa hqb; linarith only [hqa, hqb]
  filter_upwards [hprop_ev, hab_close,
    (Metric.tendstoUniformlyOn_iff.1 hψ_unif) (ε / 2) (half_pos hε),
    (Metric.tendstoUniformlyOn_iff.1 hdψ_unif) (ε / 2) (half_pos hε)] with
    q ⟨_, hss, _, hmatch_q⟩ h_close hψq hdψq x hx
  set y : ℝ := (Set.projIcc (a q₀) (b q₀) hab₀.le x : ℝ)
  have hy_icc : y ∈ Icc (a q₀) (b q₀) := (Set.projIcc (a q₀) (b q₀) hab₀.le x).property
  have hxy_dist : dist x y < min δ₁ δ₂ := by
    have hle : |x - y| ≤ |a q - a q₀| + |b q - b q₀| := by
      rcases le_total x (a q₀) with hxa | hax
      · rw [show y = a q₀ from congrArg Subtype.val (Set.projIcc_of_le_left hab₀.le hxa),
          abs_of_nonpos (sub_nonpos.2 hxa), neg_sub]
        linarith only [hx.1, (abs_sub_comm (a q) (a q₀) ▸ le_abs_self (a q₀ - a q)),
          abs_nonneg (b q - b q₀)]
      · rcases le_total (b q₀) x with hbx | hxb
        · rw [show y = b q₀ from congrArg Subtype.val (Set.projIcc_of_right_le hab₀.le hbx),
            abs_of_nonneg (sub_nonneg.2 hbx)]
          linarith only [hx.2, le_abs_self (b q - b q₀), abs_nonneg (a q - a q₀)]
        · rw [show y = x from congrArg Subtype.val (Set.projIcc_of_mem hab₀.le ⟨hax, hxb⟩),
            sub_self, abs_zero]; positivity
    rw [Real.dist_eq]; exact hle.trans_lt h_close
  have hu1 := huc₁ x (hss hx) y (hsub₀ hy_icc) (hxy_dist.trans_le (min_le_left _ _))
  have hu2 := huc₂ x (hss hx) y (hsub₀ hy_icc) (hxy_dist.trans_le (min_le_right _ _))
  have hq1 := hψq x (hss hx); have hq2 := hdψq x (hss hx)
  rw [Real.dist_eq] at hu1 hu2 hq1 hq2; dsimp only [Pi.mul_apply, Pi.div_apply] at hu1 hu2
  change |φ q x - φ₀ y| < ε ∧ |derivWithin (φ q) (Icc (a q) (b q)) x - deriv φ₀ y| < ε
  rw [(hmatch_q x hx).1, (hmatch_q x hx).2, ← (hψ₀_eq y hy_icc).1, ← (hψ₀_eq y hy_icc).2]
  rw [abs_sub_comm] at hq1 hq2
  exact ⟨(abs_sub_le _ (ψ₀ x) _).trans_lt (by linarith only [hq1, hu1]),
    (abs_sub_le _ (dψ₀ x) _).trans_lt (by linarith only [hq2, hu2])⟩

/-- **Uniform convergence on a fixed interval `[a, b]`** of the principal Robin eigenfunction
and its within-interval derivative under variations of `(p, r, w, κa, κb)`. -/
theorem tendstoUniformlyOn_robinPrincipalEigenfun {P : Type*} {F : Filter P} {q₀ : P}
    {p r w : P → ℝ → ℝ} {κa κb : P → ℝ} {a b : ℝ} (hab : a < b)
    (hp₀ : ContDiff ℝ 1 (p q₀)) (hp₀_pos : ∀ x : ℝ, 0 < p q₀ x)
    (hr₀ : ContinuousOn (r q₀) (Icc a b)) (hw₀ : ContinuousOn (w q₀) (Icc a b))
    (hw₀_pos : ∀ x ∈ Icc a b, 0 < w q₀ x)
    (hκa : Tendsto κa F (𝓝 (κa q₀))) (hκb : Tendsto κb F (𝓝 (κb q₀)))
    (hp_ev : ∀ᶠ q in F, ContDiffOn ℝ 1 (p q) (Icc a b))
    (hr_ev : ∀ᶠ q in F, ContinuousOn (r q) (Icc a b))
    (hw_ev : ∀ᶠ q in F, ContinuousOn (w q) (Icc a b))
    (hp_unif : TendstoUniformlyOn p (p q₀) F (Icc a b))
    (hr_unif : TendstoUniformlyOn r (r q₀) F (Icc a b))
    (hw_unif : TendstoUniformlyOn w (w q₀) F (Icc a b)) :
    TendstoUniformlyOn
        (fun q x ↦ robinPrincipalEigenfun (p q) (r q) (w q) a b (κa q) (κb q) x)
        (robinPrincipalEigenfun (p q₀) (r q₀) (w q₀) a b (κa q₀) (κb q₀)) F (Icc a b) ∧
      TendstoUniformlyOn
        (fun q x ↦ derivWithin
          (robinPrincipalEigenfun (p q) (r q) (w q) a b (κa q) (κb q)) (Icc a b) x)
        (deriv (robinPrincipalEigenfun (p q₀) (r q₀) (w q₀) a b (κa q₀) (κb q₀)))
        F (Icc a b) := by
  have hunif := tendsto_robinPrincipalEigenfun_uniform (a := fun _ ↦ a) (b := fun _ ↦ b)
    hab le_rfl le_rfl hp₀ hp₀_pos hr₀ hw₀ hw₀_pos tendsto_const_nhds tendsto_const_nhds
    (Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩) hκa hκb hp_ev hr_ev hw_ev
    hp_unif hr_unif hw_unif
  rw [Metric.tendstoUniformlyOn_iff, Metric.tendstoUniformlyOn_iff]
  refine ⟨fun ε hε ↦ (hunif ε hε).mono fun q hq x hx ↦ ?_,
      fun ε hε ↦ (hunif ε hε).mono fun q hq x hx ↦ ?_⟩ <;>
  · have hpr : (Set.projIcc a b hab.le x : ℝ) = x :=
      congrArg Subtype.val (Set.projIcc_of_mem hab.le hx)
    first
    | simpa only [Real.dist_eq, abs_sub_comm, hpr] using (hq x hx).1
    | simpa only [Real.dist_eq, abs_sub_comm, hpr] using (hq x hx).2

end Continuity

end ODE
