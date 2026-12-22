module

public import PaperLib.Analysis.ODE.RobinSturmLiouville.ParameterContinuity
public import PaperLib.Analysis.ODE.RobinSturmLiouville.PrincipalEigenpair
public import PaperLib.Analysis.ODE.RobinSturmLiouville.Eigenpair

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Kong–Zettl Boundary Derivatives and Joint $C^1$ Regularity of Principal Robin Eigenvalues

This module establishes the exact Kong–Zettl endpoint and coefficient/parameter derivative
formulas for the canonical principal Robin Sturm–Liouville eigenvalue
`ODE.robinPrincipalEigenvalue` and proves joint $C^1$ regularity in `(a, b, θ)` together with
boundary parameters `(κa, κb)`, alongside closed-form Neumann and hyperbolic-cosine Robin
examples and boundary-degeneracy (`a = b`) counterexamples.

## Main declarations

* `ODE.hasDerivAt_robinPrincipalEigenvalue_left`, `ODE.hasDerivAt_robinPrincipalEigenvalue_right`:
  exact Kong–Zettl left- and right-endpoint derivatives of `ODE.robinPrincipalEigenvalue`
  (including endpoint-dependent Robin parameters).
* `ODE.hasDerivAt_robinPrincipalEigenvalue_param`: exact Hellmann–Feynman / Kong–Zettl
  parameter derivative with respect to `(p, r, w, κa, κb)` on a fixed interval `[a, b]`.
* `ODE.hasFDerivAt_robinPrincipalEigenvalue_prod`,
  `ODE.contDiffOn_robinPrincipalEigenvalue_prod`: joint Fréchet differentiability and $C^1$
  regularity of
  `(a, b, θ) ↦ ODE.robinPrincipalEigenvalue (p θ) (r θ) (w θ) a b (κa q) (κb q)` on
  `{q : ℝ × ℝ × ℝ | q.1 < q.2.1 ∧ q.2.2 ∈ U}`.
* `ODE.hasDerivAt_robinPrincipalEigenvalue_const_neumann_param`,
  `ODE.hasDerivAt_robinPrincipalEigenvalue_const_neumann_left`,
  `ODE.hasDerivAt_robinPrincipalEigenvalue_const_neumann_right`,
  `ODE.deriv_robinPrincipalEigenvalue_cosh_robin_left`,
  `ODE.robinPrincipalEigenvalue_cosh_robin_left_pos`,
  `ODE.not_continuousAt_robinPrincipalEigenvalue_left_endpoint`,
  `ODE.not_differentiableAt_robinPrincipalEigenvalue_left_endpoint`: explicit closed-form
  examples and boundary-degeneracy counterexamples.

## References

* Justin Gwee, Mihail Zervos, *A Risk-Sensitive Ergodic Singular Stochastic Control Problem*,
  arXiv:2509.09835 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff Topology

namespace ODE

/-! ### 1. Analytical and Calculus Helpers -/

section Helpers

private lemma hasDerivAt_of_tendsto_Ioi_Iio {f : ℝ → ℝ} {L x₀ : ℝ}
    (hgt : Tendsto (slope f x₀) (𝓝[>] x₀) (𝓝 L))
    (hlt : Tendsto (slope f x₀) (𝓝[<] x₀) (𝓝 L)) :
    HasDerivAt f L x₀ := by
  rw [hasDerivAt_iff_tendsto_slope, show (𝓝[≠] x₀) = 𝓝[<] x₀ ⊔ 𝓝[>] x₀ by
    rw [← nhdsWithin_union]; congr 1; ext y; exact ne_iff_lt_or_gt]
  exact hlt.sup hgt

private lemma tendstoUniformlyOn_const_self {P : Type*} {F : Filter P} {s : Set ℝ} {f : ℝ → ℝ} :
    TendstoUniformlyOn (fun _ ↦ f) f F s :=
  Metric.tendstoUniformlyOn_iff.2 fun _ hε ↦
    Eventually.of_forall fun _ _ _ ↦ by simpa only [dist_self] using hε

private lemma tendsto_of_eq_limit {α β : Type*} [TopologicalSpace β] {f : α → β} {l : Filter α}
    {b₁ b₂ : β} (h : Tendsto f l (𝓝 b₁)) (heq : b₁ = b₂) : Tendsto f l (𝓝 b₂) := heq ▸ h

private lemma global_deriv_eq_of_robinPrincipal {p r w : ℝ → ℝ} {a b κa κb : ℝ}
    (hab : a < b) (hp : ContDiff ℝ 1 p) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x : ℝ, 0 < p x)
    (hw_pos : ∀ x ∈ Icc a b, 0 < w x) :
    let lam₀ := robinPrincipalEigenvalue p r w a b κa κb
    let φ₀ := robinPrincipalEigenfun p r w a b κa κb
    (∀ x : ℝ, HasDerivAt φ₀ (deriv φ₀ x) x) ∧
    (∀ x ∈ Icc a b, HasDerivAt (fun y ↦ p y * deriv φ₀ y) (-((r x - lam₀ * w x) * φ₀ x)) x) ∧
    p a * deriv φ₀ a + κa * φ₀ a = 0 ∧ p b * deriv φ₀ b - κb * φ₀ b = 0 ∧
    (∀ x ∈ Icc a b, derivWithin φ₀ (Icc a b) x = deriv φ₀ x) := by
  intro lam₀ φ₀
  have hφ₀_c2 : ContDiff ℝ 2 φ₀ := contDiff_two_robinPrincipalEigenfun hab hp hr hw hp_pos hw_pos
  have hφ₀_diff : Differentiable ℝ φ₀ := hφ₀_c2.differentiable two_ne_zero
  have hpu_diff : Differentiable ℝ (fun y ↦ p y * deriv φ₀ y) :=
    (hp.mul ((contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).1 hφ₀_c2).2.2).differentiable one_ne_zero
  have hiff := (isRobinSturmLiouvilleEigenpair_iff_deriv hab hp hφ₀_c2).1
    (isRobinSturmLiouvilleEigenpair_robinPrincipal (κa := κa) (κb := κb)
      hab hp.contDiffOn hr hw (fun x _ ↦ hp_pos x) hw_pos)
  refine ⟨fun x ↦ (hφ₀_diff x).hasDerivAt, fun x hx ↦
    (hpu_diff x).hasDerivAt.congr_deriv (by linarith only [hiff.1 x hx]), hiff.2.1, hiff.2.2,
    fun x hx ↦ (hφ₀_diff x).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x hx)⟩

private lemma integral_eq_sub_of_hasDerivWithinAt_Icc {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hf' : ContinuousOn f' (Icc a b)) : ∫ x in a..b, f' x = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    (fun x hx ↦ (hf x hx).continuousWithinAt)
    (fun x hx ↦ ((hf x (Ioo_subset_Icc_self hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt) (hf'.intervalIntegrable_of_Icc hab)

private lemma exists_bound_abs_on_Icc {A B : ℝ} (hAB : A ≤ B) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc A B)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc A B, |g x| ≤ M :=
  let ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn ⟨A, left_mem_Icc.2 hAB⟩
    (continuous_abs.comp_continuousOn hg)
  ⟨|g x₀|, abs_nonneg _, fun _ hx ↦ hx₀ hx⟩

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

private lemma eventually_Icc_ball_left {g : ℝ → ℝ} {a₀ : ℝ} (hg : ContinuousAt g a₀) :
    ∀ ε > 0, ∀ᶠ a in 𝓝[<] a₀, ∀ x ∈ Icc a a₀, |g x - g a₀| < ε := fun ε hε ↦ by
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.1 hg ε hε
  refine eventually_nhdsWithin_iff.2
    (Metric.eventually_nhds_iff.2 ⟨r, hr_pos, fun a ha _ x hx ↦ ?_⟩)
  rw [Real.dist_eq] at ha
  have hdist : dist x a₀ < r := by
    rw [Real.dist_eq]
    exact (abs_le.2 ⟨by linarith only [hx.1, abs_sub_comm a a₀, neg_le_abs (a - a₀)],
      by linarith only [hx.2, abs_nonneg (a - a₀)]⟩).trans_lt ha
  simpa only [Real.dist_eq] using hr hdist

private lemma eventually_Icc_mul {P : Type*} {F : Filter P} (u v : P → ℝ)
    {A B M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) {f g : P → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hsub : ∀ᶠ q in F, Icc (u q) (v q) ⊆ Icc A B)
    (hf_bd : ∀ x ∈ Icc A B, |f₀ x| ≤ M₁) (hg_bd : ∀ x ∈ Icc A B, |g₀ x| ≤ M₂)
    (hf : ∀ ε > 0, ∀ᶠ q in F, ∀ x ∈ Icc (u q) (v q), |f q x - f₀ x| < ε)
    (hg : ∀ ε > 0, ∀ᶠ q in F, ∀ x ∈ Icc (u q) (v q), |g q x - g₀ x| < ε) :
    ∀ ε > 0, ∀ᶠ q in F, ∀ x ∈ Icc (u q) (v q), |f q x * g q x - f₀ x * g₀ x| < ε := fun ε hε ↦ by
  have hf0 : 0 < M₁ + 1 := by positivity
  have hg0 : 0 < M₂ + 1 := by positivity
  filter_upwards [hsub, hf (ε / (2 * (M₂ + 1))) (by positivity),
    hg (min 1 (ε / (2 * (M₁ + 1)))) (lt_min one_pos (by positivity))] with q hss hfq hgq x hx
  have hgx : |g q x| ≤ M₂ + 1 := by
    have := abs_add_le (g₀ x) (g q x - g₀ x); rw [add_sub_cancel] at this
    linarith only [this, hg_bd x (hss hx), (hgq x hx).trans_le (min_le_left _ _)]
  have ht1 : |(f q x - f₀ x) * g q x| < ε / 2 := by
    rw [abs_mul]; exact ((mul_le_mul_of_nonneg_left hgx (abs_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right (hfq x hx) hg0)).trans_eq (by field_simp [hg0.ne'])
  have ht2 : |f₀ x * (g q x - g₀ x)| < ε / 2 := by
    rw [abs_mul]; exact ((mul_le_mul_of_nonneg_right ((hf_bd x (hss hx)).trans (by linarith only))
      (abs_nonneg _)).trans_lt (mul_lt_mul_of_pos_left
        ((hgq x hx).trans_le (min_le_right _ _)) hf0)).trans_eq (by field_simp [hf0.ne'])
  rw [show f q x * g q x - f₀ x * g₀ x = (f q x - f₀ x) * g q x + f₀ x * (g q x - g₀ x) by ring]
  exact (abs_add_le _ _).trans_lt (by linarith only [ht1, ht2])

private lemma eventually_Icc_sub {P : Type*} {F : Filter P} (u v : P → ℝ)
    {f g : P → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hf : ∀ ε > 0, ∀ᶠ q in F, ∀ x ∈ Icc (u q) (v q), |f q x - f₀ x| < ε)
    (hg : ∀ ε > 0, ∀ᶠ q in F, ∀ x ∈ Icc (u q) (v q), |g q x - g₀ x| < ε) :
    ∀ ε > 0, ∀ᶠ q in F, ∀ x ∈ Icc (u q) (v q), |(f q x - g q x) - (f₀ x - g₀ x)| < ε := by
  intro ε hε
  filter_upwards [hf (ε / 2) (half_pos hε), hg (ε / 2) (half_pos hε)] with q hfq hgq x hx
  rw [show (f q x - g q x) - (f₀ x - g₀ x) = (f q x - f₀ x) - (g q x - g₀ x) by ring]
  have := abs_sub_le (f q x - f₀ x) 0 (g q x - g₀ x); rw [sub_zero, zero_sub, abs_neg] at this
  linarith only [this, hfq x hx, hgq x hx]

private lemma tendsto_integral_avg_of_uniform {P : Type*} {F : Filter P} (u v : P → ℝ)
    {g : P → ℝ → ℝ} {L : ℝ} (hlt : ∀ᶠ q in F, u q < v q)
    (hcont : ∀ᶠ q in F, ContinuousOn (g q) (Icc (u q) (v q)))
    (hunif : ∀ ε > 0, ∀ᶠ q in F, ∀ x ∈ Icc (u q) (v q), |g q x - L| < ε) :
    Tendsto (fun q ↦ (∫ x in u q..v q, g q x) / (v q - u q)) F (𝓝 L) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hlt, hcont, hunif (ε / 2) (half_pos hε)] with q hq_lt hq_c hq_u
  have hsub_pos : 0 < v q - u q := sub_pos.2 hq_lt
  have hbd : |∫ x in u q..v q, (g q x - L)| ≤ (ε / 2) * (v q - u q) := by
    simpa only [Real.norm_eq_abs, abs_of_pos hsub_pos] using
      intervalIntegral.norm_integral_le_of_norm_le_const (f := fun x ↦ g q x - L)
        (a := u q) (b := v q) (C := ε / 2) fun x hx ↦ by
          rw [Real.norm_eq_abs]; exact (hq_u x (uIcc_of_le hq_lt.le ▸ uIoc_subset_uIcc hx)).le
  have h1 : (∫ x in u q..v q, g q x) - (v q - u q) * L = ∫ x in u q..v q, (g q x - L) := by
    rw [intervalIntegral.integral_sub (μ := volume) (hq_c.intervalIntegrable_of_Icc hq_lt.le)
      (intervalIntegrable_const (μ := volume)), intervalIntegral.integral_const, smul_eq_mul]
  rw [Real.dist_eq, show (∫ x in u q..v q, g q x) / (v q - u q) - L =
      ((∫ x in u q..v q, g q x) - (v q - u q) * L) / (v q - u q) by field_simp [hsub_pos.ne'],
    h1, abs_div, abs_of_pos hsub_pos]
  exact ((div_le_div_of_nonneg_right hbd hsub_pos.le).trans_eq
    (by field_simp [hsub_pos.ne'])).trans_lt (half_lt_self hε)

private lemma tendsto_moving_integral_of_unif {P : Type*} {F : Filter P} {a₀ b₀ A B : ℝ}
    (hab₀ : a₀ < b₀) (hA₀ : A ≤ a₀) (hB₀ : b₀ ≤ B) (u v : P → ℝ) {G : P → ℝ → ℝ} {G₀ : ℝ → ℝ}
    (hu : Tendsto u F (𝓝 a₀)) (hv : Tendsto v F (𝓝 b₀))
    (hsub : ∀ᶠ q in F, u q ≤ v q ∧ Icc (u q) (v q) ⊆ Icc A B)
    (hG₀ : ContinuousOn G₀ (Icc A B)) (hG_cont : ∀ᶠ q in F, ContinuousOn (G q) (Icc (u q) (v q)))
    (hG_unif : ∀ ε > 0, ∀ᶠ q in F, ∀ x ∈ Icc (u q) (v q), |G q x - G₀ x| < ε) :
    Tendsto (fun q ↦ ∫ x in u q..v q, G q x) F (𝓝 (∫ x in a₀..b₀, G₀ x)) := by
  have hAB : A ≤ B := hA₀.trans (hab₀.le.trans hB₀)
  obtain ⟨M, _, hM⟩ := exists_bound_abs_on_Icc hAB hG₀
  have hM1 : 0 < M + 1 := by positivity
  have hL : 0 < B - A + 1 := by have := sub_nonneg.2 hAB; positivity
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hsub, hG_cont, hG_unif (ε / (3 * (B - A + 1))) (by positivity),
    (Metric.tendsto_nhds.1 hu (ε / (3 * (M + 1))) (by positivity)).mono
      fun _ h ↦ by simpa only [Real.dist_eq] using h,
    (Metric.tendsto_nhds.1 hv (ε / (3 * (M + 1))) (by positivity)).mono
      fun _ h ↦ by simpa only [Real.dist_eq] using h] with q ⟨huv, hss⟩ hGc hGu hdu hdv
  have hiG : IntervalIntegrable (G q) volume (u q) (v q) := hGc.intervalIntegrable_of_Icc huv
  have hiG₀ : IntervalIntegrable G₀ volume (u q) (v q) :=
    (hG₀.mono hss).intervalIntegrable_of_Icc huv
  have hb1 : |∫ x in u q..v q, (G q x - G₀ x)| ≤ ε / 3 := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := u q) (b := v q)
      (f := fun x ↦ G q x - G₀ x) (C := ε / (3 * (B - A + 1))) fun x hx ↦ by
        rw [Real.norm_eq_abs]; exact (hGu x (uIcc_of_le huv ▸ uIoc_subset_uIcc hx)).le
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 huv)] at hnorm
    exact hnorm.trans ((mul_le_mul_of_nonneg_left (by linarith only
      [(hss (left_mem_Icc.2 huv)).1, (hss (right_mem_Icc.2 huv)).2] : v q - u q ≤ B - A + 1)
      (by positivity)).trans_eq (by field_simp [hL.ne']))
  have ha₀_m : a₀ ∈ Icc A B := ⟨hA₀, hab₀.le.trans hB₀⟩
  have hb₀_m : b₀ ∈ Icc A B := ⟨hA₀.trans hab₀.le, hB₀⟩
  have hsplit : (∫ x in u q..v q, G q x) - (∫ x in a₀..b₀, G₀ x) =
      (∫ x in u q..v q, (G q x - G₀ x)) + (∫ x in b₀..v q, G₀ x) - (∫ x in a₀..u q, G₀ x) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      ((hG₀.mono (uIcc_subset_Icc ha₀_m (hss (left_mem_Icc.2 huv)))).intervalIntegrable) hiG₀
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      ((hG₀.mono (Icc_subset_Icc hA₀ hB₀)).intervalIntegrable_of_Icc (μ := volume) hab₀.le)
      ((hG₀.mono (uIcc_subset_Icc hb₀_m (hss (right_mem_Icc.2 huv)))).intervalIntegrable)
    rw [intervalIntegral.integral_sub hiG hiG₀]; linarith only [h1, h2]
  have hedge : ∀ {s t : ℝ}, s ∈ Icc A B → t ∈ Icc A B → |∫ x in s..t, G₀ x| ≤ (M + 1) * |t - s| :=
    fun {s t} hs ht ↦ by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
        (a := s) (b := t) (f := G₀) (C := M + 1) fun x hx ↦ by
          rw [Real.norm_eq_abs]
          exact (hM x (uIcc_subset_Icc hs ht (uIoc_subset_uIcc hx))).trans (by linarith only)
  have hb2 : |∫ x in b₀..v q, G₀ x| < ε / 3 := (hedge hb₀_m (hss (right_mem_Icc.2 huv))).trans_lt
    ((mul_lt_mul_of_pos_left hdv hM1).trans_eq (by field_simp [hM1.ne']))
  have hb3 : |∫ x in a₀..u q, G₀ x| < ε / 3 := (hedge ha₀_m (hss (left_mem_Icc.2 huv))).trans_lt
    ((mul_lt_mul_of_pos_left hdu hM1).trans_eq (by field_simp [hM1.ne']))
  rw [Real.dist_eq, hsplit]
  have h1 := abs_sub_le ((∫ x in u q..v q, (G q x - G₀ x)) + ∫ x in b₀..v q, G₀ x) 0
    (∫ x in a₀..u q, G₀ x); simp only [sub_zero, zero_sub, abs_neg] at h1
  linarith only [h1, abs_add_le (∫ x in u q..v q, (G q x - G₀ x)) (∫ x in b₀..v q, G₀ x),
    hb1, hb2, hb3]

private lemma tendstoUniformlyOn_mul_bounded {P : Type*} {F : Filter P}
    {a b : ℝ} {f g : P → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ} {M₁ M₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hf_bd : ∀ x ∈ Icc a b, |f₀ x| ≤ M₁) (hg_bd : ∀ x ∈ Icc a b, |g₀ x| ≤ M₂)
    (hf : TendstoUniformlyOn f f₀ F (Icc a b)) (hg : TendstoUniformlyOn g g₀ F (Icc a b)) :
    TendstoUniformlyOn (fun q x ↦ f q x * g q x) (fun x ↦ f₀ x * g₀ x) F (Icc a b) :=
  Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ (eventually_Icc_mul (fun _ ↦ a) (fun _ ↦ b) hM₁ hM₂
    (Eventually.of_forall fun _ ↦ Subset.rfl) hf_bd hg_bd
    (fun δ hδ ↦ (Metric.tendstoUniformlyOn_iff.1 hf δ hδ).mono fun _ h x hx ↦ by
      have hx' := h x hx; rw [Real.dist_eq, abs_sub_comm] at hx'; exact hx')
    (fun δ hδ ↦ (Metric.tendstoUniformlyOn_iff.1 hg δ hδ).mono fun _ h x hx ↦ by
      have hx' := h x hx; rw [Real.dist_eq, abs_sub_comm] at hx'; exact hx')
    ε hε).mono fun _ h x hx ↦ by rw [Real.dist_eq, abs_sub_comm]; exact h x hx

private lemma tendsto_integral_fixed_of_tendstoUniformlyOn {P : Type*} {F : Filter P}
    {a b : ℝ} (hab : a < b) {f : P → ℝ → ℝ} {f₀ : ℝ → ℝ}
    (hf₀ : ContinuousOn f₀ (Icc a b)) (hf_ev : ∀ᶠ q in F, ContinuousOn (f q) (Icc a b))
    (hf_unif : TendstoUniformlyOn f f₀ F (Icc a b)) :
    Tendsto (fun q ↦ ∫ x in a..b, f q x) F (𝓝 (∫ x in a..b, f₀ x)) :=
  tendsto_moving_integral_of_unif hab le_rfl le_rfl (fun _ ↦ a) (fun _ ↦ b)
    tendsto_const_nhds tendsto_const_nhds (Eventually.of_forall fun _ ↦ ⟨hab.le, Subset.rfl⟩)
    hf₀ hf_ev fun ε hε ↦ (Metric.tendstoUniformlyOn_iff.1 hf_unif ε hε).mono
      fun _ h x hx ↦ by simpa only [Real.dist_eq, abs_sub_comm] using h x hx

private lemma tendstoUniformlyOn_Icc_of_jointContinuous {U : Set ℝ} (hU : IsOpen U) {θ₀ A B : ℝ}
    (hθ₀ : θ₀ ∈ U) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun q : ℝ × ℝ ↦ f q.1 q.2) (U ×ˢ univ)) :
    TendstoUniformlyOn f (f θ₀) (𝓝 θ₀) (Icc A B) := by
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.1 hU θ₀ hθ₀
  have hsub : Icc (θ₀ - δ₀ / 2) (θ₀ + δ₀ / 2) ×ˢ Icc A B ⊆ U ×ˢ univ := fun q hq ↦
    ⟨hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1.1, hq.1.2]),
      trivial⟩
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous (hf.mono hsub)) ε hε
  refine Metric.eventually_nhds_iff.2
    ⟨min (δ₀ / 2) δ, lt_min (half_pos hδ₀) hδ, fun θ hθ x hx ↦ ?_⟩
  rw [Real.dist_eq] at hθ
  have hθ_mem : θ ∈ Icc (θ₀ - δ₀ / 2) (θ₀ + δ₀ / 2) :=
    ⟨by linarith [(abs_lt.1 (hθ.trans_le (min_le_left _ _))).1],
     by linarith [(abs_lt.1 (hθ.trans_le (min_le_left _ _))).2]⟩
  exact hδ_uc (θ₀, x) ⟨⟨by linarith, by linarith⟩, hx⟩ (θ, x) ⟨hθ_mem, hx⟩ (by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_sub_comm]
    exact hθ.trans_le (min_le_right _ _))

private lemma tendstoUniformlyOn_slope_of_hasDerivAt_continuousOn {a b θ₀ : ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hθ₀ : θ₀ ∈ U) {f df : ℝ → ℝ → ℝ}
    (hderiv : ∀ θ ∈ U, ∀ x ∈ Icc a b, HasDerivAt (fun t ↦ f t x) (df θ x) θ)
    (hdf_cont : ContinuousOn (fun q : ℝ × ℝ ↦ df q.1 q.2) (U ×ˢ univ)) :
    TendstoUniformlyOn (fun θ x ↦ (f θ x - f θ₀ x) / (θ - θ₀)) (df θ₀) (𝓝[≠] θ₀) (Icc a b) := by
  by_cases hab : a ≤ b
  · have hdf_unif := tendstoUniformlyOn_Icc_of_jointContinuous (A := a) (B := b) hU hθ₀ hdf_cont
    rw [Metric.tendstoUniformlyOn_iff] at hdf_unif ⊢; intro ε hε
    obtain ⟨δ₁, hδ₁, hUb⟩ := Metric.isOpen_iff.1 hU θ₀ hθ₀
    obtain ⟨δ₂, hδ₂, hunif⟩ := Metric.mem_nhds_iff.1 (hdf_unif ε hε)
    refine Metric.mem_nhdsWithin_iff.2 ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun θ ⟨hθm, hθne⟩ x hx ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hθm
    have hud : ∀ t ∈ uIcc θ₀ θ, |t - θ₀| < min δ₁ δ₂ := fun t ht ↦ by
      rw [abs_lt]; rcases le_total θ₀ θ with h | h <;> simp only [uIcc_of_le, uIcc_of_ge, h] at ht
      · exact ⟨by linarith only [ht.1, lt_min hδ₁ hδ₂], by linarith only [ht.2, (abs_lt.1 hθm).2]⟩
      · exact ⟨by linarith only [ht.1, (abs_lt.1 hθm).1], by linarith only [ht.2, lt_min hδ₁ hδ₂]⟩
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
    obtain ⟨c, hcm, hce⟩ := hmvt
    rw [← hce]
    exact hunif (by
      rw [Metric.mem_ball, Real.dist_eq]; exact (hud c hcm).trans_le (min_le_right _ _)) x hx
  · exact Metric.tendstoUniformlyOn_iff.2 fun _ _ ↦
      Eventually.of_forall fun _ x hx ↦ absurd (hx.1.trans hx.2) hab

private lemma tendstoUniformlyOn_of_slope {a b θ₀ : ℝ} (hab : a ≤ b) {f : ℝ → ℝ → ℝ} {df : ℝ → ℝ}
    (hdf : ContinuousOn df (Icc a b))
    (hslope : TendstoUniformlyOn (fun θ x ↦ (f θ x - f θ₀ x) / (θ - θ₀)) df (𝓝[≠] θ₀) (Icc a b)) :
    TendstoUniformlyOn f (f θ₀) (𝓝 θ₀) (Icc a b) := by
  obtain ⟨M, _, hM⟩ := exists_bound_abs_on_Icc hab hdf
  rw [Metric.tendstoUniformlyOn_iff] at hslope ⊢
  obtain ⟨δ₁, hδ₁, h1_ball⟩ := Metric.mem_nhdsWithin_iff.1 (hslope 1 one_pos)
  intro ε hε
  refine Metric.eventually_nhds_iff.2
    ⟨min δ₁ (ε / (M + 1)), lt_min hδ₁ (by positivity), fun θ hθ x hx ↦ ?_⟩
  rcases eq_or_ne θ θ₀ with rfl | hne
  · simpa only [dist_self] using hε
  · have hs := h1_ball ⟨lt_of_lt_of_le hθ (min_le_left _ _), hne⟩ x hx
    rw [Real.dist_eq, abs_sub_comm] at hs
    have hbd : |(f θ x - f θ₀ x) / (θ - θ₀)| ≤ M + 1 := by
      have := abs_add_le (df x) ((f θ x - f θ₀ x) / (θ - θ₀) - df x)
      rw [add_sub_cancel] at this; linarith only [this, hM x hx, hs]
    have hd_lt : |θ - θ₀| < ε / (M + 1) := by
      simpa only [Real.dist_eq] using lt_of_lt_of_le hθ (min_le_right _ _)
    rw [Real.dist_eq, abs_sub_comm, show f θ x - f θ₀ x =
        ((f θ x - f θ₀ x) / (θ - θ₀)) * (θ - θ₀) by field_simp [sub_ne_zero.2 hne], abs_mul]
    exact ((mul_le_mul_of_nonneg_right hbd (abs_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left hd_lt (by positivity))).trans_eq
      (by field_simp [(by positivity : 0 < M + 1).ne'])

private lemma hasFDerivAt_prod_of_partial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (ℝ × F)} (hU : IsOpen U) {f fx : ℝ × F → ℝ} {x₀ : ℝ} {y₀ : F}
    {Dy : F →L[ℝ] ℝ} (hxy₀ : (x₀, y₀) ∈ U)
    (hdx : ∀ p ∈ U, HasDerivAt (fun t ↦ f (t, p.2)) (fx p) p.1)
    (hfx_cont : ContinuousAt fx (x₀, y₀)) (hdy : HasFDerivAt (fun y ↦ f (x₀, y)) Dy y₀) :
    HasFDerivAt f (fx (x₀, y₀) • ContinuousLinearMap.fst ℝ ℝ F +
      Dy.comp (ContinuousLinearMap.snd ℝ ℝ F)) (x₀, y₀) := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hdy ⊢; intro c hc
  obtain ⟨δ₁, hδ₁, hdy_ball⟩ := Metric.eventually_nhds_iff.1 (hdy (half_pos hc))
  obtain ⟨δ₂, hδ₂, hU_ball⟩ := Metric.isOpen_iff.1 hU (x₀, y₀) hxy₀
  obtain ⟨δ₃, hδ₃, hfx_ball⟩ := Metric.continuousAt_iff.1 hfx_cont (c / 2) (half_pos hc)
  refine Metric.eventually_nhds_iff.2
    ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun ⟨x, y⟩ hxy ↦ ?_⟩
  have hxy' : max (dist x x₀) (dist y y₀) < min δ₁ (min δ₂ δ₃) := by
    simpa only [Prod.dist_eq] using hxy
  have hx_dist := (le_max_left _ _).trans_lt hxy'
  have hy_dist := (le_max_right _ _).trans_lt hxy'
  have hmvt : ‖f (x, y) - f (x₀, y) - fx (x₀, y₀) * (x - x₀)‖ ≤ (c / 2) * ‖x - x₀‖ := by
    have ht_dist : ∀ t ∈ uIcc x₀ x, dist t x₀ ≤ dist x x₀ := fun t ht ↦ by
      rw [Real.dist_eq, Real.dist_eq, abs_le]
      rcases le_total x₀ x with h | h <;> simp only [uIcc_of_le, uIcc_of_ge, h] at ht
      · exact ⟨by linarith only [ht.1, abs_nonneg (x - x₀)],
          by linarith only [ht.2, le_abs_self (x - x₀)]⟩
      · exact ⟨by linarith only [ht.1, neg_abs_le (x - x₀)],
          by linarith only [ht.2, abs_nonneg (x - x₀)]⟩
    have hty : ∀ {d : ℝ}, min δ₂ δ₃ ≤ d → ∀ t ∈ uIcc x₀ x, dist (t, y) (x₀, y₀) < d :=
      fun hd t ht ↦ by
        rw [Prod.dist_eq]
        exact (max_lt ((ht_dist t ht).trans_lt (hx_dist.trans_le (min_le_right _ _)))
          (hy_dist.trans_le (min_le_right _ _))).trans_le hd
    have hgd : ∀ t ∈ uIcc x₀ x, HasDerivWithinAt (fun s ↦ f (s, y) - fx (x₀, y₀) * s)
        (fx (t, y) - fx (x₀, y₀)) (uIcc x₀ x) t := fun t ht ↦
      ((hdx (t, y) (hU_ball (hty (min_le_left _ _) t ht))).sub
        (((hasDerivAt_id' t).const_mul (fx (x₀, y₀))).congr_deriv (mul_one _))).hasDerivWithinAt
    simpa only [show (f (x, y) - fx (x₀, y₀) * x) - (f (x₀, y) - fx (x₀, y₀) * x₀) =
        f (x, y) - f (x₀, y) - fx (x₀, y₀) * (x - x₀) by ring] using
      (convex_uIcc x₀ x).norm_image_sub_le_of_norm_hasDerivWithin_le hgd
        (fun t ht ↦ (hfx_ball (hty (min_le_right _ _) t ht)).le) left_mem_uIcc right_mem_uIcc
  have hy_err := hdy_ball (hy_dist.trans_le (min_le_left _ _))
  rw [show (fx (x₀, y₀) • ContinuousLinearMap.fst ℝ ℝ F +
      Dy.comp (ContinuousLinearMap.snd ℝ ℝ F)) ((x, y) - (x₀, y₀)) =
      fx (x₀, y₀) * (x - x₀) + Dy (y - y₀) by simp [smul_eq_mul]]
  have hnorm_sum : ‖f (x, y) - f (x₀, y₀) - (fx (x₀, y₀) * (x - x₀) + Dy (y - y₀))‖ ≤
      (c / 2) * ‖x - x₀‖ + (c / 2) * ‖y - y₀‖ := by
    rw [show f (x, y) - f (x₀, y₀) - (fx (x₀, y₀) * (x - x₀) + Dy (y - y₀)) =
        (f (x, y) - f (x₀, y) - fx (x₀, y₀) * (x - x₀)) +
          (f (x₀, y) - f (x₀, y₀) - Dy (y - y₀)) by ring]
    exact (norm_add_le _ _).trans (add_le_add hmvt hy_err)
  have h1 := mul_le_mul_of_nonneg_left (le_max_left ‖x - x₀‖ ‖y - y₀‖) (half_pos hc).le
  have h2 := mul_le_mul_of_nonneg_left (le_max_right ‖x - x₀‖ ‖y - y₀‖) (half_pos hc).le
  change _ ≤ c * max ‖x - x₀‖ ‖y - y₀‖; linarith only [hnorm_sum, h1, h2]

private lemma tendsto_robinPrincipalEigenfun_at {P : Type*} {F : Filter P} {a₀ b₀ u₀ : ℝ}
    (hab₀ : a₀ < b₀) (hu₀ : u₀ ∈ Icc a₀ b₀) {φ : P → ℝ → ℝ} {φ₀ : ℝ → ℝ}
    (hφ₀ : Continuous φ₀) {a b u : P → ℝ} (hu : Tendsto u F (𝓝 u₀))
    (hu_mem : ∀ᶠ q in F, u q ∈ Icc (a q) (b q))
    (hunif : ∀ ε > 0, ∀ᶠ q in F, ∀ x ∈ Icc (a q) (b q),
      |φ q x - φ₀ (Set.projIcc a₀ b₀ hab₀.le x)| < ε) :
    Tendsto (fun q ↦ φ q (u q)) F (𝓝 (φ₀ u₀)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hu_mem, hunif (ε / 2) (half_pos hε),
    (((hφ₀.comp (continuous_subtypeVal.comp continuous_projIcc)).continuousAt.tendsto.comp
      hu)).eventually (Metric.ball_mem_nhds _ (half_pos hε))] with q hqu hq hq0
  rw [Real.dist_eq] at hq0 ⊢; dsimp only [Function.comp_apply] at hq0
  rw [show (Set.projIcc a₀ b₀ hab₀.le u₀ : ℝ) = u₀ from
    congrArg Subtype.val (Set.projIcc_of_mem hab₀.le hu₀)] at hq0
  exact (abs_sub_le _ (φ₀ (Set.projIcc a₀ b₀ hab₀.le (u q))) _).trans_lt
    (by linarith only [hq (u q) hqu, hq0])

private lemma tendsto_Icc_unif_of_projIcc {P : Type*} {F : Filter P} {a₀ b₀ A B : ℝ}
    (hab₀ : a₀ < b₀) (hA₀ : A ≤ a₀) (hB₀ : b₀ ≤ B) {a b : P → ℝ}
    (ha : Tendsto a F (𝓝 a₀)) (hb : Tendsto b F (𝓝 b₀))
    (hsub : ∀ᶠ q in F, Icc (a q) (b q) ⊆ Icc A B) {g : P → ℝ → ℝ} {g₀ : ℝ → ℝ}
    (hg₀ : ContinuousOn g₀ (Icc A B))
    (hunif : ∀ ε > 0, ∀ᶠ q in F, ∀ x ∈ Icc (a q) (b q),
      |g q x - g₀ (Set.projIcc a₀ b₀ hab₀.le x)| < ε) :
    ∀ ε > 0, ∀ᶠ q in F, ∀ x ∈ Icc (a q) (b q), |g q x - g₀ x| < ε := fun ε hε ↦ by
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hg₀) (ε / 2) (half_pos hε)
  filter_upwards [hsub, ha.eventually (Metric.ball_mem_nhds a₀ (half_pos hδ)),
    hb.eventually (Metric.ball_mem_nhds b₀ (half_pos hδ)),
    hunif (ε / 2) (half_pos hε)] with q hss hqa hqb hq x hx
  rw [Real.dist_eq] at hqa hqb
  set y : ℝ := (Set.projIcc a₀ b₀ hab₀.le x : ℝ)
  have hle : |x - y| ≤ |a q - a₀| + |b q - b₀| := by
    rcases le_total x a₀ with hxa | hax
    · rw [show y = a₀ from congrArg Subtype.val (Set.projIcc_of_le_left hab₀.le hxa),
        abs_of_nonpos (sub_nonpos.2 hxa), neg_sub]
      linarith only
        [hx.1, (abs_sub_comm (a q) a₀ ▸ le_abs_self (a₀ - a q)), abs_nonneg (b q - b₀)]
    · rcases le_total b₀ x with hbx | hxb
      · rw [show y = b₀ from congrArg Subtype.val (Set.projIcc_of_right_le hab₀.le hbx),
          abs_of_nonneg (sub_nonneg.2 hbx)]
        linarith only [hx.2, le_abs_self (b q - b₀), abs_nonneg (a q - a₀)]
      · rw [show y = x from congrArg Subtype.val (Set.projIcc_of_mem hab₀.le ⟨hax, hxb⟩),
          sub_self, abs_zero]; positivity
  have hu := huc x (hss hx) y (Icc_subset_Icc hA₀ hB₀ (Set.projIcc a₀ b₀ hab₀.le x).property)
    (by rw [Real.dist_eq]; linarith only [hle, hqa, hqb])
  rw [Real.dist_eq, abs_sub_comm] at hu
  exact (abs_sub_le _ (g₀ y) _).trans_lt (by linarith only [hq x hx, hu])

end Helpers

/-! ### 2. Kong–Zettl Endpoint and Parameter Derivative Formulas -/

section EndpointAndParamDerivatives

/-- **Kong–Zettl left-endpoint derivative** of `ODE.robinPrincipalEigenvalue` with respect to
`a` at `a₀`, allowing `a`-dependent Robin parameter `κa a` (`HasDerivAt κa κa' a₀`). -/
theorem hasDerivAt_robinPrincipalEigenvalue_left
    {p r w κa : ℝ → ℝ} {A a₀ b κa' κb : ℝ}
    (hA : A < a₀) (hab₀ : a₀ < b)
    (hp : ContDiff ℝ 1 p) (hp_pos : ∀ x : ℝ, 0 < p x)
    (hr : ContinuousOn r (Icc A b)) (hw : ContinuousOn w (Icc A b))
    (hw_pos : ∀ x ∈ Icc A b, 0 < w x) (hκa : HasDerivAt κa κa' a₀) :
    let lam₀ := robinPrincipalEigenvalue p r w a₀ b (κa a₀) κb
    let φ₀ := robinPrincipalEigenfun p r w a₀ b (κa a₀) κb
    HasDerivAt
      (fun a ↦ robinPrincipalEigenvalue p r w a b (κa a) κb)
      (φ₀ a₀ ^ 2 * (κa' - κa a₀ ^ 2 / p a₀ - r a₀ + lam₀ * w a₀))
      a₀ := by
  intro lam₀ φ₀
  set L : ℝ := φ₀ a₀ ^ 2 * (κa' - κa a₀ ^ 2 / p a₀ - r a₀ + lam₀ * w a₀)
  set lam : ℝ → ℝ := fun a ↦ robinPrincipalEigenvalue p r w a b (κa a) κb
  set φ : ℝ → ℝ → ℝ := fun a ↦ robinPrincipalEigenfun p r w a b (κa a) κb
  have hsub₀ : Icc a₀ b ⊆ Icc A b := Icc_subset_Icc_left hA.le
  have hr₀ := hr.mono hsub₀; have hw₀ := hw.mono hsub₀
  have hw₀_pos : ∀ x ∈ Icc a₀ b, 0 < w x := fun x hx ↦ hw_pos x (hsub₀ hx)
  have hφ₀_norm := integral_robinPrincipalEigenfun_sq (κa := κa a₀) (κb := κb) hab₀
    hp.contDiffOn hr₀ hw₀ (fun x _ ↦ hp_pos x) hw₀_pos
  obtain ⟨hφ₀_d, hpu₀_d, hbc₀_a, hbc₀_b, _⟩ :=
    global_deriv_eq_of_robinPrincipal (κa := κa a₀) (κb := κb) hab₀ hp hr₀ hw₀ hp_pos hw₀_pos
  have hφ₀_c1 : ContDiff ℝ 1 φ₀ :=
    (contDiff_two_robinPrincipalEigenfun hab₀ hp hr₀ hw₀ hp_pos hw₀_pos).of_le one_le_two
  have hmem_ev : ∀ᶠ a in 𝓝 a₀, A < a ∧ a < b :=
    (eventually_gt_nhds hA).and (eventually_lt_nhds hab₀)
  have hφa_c2 : ∀ a ∈ Ioo A b, ContDiff ℝ 2 (φ a) := fun a ha ↦
    contDiff_two_robinPrincipalEigenfun (κa := κa a) (κb := κb) ha.2 hp
      (hr.mono (Icc_subset_Icc_left ha.1.le)) (hw.mono (Icc_subset_Icc_left ha.1.le)) hp_pos
      fun x hx ↦ hw_pos x (Icc_subset_Icc_left ha.1.le hx)
  have hglob_a : ∀ a ∈ Ioo A b, _ := fun a ha ↦
    global_deriv_eq_of_robinPrincipal (κa := κa a) (κb := κb) ha.2 hp
      (hr.mono (Icc_subset_Icc_left ha.1.le)) (hw.mono (Icc_subset_Icc_left ha.1.le)) hp_pos
      fun x hx ↦ hw_pos x (Icc_subset_Icc_left ha.1.le hx)
  have hlam_tend : Tendsto lam (𝓝 a₀) (𝓝 lam₀) := tendsto_robinPrincipalEigenvalue (P := ℝ)
    (F := 𝓝 a₀) (q₀ := a₀) (p := fun _ ↦ p) (r := fun _ ↦ r) (w := fun _ ↦ w) (a := id)
    (b := fun _ ↦ b) (κb := fun _ ↦ κb) hab₀ hA.le le_rfl hp hp_pos hr hw hw_pos tendsto_id
    tendsto_const_nhds (hmem_ev.mono fun _ h ↦ ⟨h.1.le, le_rfl⟩) hκa.continuousAt.tendsto
    tendsto_const_nhds (Eventually.of_forall fun _ ↦ hp.contDiffOn)
    (Eventually.of_forall fun _ ↦ hr) (Eventually.of_forall fun _ ↦ hw)
    tendstoUniformlyOn_const_self tendstoUniformlyOn_const_self tendstoUniformlyOn_const_self
  have hunif : ∀ ε > 0, ∀ᶠ a in 𝓝 a₀, ∀ x ∈ Icc a b,
      |φ a x - φ₀ (Set.projIcc a₀ b hab₀.le x)| < ε ∧
      |derivWithin (φ a) (Icc a b) x - deriv φ₀ (Set.projIcc a₀ b hab₀.le x)| < ε :=
    tendsto_robinPrincipalEigenfun_uniform (P := ℝ) (F := 𝓝 a₀) (q₀ := a₀) (p := fun _ ↦ p)
      (r := fun _ ↦ r) (w := fun _ ↦ w) (a := id) (b := fun _ ↦ b) (κb := fun _ ↦ κb)
      hab₀ hA.le le_rfl hp hp_pos hr hw hw_pos tendsto_id tendsto_const_nhds
      (hmem_ev.mono fun _ h ↦ ⟨h.1.le, le_rfl⟩) hκa.continuousAt.tendsto tendsto_const_nhds
      (Eventually.of_forall fun _ ↦ hp.contDiffOn) (Eventually.of_forall fun _ ↦ hr)
      (Eventually.of_forall fun _ ↦ hw) tendstoUniformlyOn_const_self
      tendstoUniformlyOn_const_self tendstoUniformlyOn_const_self
  have hwr_id : ∀ a ∈ Ioo A b,
      (lam a - lam₀) * (∫ x in max a₀ a..b, w x * φ₀ x * φ a x) =
        p (max a₀ a) * (deriv φ₀ (max a₀ a) * φ a (max a₀ a) -
          φ₀ (max a₀ a) * deriv (φ a) (max a₀ a)) := fun a ha ↦ by
    obtain ⟨hφa_d, hpua_d, _, hbc_ab, _⟩ := hglob_a a ha
    set W : ℝ → ℝ := fun x ↦ φ₀ x * (p x * deriv (φ a) x) - (p x * deriv φ₀ x) * φ a x
    have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc (f := W)
      (f' := fun x ↦ (lam a - lam₀) * (w x * φ₀ x * φ a x)) (max_lt hab₀ ha.2).le
      (fun x hx ↦ ((((hφ₀_d x).mul (hpua_d x ⟨(le_max_right _ _).trans hx.1, hx.2⟩)).sub
        ((hpu₀_d x ⟨(le_max_left _ _).trans hx.1, hx.2⟩).mul (hφa_d x))).congr_deriv
        (by ring)).hasDerivWithinAt)
      (continuousOn_const.mul (((hw.mono (Icc_subset_Icc_left (le_max_of_le_left hA.le))).mul
        hφ₀_c1.continuous.continuousOn).mul (hφa_c2 a ha).continuous.continuousOn))
    rw [intervalIntegral.integral_const_mul] at hftc
    have hWb : W b = 0 := by dsimp only [W]; linear_combination φ₀ b * hbc_ab - φ a b * hbc₀_b
    rw [hWb, zero_sub] at hftc; rw [hftc]; dsimp only [W]; ring
  have hden_tend : Tendsto (fun a ↦ ∫ x in max a₀ a..b, w x * φ₀ x * φ a x) (𝓝 a₀) (𝓝 1) := by
    have hsub_ev : ∀ᶠ a in 𝓝 a₀, max a₀ a ≤ b ∧ Icc (max a₀ a) b ⊆ Icc A b := hmem_ev.mono
      fun _ ha ↦ ⟨(max_lt hab₀ ha.2).le, Icc_subset_Icc_left (le_max_of_le_left hA.le)⟩
    obtain ⟨Mw, hMw_nn, hMw⟩ := exists_bound_abs_on_Icc (hA.le.trans hab₀.le) hw
    have hφ₀_c_Ab : ContinuousOn φ₀ (Icc A b) := hφ₀_c1.continuous.continuousOn
    obtain ⟨Mφ₀, hMφ₀_nn, hMφ₀⟩ := exists_bound_abs_on_Icc (hA.le.trans hab₀.le) hφ₀_c_Ab
    have hmax_t : Tendsto (fun a ↦ max a₀ a) (𝓝 a₀) (𝓝 a₀) := by
      simpa only [max_self, id_eq] using
        (tendsto_const_nhds (x := a₀)).max (tendsto_id : Tendsto id (𝓝 a₀) (𝓝 a₀))
    refine tendsto_of_eq_limit ((tendsto_moving_integral_of_unif hab₀ hA.le le_rfl
      (fun a ↦ max a₀ a) (fun _ ↦ b) (G := fun a x ↦ (w x * φ₀ x) * φ a x)
      (G₀ := fun x ↦ (w x * φ₀ x) * φ₀ x) hmax_t tendsto_const_nhds hsub_ev
      ((hw.mul hφ₀_c_Ab).mul hφ₀_c_Ab)
      (hmem_ev.mono fun a ha ↦ ((hw.mono (Icc_subset_Icc_left (le_max_of_le_left hA.le))).mul
        (hφ₀_c_Ab.mono (Icc_subset_Icc_left (le_max_of_le_left hA.le)))).mul
        (hφa_c2 a ha).continuous.continuousOn)
      (eventually_Icc_mul (fun a ↦ max a₀ a) (fun _ ↦ b) (mul_nonneg hMw_nn hMφ₀_nn) hMφ₀_nn
        (hsub_ev.mono fun _ h ↦ h.2) (fun x hx ↦ by
          rw [abs_mul]; exact mul_le_mul (hMw x hx) (hMφ₀ x hx) (abs_nonneg _) hMw_nn) hMφ₀
        (fun _ hε ↦ Eventually.of_forall fun _ _ _ ↦ by simpa only [sub_self, abs_zero] using hε)
        fun ε hε ↦ (hmem_ev.and (hunif ε hε)).mono fun a ⟨_, hua⟩ x hx ↦ by
          simpa only [Set.projIcc_of_mem hab₀.le ⟨(le_max_left _ _).trans hx.1, hx.2⟩] using
            (hua x ⟨(le_max_right _ _).trans hx.1, hx.2⟩).1)).congr fun a ↦
        intervalIntegral.integral_congr fun x _ ↦ by ring)
      (by simpa only [mul_assoc, sq] using hφ₀_norm)
  have hφa_tend : Tendsto (fun a ↦ φ a a) (𝓝 a₀) (𝓝 (φ₀ a₀)) :=
    tendsto_robinPrincipalEigenfun_at hab₀ (left_mem_Icc.2 hab₀.le) hφ₀_c1.continuous
      tendsto_id (hmem_ev.mono fun _ ha ↦ left_mem_Icc.2 ha.2.le)
      fun ε hε ↦ (hunif ε hε).mono fun _ h x hx ↦ (h x hx).1
  have hκa_slope : Tendsto (fun a ↦ (κa a - κa a₀) / (a - a₀)) (𝓝[≠] a₀) (𝓝 κa') :=
    (hasDerivAt_iff_tendsto_slope.1 hκa).congr fun a ↦ slope_def_field κa a₀ a
  have hIoi : 𝓝[>] a₀ ≤ 𝓝[≠] a₀ := nhdsWithin_mono a₀ fun _ (h : a₀ < _) ↦ ne_of_gt h
  have hIio : 𝓝[<] a₀ ≤ 𝓝[≠] a₀ := nhdsWithin_mono a₀ fun _ (h : _ < a₀) ↦ ne_of_lt h
  have hdφ₀_a₀ : deriv φ₀ a₀ = -(κa a₀ / p a₀) * φ₀ a₀ := by
    field_simp [(hp_pos a₀).ne']; linarith only [hbc₀_a]
  have hgt : Tendsto (slope lam a₀) (𝓝[>] a₀) (𝓝 L) := by
    have hnum_tend : Tendsto (fun a ↦
        φ a a * ((p a * deriv φ₀ a - p a₀ * deriv φ₀ a₀) / (a - a₀) +
          κa a₀ * ((φ₀ a - φ₀ a₀) / (a - a₀)) + ((κa a - κa a₀) / (a - a₀)) * φ₀ a))
        (𝓝[>] a₀) (𝓝 L) := by
      have h1 := ((hasDerivAt_iff_tendsto_slope.1 (hpu₀_d a₀ (left_mem_Icc.2 hab₀.le))).mono_left
        hIoi).congr fun a ↦ slope_def_field (fun y ↦ p y * deriv φ₀ y) a₀ a
      have h2 := ((hasDerivAt_iff_tendsto_slope.1 (hφ₀_d a₀)).mono_left hIoi).congr
        fun a ↦ slope_def_field φ₀ a₀ a
      have h3 := (hκa_slope.mono_left hIoi).mul
        (hφ₀_c1.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      refine tendsto_of_eq_limit ((hφa_tend.mono_left nhdsWithin_le_nhds).mul
        ((h1.add ((tendsto_const_nhds (x := κa a₀)).mul h2)).add h3)) ?_
      rw [hdφ₀_a₀]; dsimp only [L]; ring
    rw [← div_one L]
    refine (hnum_tend.div (hden_tend.mono_left nhdsWithin_le_nhds) one_ne_zero).congr' ?_
    filter_upwards [hmem_ev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      (hden_tend.mono_left nhdsWithin_le_nhds).eventually
        (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with a ha hagt hden_pos
    obtain ⟨_, _, hbc_aa, _, _⟩ := hglob_a a ha
    have hw_a := hwr_id a ha
    dsimp only [Pi.div_apply]; rw [max_eq_right hagt.le] at hw_a hden_pos ⊢
    have hne : a - a₀ ≠ 0 := (sub_pos.2 hagt).ne'
    have hdn : ∫ x in a..b, w x * φ₀ x * φ a x ≠ 0 := by linarith only [hden_pos]
    rw [slope_def_field, show lam a₀ = lam₀ from rfl]; field_simp [hne, hdn]
    rw [mul_comm (∫ x in a..b, w x * φ₀ x * φ a x) (lam a - lam₀), hw_a]
    linear_combination φ₀ a * hbc_aa - φ a a * hbc₀_a
  have hlt : Tendsto (slope lam a₀) (𝓝[<] a₀) (𝓝 L) := by
    have hφa_unif_left : ∀ ε > 0, ∀ᶠ a in 𝓝[<] a₀, ∀ x ∈ Icc a a₀,
        |φ a x - φ₀ a₀| < ε ∧ |deriv (φ a) x - deriv φ₀ a₀| < ε := fun ε hε ↦
      ((hmem_ev.and (hunif ε hε)).filter_mono nhdsWithin_le_nhds).mono fun a ⟨ha, hua⟩ x hx ↦ by
        have hxa : x ∈ Icc a b := ⟨hx.1, hx.2.trans hab₀.le⟩
        have hu := hua x hxa
        rwa [Set.projIcc_of_le_left hab₀.le hx.2, (hglob_a a ha).2.2.2.2 x hxa] at hu
    have hlam_ev : ∀ ε > 0, ∀ᶠ a in 𝓝[<] a₀, ∀ x ∈ Icc a a₀, |lam a - lam₀| < ε := fun ε hε ↦
      (Metric.tendsto_nhds.1 (hlam_tend.mono_left nhdsWithin_le_nhds) ε hε).mono
        fun _ h _ _ ↦ by simpa only [Real.dist_eq] using h
    have hsub_ev : ∀ᶠ a in 𝓝[<] a₀, Icc a a₀ ⊆ Icc A b :=
      (hmem_ev.filter_mono nhdsWithin_le_nhds).mono fun _ ha ↦ Icc_subset_Icc ha.1.le hab₀.le
    have hI1 := tendsto_integral_avg_of_uniform id (fun _ ↦ a₀) self_mem_nhdsWithin
      ((hmem_ev.filter_mono nhdsWithin_le_nhds).mono fun a ha ↦
        ((continuousOn_const.mul (hw.mono (Icc_subset_Icc ha.1.le hab₀.le))).sub
          (hr.mono (Icc_subset_Icc ha.1.le hab₀.le))).mul
          ((hφa_c2 a ha).continuous.continuousOn.mono (Icc_subset_Icc_right hab₀.le)))
      (eventually_Icc_mul id (fun _ ↦ a₀) (abs_nonneg _) (abs_nonneg _) hsub_ev
        (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (eventually_Icc_sub id (fun _ ↦ a₀)
          (eventually_Icc_mul id (fun _ ↦ a₀) (abs_nonneg _) (abs_nonneg _) hsub_ev
            (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hlam_ev
            (eventually_Icc_ball_left (hw.continuousAt (Icc_mem_nhds hA hab₀))))
          (eventually_Icc_ball_left (hr.continuousAt (Icc_mem_nhds hA hab₀))))
        fun ε hε ↦ (hφa_unif_left ε hε).mono fun _ h x hx ↦ (h x hx).1)
    have hI2 := tendsto_integral_avg_of_uniform id (fun _ ↦ a₀) self_mem_nhdsWithin
      ((hmem_ev.filter_mono nhdsWithin_le_nhds).mono fun a ha ↦
        ((contDiff_one_iff_deriv.1 ((hφa_c2 a ha).of_le one_le_two)).2.continuousOn).mono
          (Icc_subset_Icc_right hab₀.le))
      fun ε hε ↦ (hφa_unif_left ε hε).mono fun _ h x hx ↦ (h x hx).2
    have hnum_tend : Tendsto (fun a ↦ φ₀ a₀ *
        ((∫ x in a..a₀, (lam a * w x - r x) * φ a x) / (a₀ - a) +
          κa a₀ * ((∫ x in a..a₀, deriv (φ a) x) / (a₀ - a)) +
          ((κa a - κa a₀) / (a - a₀)) * φ a a)) (𝓝[<] a₀) (𝓝 L) :=
      tendsto_of_eq_limit ((tendsto_const_nhds (x := φ₀ a₀)).mul ((hI1.add
        ((tendsto_const_nhds (x := κa a₀)).mul hI2)).add
        ((hκa_slope.mono_left hIio).mul (hφa_tend.mono_left nhdsWithin_le_nhds))))
        (by rw [hdφ₀_a₀]; dsimp only [L]; ring)
    rw [← div_one L]
    refine (hnum_tend.div (hden_tend.mono_left nhdsWithin_le_nhds) one_ne_zero).congr' ?_
    filter_upwards [hmem_ev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      (hden_tend.mono_left nhdsWithin_le_nhds).eventually
        (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with a ha halt hden_pos
    obtain ⟨hφa_d, hpua_d, hbc_aa, _, _⟩ := hglob_a a ha
    have hftc1 : p a₀ * deriv (φ a) a₀ - p a * deriv (φ a) a =
        ∫ x in a..a₀, (lam a * w x - r x) * φ a x := (integral_eq_sub_of_hasDerivWithinAt_Icc
      (f' := fun x ↦ (lam a * w x - r x) * φ a x) halt.le
      (fun x hx ↦ ((hpua_d x ⟨hx.1, hx.2.trans hab₀.le⟩).congr_deriv (by ring)).hasDerivWithinAt)
      (((continuousOn_const.mul (hw.mono (Icc_subset_Icc ha.1.le hab₀.le))).sub
        (hr.mono (Icc_subset_Icc ha.1.le hab₀.le))).mul
        (hφa_c2 a ha).continuous.continuousOn)).symm
    have hftc2 : φ a a₀ - φ a a = ∫ x in a..a₀, deriv (φ a) x :=
      (integral_eq_sub_of_hasDerivWithinAt_Icc halt.le (fun x _ ↦ (hφa_d x).hasDerivWithinAt)
        (((contDiff_one_iff_deriv.1 ((hφa_c2 a ha).of_le one_le_two)).2.continuousOn).mono
          (Icc_subset_Icc_right hab₀.le))).symm
    have hw_a := hwr_id a ha
    dsimp only [Pi.div_apply]; rw [max_eq_left halt.le] at hw_a hden_pos ⊢
    have hne : a - a₀ ≠ 0 := (sub_neg.2 halt).ne
    have hdn : ∫ x in a₀..b, w x * φ₀ x * φ a x ≠ 0 := by linarith only [hden_pos]
    rw [slope_def_field, show lam a₀ = lam₀ from rfl, ← hftc1, ← hftc2,
      show a₀ - a = -(a - a₀) by ring]
    field_simp [hne, hdn]
    rw [mul_comm (∫ x in a₀..b, w x * φ₀ x * φ a x) (lam a - lam₀), hw_a]
    linear_combination φ₀ a₀ * hbc_aa - φ a a₀ * hbc₀_a
  exact hasDerivAt_of_tendsto_Ioi_Iio hgt hlt

private lemma robinPrincipal_reflect {p r w : ℝ → ℝ} {a b κa κb : ℝ}
    (hab : a < b) (hp : ContDiff ℝ 1 p) (hp_pos : ∀ x : ℝ, 0 < p x)
    (hr : ContinuousOn r (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hw_pos : ∀ x ∈ Icc a b, 0 < w x) :
    robinPrincipalEigenvalue p r w a b κa κb =
      robinPrincipalEigenvalue (fun y ↦ p (-y)) (fun y ↦ r (-y)) (fun y ↦ w (-y))
        (-b) (-a) κb κa ∧
    robinPrincipalEigenfun p r w a b κa κb b =
      robinPrincipalEigenfun (fun y ↦ p (-y)) (fun y ↦ r (-y)) (fun y ↦ w (-y))
        (-b) (-a) κb κa (-b) := by
  set p' : ℝ → ℝ := fun y ↦ p (-y); set r' : ℝ → ℝ := fun y ↦ r (-y)
  set w' : ℝ → ℝ := fun y ↦ w (-y); set lam₀ := robinPrincipalEigenvalue p r w a b κa κb
  set φ₀ := robinPrincipalEigenfun p r w a b κa κb; set u : ℝ → ℝ := fun y ↦ φ₀ (-y)
  have hab' : -b < -a := neg_lt_neg hab
  have hmap : MapsTo Neg.neg (Icc (-b) (-a)) (Icc a b) := fun _ hx ↦
    ⟨le_neg.2 hx.2, neg_le.2 hx.1⟩
  have hp' : ContDiff ℝ 1 p' := hp.comp contDiff_neg
  have hr' : ContinuousOn r' (Icc (-b) (-a)) := hr.comp continuous_neg.continuousOn hmap
  have hw' : ContinuousOn w' (Icc (-b) (-a)) := hw.comp continuous_neg.continuousOn hmap
  have hp'_pos : ∀ y ∈ Icc (-b) (-a), 0 < p' y := fun y _ ↦ hp_pos (-y)
  have hw'_pos : ∀ y ∈ Icc (-b) (-a), 0 < w' y := fun y hy ↦ hw_pos (-y) (hmap hy)
  have hφ₀_c2 :=
    contDiff_two_robinPrincipalEigenfun (κa := κa) (κb := κb) hab hp hr hw hp_pos hw_pos
  have hu_c2 : ContDiff ℝ 2 u := hφ₀_c2.comp contDiff_neg
  obtain ⟨hφ₀_d, hpu₀_d, hbc₀_a, hbc₀_b, _⟩ :=
    global_deriv_eq_of_robinPrincipal (κa := κa) (κb := κb) hab hp hr hw hp_pos hw_pos
  have hdu : ∀ y : ℝ, deriv u y = -deriv φ₀ (-y) := fun y ↦
    (((hφ₀_d (-y)).comp y (hasDerivAt_neg y)).congr_deriv (mul_neg_one _)).deriv
  have heig' : IsRobinSturmLiouvilleEigenpair p' r' w' (-b) (-a) κb κa lam₀ u := by
    refine (isRobinSturmLiouvilleEigenpair_iff_deriv hab' hp' hu_c2).2 ⟨fun y hy ↦ ?_, ?_, ?_⟩
    · have hpu' : HasDerivAt (fun z ↦ p' z * deriv u z) (-((r' y - lam₀ * w' y) * u y)) y :=
        ((((hpu₀_d (-y) (hmap hy)).comp y (hasDerivAt_neg y)).neg).congr_of_eventuallyEq
          (Eventually.of_forall fun z ↦ by
            simp only [Pi.neg_apply, Function.comp_apply, p', hdu z, mul_neg]; rfl)).congr_deriv
          (by simp only [r', w', u]; ring)
      linarith only [hpu'.deriv]
    · simp only [p', u, hdu, neg_neg]; linarith only [hbc₀_b]
    · simp only [p', u, hdu, neg_neg]; linarith only [hbc₀_a]
  have hu_pos : ∀ y ∈ Ioo (-b) (-a), 0 < u y := fun y hy ↦
    robinPrincipalEigenfun_pos hab hp.contDiffOn hr hw (fun x _ ↦ hp_pos x) hw_pos (-y)
      (Ioo_subset_Icc_self ⟨lt_neg.2 hy.2, neg_lt.2 hy.1⟩)
  have hnorm' : ∫ y in -b..-a, w' y * u y ^ 2 = 1 := by
    rw [show (fun y ↦ w' y * u y ^ 2) = fun y ↦ (fun x ↦ w x * φ₀ x ^ 2) (-y) from rfl,
      show ∫ y in -b..-a, (fun x ↦ w x * φ₀ x ^ 2) (-y) = ∫ x in a..b, w x * φ₀ x ^ 2 from by
        simpa only [neg_neg] using
          intervalIntegral.integral_comp_neg (fun x ↦ w x * φ₀ x ^ 2) (a := -b) (b := -a)]
    exact integral_robinPrincipalEigenfun_sq (κa := κa) (κb := κb)
      hab hp.contDiffOn hr hw (fun x _ ↦ hp_pos x) hw_pos
  refine ⟨eq_robinPrincipalEigenvalue_of_pos_on_Ioo hp'.contDiffOn hr' hw' hp'_pos hw'_pos
      heig' hu_pos, ?_⟩
  simpa only [u, neg_neg] using eqOn_robinPrincipalEigenfun_of_pos_on_Ioo
    hp'.contDiffOn hr' hw' hp'_pos hw'_pos heig' hu_pos hnorm' (left_mem_Icc.2 hab'.le)

/-- **Kong–Zettl right-endpoint derivative** of `ODE.robinPrincipalEigenvalue` with respect to
`b` at `b₀`, allowing `b`-dependent Robin parameter `κb b` (`HasDerivAt κb κb' b₀`). -/
theorem hasDerivAt_robinPrincipalEigenvalue_right
    {p r w κb : ℝ → ℝ} {a b₀ B κa κb' : ℝ}
    (hab₀ : a < b₀) (hB : b₀ < B)
    (hp : ContDiff ℝ 1 p) (hp_pos : ∀ x : ℝ, 0 < p x)
    (hr : ContinuousOn r (Icc a B)) (hw : ContinuousOn w (Icc a B))
    (hw_pos : ∀ x ∈ Icc a B, 0 < w x) (hκb : HasDerivAt κb κb' b₀) :
    let lam₀ := robinPrincipalEigenvalue p r w a b₀ κa (κb b₀)
    let φ₀ := robinPrincipalEigenfun p r w a b₀ κa (κb b₀)
    HasDerivAt
      (fun b ↦ robinPrincipalEigenvalue p r w a b κa (κb b))
      (-(φ₀ b₀ ^ 2) * (lam₀ * w b₀ - r b₀ - κb' - κb b₀ ^ 2 / p b₀))
      b₀ := by
  intro lam₀ φ₀
  set p' : ℝ → ℝ := fun y ↦ p (-y); set r' : ℝ → ℝ := fun y ↦ r (-y)
  set w' : ℝ → ℝ := fun y ↦ w (-y); set κa' : ℝ → ℝ := fun y ↦ κb (-y)
  have hmap : MapsTo Neg.neg (Icc (-B) (-a)) (Icc a B) := fun _ hx ↦
    ⟨le_neg.2 hx.2, neg_le.2 hx.1⟩
  have hκa' : HasDerivAt κa' (-κb') (-b₀) :=
    (((by simpa only [neg_neg] using hκb : HasDerivAt κb κb' (-(-b₀))).comp (-b₀)
      (hasDerivAt_neg (-b₀))).congr_deriv (by ring))
  have hcomp :
      HasDerivAt (fun b ↦ robinPrincipalEigenvalue p' r' w' (-b) (-a) (κa' (-b)) κa) _ b₀ :=
    (hasDerivAt_robinPrincipalEigenvalue_left (p := p') (r := r') (w := w') (κa := κa')
      (A := -B) (a₀ := -b₀) (b := -a) (κa' := -κb') (κb := κa)
      (neg_lt_neg hB) (neg_lt_neg hab₀) (hp.comp contDiff_neg) (fun y ↦ hp_pos (-y))
      (hr.comp continuous_neg.continuousOn hmap) (hw.comp continuous_neg.continuousOn hmap)
      (fun y hy ↦ hw_pos (-y) (hmap hy)) hκa').comp b₀ (hasDerivAt_neg b₀)
  have href₀ := robinPrincipal_reflect (κa := κa) (κb := κb b₀) hab₀ hp hp_pos
    (hr.mono (Icc_subset_Icc_right hB.le)) (hw.mono (Icc_subset_Icc_right hB.le))
    fun x hx ↦ hw_pos x (Icc_subset_Icc_right hB.le hx)
  refine (hcomp.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [p', r', w', κa', neg_neg] at href₀ ⊢; rw [← href₀.1, ← href₀.2]; ring
  · filter_upwards [(eventually_gt_nhds hab₀).and (eventually_lt_nhds hB)] with b hb
    simpa only [κa', neg_neg] using
      (robinPrincipal_reflect (κa := κa) (κb := κb b) hb.1 hp hp_pos
        (hr.mono (Icc_subset_Icc_right hb.2.le)) (hw.mono (Icc_subset_Icc_right hb.2.le))
        fun x hx ↦ hw_pos x (Icc_subset_Icc_right hb.2.le hx)).1

/-- **Kong–Zettl / Hellmann–Feynman parameter derivative** of `ODE.robinPrincipalEigenvalue`
with respect to a parameter `θ` entering `(p θ, r θ, w θ, κa θ, κb θ)` on a fixed interval
`[a, b]`. -/
theorem hasDerivAt_robinPrincipalEigenvalue_param
    {p r w : ℝ → ℝ → ℝ} {κa κb dp dr dw : ℝ → ℝ} {a b θ₀ dκa dκb : ℝ}
    (hab : a < b)
    (hp₀ : ContDiff ℝ 1 (p θ₀)) (hp₀_pos : ∀ x : ℝ, 0 < p θ₀ x)
    (hr₀ : ContinuousOn (r θ₀) (Icc a b)) (hw₀ : ContinuousOn (w θ₀) (Icc a b))
    (hw₀_pos : ∀ x ∈ Icc a b, 0 < w θ₀ x)
    (hp_ev : ∀ᶠ θ in 𝓝 θ₀, ContDiffOn ℝ 1 (p θ) (Icc a b))
    (hr_ev : ∀ᶠ θ in 𝓝 θ₀, ContinuousOn (r θ) (Icc a b))
    (hw_ev : ∀ᶠ θ in 𝓝 θ₀, ContinuousOn (w θ) (Icc a b))
    (hdp : ContinuousOn dp (Icc a b)) (hdr : ContinuousOn dr (Icc a b))
    (hdw : ContinuousOn dw (Icc a b))
    (hp_slope : TendstoUniformlyOn (fun θ x ↦ (p θ x - p θ₀ x) / (θ - θ₀)) dp (𝓝[≠] θ₀) (Icc a b))
    (hr_slope : TendstoUniformlyOn (fun θ x ↦ (r θ x - r θ₀ x) / (θ - θ₀)) dr (𝓝[≠] θ₀) (Icc a b))
    (hw_slope : TendstoUniformlyOn (fun θ x ↦ (w θ x - w θ₀ x) / (θ - θ₀)) dw (𝓝[≠] θ₀) (Icc a b))
    (hκa : HasDerivAt κa dκa θ₀) (hκb : HasDerivAt κb dκb θ₀) :
    let lam₀ := robinPrincipalEigenvalue (p θ₀) (r θ₀) (w θ₀) a b (κa θ₀) (κb θ₀)
    let φ₀ := robinPrincipalEigenfun (p θ₀) (r θ₀) (w θ₀) a b (κa θ₀) (κb θ₀)
    HasDerivAt
      (fun θ ↦ robinPrincipalEigenvalue (p θ) (r θ) (w θ) a b (κa θ) (κb θ))
      (dκa * φ₀ a ^ 2 + dκb * φ₀ b ^ 2 +
        ∫ x in a..b, (dr x * φ₀ x ^ 2 - dp x * deriv φ₀ x ^ 2 - lam₀ * dw x * φ₀ x ^ 2))
      θ₀ := by
  intro lam₀ φ₀
  set L : ℝ := dκa * φ₀ a ^ 2 + dκb * φ₀ b ^ 2 +
    ∫ x in a..b, (dr x * φ₀ x ^ 2 - dp x * deriv φ₀ x ^ 2 - lam₀ * dw x * φ₀ x ^ 2)
  set lam : ℝ → ℝ := fun θ ↦ robinPrincipalEigenvalue (p θ) (r θ) (w θ) a b (κa θ) (κb θ)
  set φ : ℝ → ℝ → ℝ := fun θ ↦ robinPrincipalEigenfun (p θ) (r θ) (w θ) a b (κa θ) (κb θ)
  have hp_unif := tendstoUniformlyOn_of_slope hab.le hdp hp_slope
  have hr_unif := tendstoUniformlyOn_of_slope hab.le hdr hr_slope
  have hw_unif := tendstoUniformlyOn_of_slope hab.le hdw hw_slope
  obtain ⟨pmin, hpmin, hp_ev_pos⟩ := eventually_uniform_pos_on_Icc hab.le
    hp₀.continuous.continuousOn (fun x _ ↦ hp₀_pos x) hp_unif
  obtain ⟨wmin, hwmin, hw_ev_pos⟩ := eventually_uniform_pos_on_Icc hab.le hw₀ hw₀_pos hw_unif
  obtain ⟨hφ_unif, hdφ_unif⟩ := tendstoUniformlyOn_robinPrincipalEigenfun (P := ℝ) (F := 𝓝 θ₀)
    (q₀ := θ₀) hab hp₀ hp₀_pos hr₀ hw₀ hw₀_pos hκa.continuousAt.tendsto hκb.continuousAt.tendsto
    hp_ev hr_ev hw_ev hp_unif hr_unif hw_unif
  have hφ₀_c2 : ContDiff ℝ 2 φ₀ :=
    contDiff_two_robinPrincipalEigenfun hab hp₀ hr₀ hw₀ hp₀_pos hw₀_pos
  have hφ₀_cont : ContinuousOn φ₀ (Icc a b) := hφ₀_c2.continuous.continuousOn
  have hdφ₀_cont : ContinuousOn (deriv φ₀) (Icc a b) :=
    (contDiff_one_iff_deriv.1 (hφ₀_c2.of_le one_le_two)).2.continuousOn
  have hφ₀_norm := integral_robinPrincipalEigenfun_sq (κa := κa θ₀) (κb := κb θ₀)
    hab hp₀.contDiffOn hr₀ hw₀ (fun x _ ↦ hp₀_pos x) hw₀_pos
  obtain ⟨hφ₀_d, _, _, _, hdw₀⟩ := global_deriv_eq_of_robinPrincipal (κa := κa θ₀) (κb := κb θ₀)
    hab hp₀ hr₀ hw₀ hp₀_pos hw₀_pos
  have heig₀ := isRobinSturmLiouvilleEigenpair_robinPrincipal (κa := κa θ₀) (κb := κb θ₀)
    hab hp₀.contDiffOn hr₀ hw₀ (fun x _ ↦ hp₀_pos x) hw₀_pos
  have huniq : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hreg_ev : ∀ᶠ θ in 𝓝 θ₀, ContDiffOn ℝ 1 (p θ) (Icc a b) ∧ ContinuousOn (r θ) (Icc a b) ∧
      ContinuousOn (w θ) (Icc a b) ∧ (∀ x ∈ Icc a b, 0 < p θ x) ∧
      (∀ x ∈ Icc a b, 0 < w θ x) :=
    (hp_ev.and (hr_ev.and (hw_ev.and (hp_ev_pos.and hw_ev_pos)))).mono
      fun _ ⟨hpc, hrc, hwc, hpp, hwp⟩ ↦ ⟨hpc, hrc, hwc,
        fun x hx ↦ hpmin.trans_le (hpp x hx), fun x hx ↦ hwmin.trans_le (hwp x hx)⟩
  obtain ⟨Mw₀, hMw₀_nn, hMw₀_bd⟩ := exists_bound_abs_on_Icc hab.le hw₀
  obtain ⟨Mφ₀, hMφ₀_nn, hMφ₀_bd⟩ := exists_bound_abs_on_Icc hab.le hφ₀_cont
  obtain ⟨Mdφ₀, hMdφ₀_nn, hMdφ₀_bd⟩ := exists_bound_abs_on_Icc hab.le hdφ₀_cont
  obtain ⟨Mdp, hMdp_nn, hMdp_bd⟩ := exists_bound_abs_on_Icc hab.le hdp
  obtain ⟨Mdr, hMdr_nn, hMdr_bd⟩ := exists_bound_abs_on_Icc hab.le hdr
  obtain ⟨Mdw, hMdw_nn, hMdw_bd⟩ := exists_bound_abs_on_Icc hab.le hdw
  obtain ⟨Mφ2, hMφ2_nn, hMφ2_bd⟩ := exists_bound_abs_on_Icc hab.le (hφ₀_cont.mul hφ₀_cont)
  have hden_tend : Tendsto (fun θ ↦ ∫ x in a..b, w θ x * φ₀ x * φ θ x) (𝓝 θ₀) (𝓝 1) := by
    have hden_unif := tendstoUniformlyOn_mul_bounded hMw₀_nn hMφ2_nn hMw₀_bd hMφ2_bd hw_unif
      (tendstoUniformlyOn_mul_bounded hMφ₀_nn hMφ₀_nn hMφ₀_bd hMφ₀_bd
        tendstoUniformlyOn_const_self hφ_unif)
    rw [← (by simpa only [sq] using hφ₀_norm : ∫ x in a..b, w θ₀ x * (φ₀ x * φ₀ x) = 1)]
    refine (tendsto_integral_fixed_of_tendstoUniformlyOn (f := fun θ x ↦ w θ x * (φ₀ x * φ θ x))
      hab (hw₀.mul (hφ₀_cont.mul hφ₀_cont)) (hreg_ev.mono fun θ ⟨hpc, hrc, hwc, hpp, hwp⟩ ↦
        hwc.mul (hφ₀_cont.mul (contDiffOn_robinPrincipalEigenfun (κa := κa θ) (κb := κb θ)
          hab hpc hrc hwc hpp hwp).continuousOn)) hden_unif).congr
      fun θ ↦ intervalIntegral.integral_congr fun x _ ↦ by ring
  have hφ_pt : ∀ x ∈ Icc a b, Tendsto (fun θ ↦ φ θ x) (𝓝 θ₀) (𝓝 (φ₀ x)) := fun x hx ↦
    Metric.tendsto_nhds.2 fun ε hε ↦ ((Metric.tendstoUniformlyOn_iff.1 hφ_unif) ε hε).mono
      fun θ hq ↦ by simpa only [dist_comm] using hq x hx
  set J : ℝ → ℝ → ℝ := fun θ x ↦ (r θ x - r θ₀ x) * (φ₀ x * φ θ x) -
    (p θ x - p θ₀ x) * (deriv φ₀ x * derivWithin (φ θ) (Icc a b) x) -
    lam₀ * (w θ x - w θ₀ x) * (φ₀ x * φ θ x)
  set Jq : ℝ → ℝ → ℝ := fun θ x ↦ (r θ x - r θ₀ x) / (θ - θ₀) * (φ₀ x * φ θ x) -
    (p θ x - p θ₀ x) / (θ - θ₀) * (deriv φ₀ x * derivWithin (φ θ) (Icc a b) x) -
    lam₀ * ((w θ x - w θ₀ x) / (θ - θ₀)) * (φ₀ x * φ θ x)
  have hnum_int_tend : Tendsto (fun θ ↦ ∫ x in a..b, Jq θ x) (𝓝[≠] θ₀)
      (𝓝 (∫ x in a..b, (dr x * φ₀ x ^ 2 - dp x * deriv φ₀ x ^ 2 - lam₀ * dw x * φ₀ x ^ 2))) := by
    have hφ_w : TendstoUniformlyOn φ φ₀ (𝓝[≠] θ₀) (Icc a b) := Metric.tendstoUniformlyOn_iff.2
      fun ε hε ↦ (Metric.tendstoUniformlyOn_iff.1 hφ_unif ε hε).filter_mono nhdsWithin_le_nhds
    have hdφ_w : TendstoUniformlyOn (fun θ x ↦ derivWithin (φ θ) (Icc a b) x) (deriv φ₀)
        (𝓝[≠] θ₀) (Icc a b) := Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦
      (Metric.tendstoUniformlyOn_iff.1 hdφ_unif ε hε).filter_mono nhdsWithin_le_nhds
    have hφφ := tendstoUniformlyOn_mul_bounded hMφ₀_nn hMφ₀_nn hMφ₀_bd hMφ₀_bd
      tendstoUniformlyOn_const_self hφ_w
    have hdφφ := tendstoUniformlyOn_mul_bounded hMdφ₀_nn hMdφ₀_nn hMdφ₀_bd hMdφ₀_bd
      tendstoUniformlyOn_const_self hdφ_w
    obtain ⟨Mdφ2, hMdφ2_nn, hMdφ2_bd⟩ := exists_bound_abs_on_Icc hab.le (hdφ₀_cont.mul hdφ₀_cont)
    obtain ⟨Mlw, hMlw_nn, hMlw_bd⟩ := exists_bound_abs_on_Icc hab.le
      (continuousOn_const.mul (hφ₀_cont.mul hφ₀_cont))
    have ht1 := tendstoUniformlyOn_mul_bounded hMdr_nn hMφ2_nn hMdr_bd hMφ2_bd hr_slope hφφ
    have ht2 := tendstoUniformlyOn_mul_bounded hMdp_nn hMdφ2_nn hMdp_bd hMdφ2_bd hp_slope hdφφ
    have ht3 := tendstoUniformlyOn_mul_bounded hMdw_nn hMlw_nn hMdw_bd hMlw_bd hw_slope
      (tendstoUniformlyOn_mul_bounded (abs_nonneg lam₀) hMφ2_nn (fun _ _ ↦ le_rfl) hMφ2_bd
        tendstoUniformlyOn_const_self hφφ)
    have hcont0 : ContinuousOn (fun x ↦ dr x * (φ₀ x * φ₀ x) -
        dp x * (deriv φ₀ x * deriv φ₀ x) - dw x * (lam₀ * (φ₀ x * φ₀ x))) (Icc a b) :=
      ((hdr.mul (hφ₀_cont.mul hφ₀_cont)).sub (hdp.mul (hdφ₀_cont.mul hdφ₀_cont))).sub
        (hdw.mul (continuousOn_const.mul (hφ₀_cont.mul hφ₀_cont)))
    have hcont_ev : ∀ᶠ θ in 𝓝[≠] θ₀, ContinuousOn (fun x ↦
        (r θ x - r θ₀ x) / (θ - θ₀) * (φ₀ x * φ θ x) -
        (p θ x - p θ₀ x) / (θ - θ₀) * (deriv φ₀ x * derivWithin (φ θ) (Icc a b) x) -
        (w θ x - w θ₀ x) / (θ - θ₀) * (lam₀ * (φ₀ x * φ θ x))) (Icc a b) :=
      (hreg_ev.filter_mono nhdsWithin_le_nhds).mono fun θ ⟨hpc, hrc, hwc, hpp, hwp⟩ ↦ by
        have hφθ_c1 := (contDiffOn_robinPrincipalEigenfun (κa := κa θ) (κb := κb θ)
          hab hpc hrc hwc hpp hwp).of_le one_le_two
        exact ((((hrc.sub hr₀).div_const _).mul (hφ₀_cont.mul hφθ_c1.continuousOn)).sub
          (((hpc.continuousOn.sub hp₀.continuous.continuousOn).div_const _).mul
            (hdφ₀_cont.mul ((contDiffOn_one_iff_derivWithin huniq).1 hφθ_c1).2))).sub
          (((hwc.sub hw₀).div_const _).mul (continuousOn_const.mul (hφ₀_cont.mul
            hφθ_c1.continuousOn)))
    exact tendsto_of_eq_limit ((tendsto_integral_fixed_of_tendstoUniformlyOn hab hcont0 hcont_ev
      ((ht1.sub ht2).sub ht3)).congr fun θ ↦
        intervalIntegral.integral_congr fun x _ ↦ by dsimp only [Jq]; ring)
      (intervalIntegral.integral_congr fun x _ ↦ by ring)
  have htot_num : Tendsto (fun θ ↦ ((κa θ - κa θ₀) / (θ - θ₀)) * (φ₀ a * φ θ a) +
      ((κb θ - κb θ₀) / (θ - θ₀)) * (φ₀ b * φ θ b) + ∫ x in a..b, Jq θ x) (𝓝[≠] θ₀) (𝓝 L) := by
    have ht_a := ((hasDerivAt_iff_tendsto_slope.1 hκa).congr fun θ ↦ slope_def_field κa θ₀ θ).mul
      ((tendsto_const_nhds (x := φ₀ a)).mul
        ((hφ_pt a (left_mem_Icc.2 hab.le)).mono_left nhdsWithin_le_nhds))
    have ht_b := ((hasDerivAt_iff_tendsto_slope.1 hκb).congr fun θ ↦ slope_def_field κb θ₀ θ).mul
      ((tendsto_const_nhds (x := φ₀ b)).mul
        ((hφ_pt b (right_mem_Icc.2 hab.le)).mono_left nhdsWithin_le_nhds))
    refine tendsto_of_eq_limit ((ht_a.add ht_b).add hnum_int_tend) ?_
    dsimp only [L]; congr 1; ring
  rw [hasDerivAt_iff_tendsto_slope, ← div_one L]
  refine (htot_num.div (hden_tend.mono_left nhdsWithin_le_nhds) one_ne_zero).congr' ?_
  filter_upwards [hreg_ev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    (hden_tend.mono_left nhdsWithin_le_nhds).eventually
      (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with
    θ ⟨hpc, hrc, hwc, hpp, hwp⟩ hne hden_pos
  have heig_θ := isRobinSturmLiouvilleEigenpair_robinPrincipal (κa := κa θ) (κb := κb θ)
    hab hpc hrc hwc hpp hwp
  have hsol_θ := heig_θ.isSturmLiouvilleSolOn hpc hpp
  have hsol_0 := heig₀.isSturmLiouvilleSolOn hp₀.contDiffOn (fun x _ ↦ hp₀_pos x)
  have hφθ_c1 := (contDiffOn_robinPrincipalEigenfun (κa := κa θ) (κb := κb θ)
    hab hpc hrc hwc hpp hwp).of_le one_le_two
  set F : ℝ → ℝ := fun x ↦ φ₀ x * (p θ x * derivWithin (φ θ) (Icc a b) x) -
    φ θ x * (p θ₀ x * derivWithin φ₀ (Icc a b) x)
  set F' : ℝ → ℝ := fun x ↦ (lam θ - lam₀) * (w θ x * φ₀ x * φ θ x) - J θ x
  have hFd : ∀ x ∈ Icc a b, HasDerivWithinAt F (F' x) (Icc a b) x := fun x hx ↦ by
    refine (((hφ₀_d x).hasDerivWithinAt.mul (hsol_θ.hasDerivWithinAt_right hx)).sub
      ((hsol_θ.hasDerivWithinAt_left hx).mul (hsol_0.hasDerivWithinAt_right hx))).congr_deriv ?_
    rw [mul_div_cancel_left₀ (derivWithin (φ θ) (Icc a b) x) (hpp x hx).ne', hdw₀ x hx]
    dsimp only [F', J]; ring
  have hJ_cont : ContinuousOn (J θ) (Icc a b) := (((hrc.sub hr₀).mul
    (hφ₀_cont.mul hφθ_c1.continuousOn)).sub
      ((hpc.continuousOn.sub hp₀.continuous.continuousOn).mul
        (hdφ₀_cont.mul ((contDiffOn_one_iff_derivWithin huniq).1 hφθ_c1).2))).sub
    ((continuousOn_const.mul (hwc.sub hw₀)).mul (hφ₀_cont.mul hφθ_c1.continuousOn))
  have hi1 : IntervalIntegrable (fun x ↦ (lam θ - lam₀) * (w θ x * φ₀ x * φ θ x)) volume a b :=
    (continuousOn_const.mul
      ((hwc.mul hφ₀_cont).mul hφθ_c1.continuousOn)).intervalIntegrable_of_Icc (μ := volume) hab.le
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc (f := F) (f' := F') hab.le hFd
    ((continuousOn_const.mul ((hwc.mul hφ₀_cont).mul hφθ_c1.continuousOn)).sub hJ_cont)
  rw [intervalIntegral.integral_sub (μ := volume) hi1
    (hJ_cont.intervalIntegrable_of_Icc (μ := volume) hab.le),
    intervalIntegral.integral_const_mul] at hftc
  have hdiff_id : (lam θ - lam₀) * (∫ x in a..b, w θ x * φ₀ x * φ θ x) =
      (κa θ - κa θ₀) * (φ₀ a * φ θ a) + (κb θ - κb θ₀) * (φ₀ b * φ θ b) +
      ∫ x in a..b, J θ x := by
    dsimp only [F] at hftc
    linear_combination hftc + φ₀ b * heig_θ.right_bc - φ θ b * heig₀.right_bc -
      φ₀ a * heig_θ.left_bc + φ θ a * heig₀.left_bc
  have hdiv_int : (∫ x in a..b, Jq θ x) = (θ - θ₀)⁻¹ * ∫ x in a..b, J θ x :=
    (intervalIntegral.integral_congr fun x _ ↦ by dsimp only [Jq, J]; ring).trans
      (intervalIntegral.integral_const_mul (θ - θ₀)⁻¹ (J θ))
  have hθne : θ - θ₀ ≠ 0 := sub_ne_zero.2 hne
  have hdn : ∫ x in a..b, w θ x * φ₀ x * φ θ x ≠ 0 := by linarith only [hden_pos]
  dsimp only [Pi.div_apply]; rw [slope_def_field, hdiv_int, show lam θ₀ = lam₀ from rfl]
  field_simp [hθne, hdn]; linear_combination -hdiff_id

end EndpointAndParamDerivatives

/-! ### 3. Joint Fréchet Differentiability and $C^1$ Regularity -/

section JointRegularity

private lemma continuousAt_robinPrincipal_partials {U : Set ℝ} (hU : IsOpen U)
    {p r w dp dr dw : ℝ → ℝ → ℝ}
    (hp_cont : ContinuousOn (fun q : ℝ × ℝ ↦ p q.1 q.2) (U ×ˢ univ))
    (hr_cont : ContinuousOn (fun q : ℝ × ℝ ↦ r q.1 q.2) (U ×ˢ univ))
    (hw_cont : ContinuousOn (fun q : ℝ × ℝ ↦ w q.1 q.2) (U ×ˢ univ))
    (hp_c1 : ∀ θ ∈ U, ContDiff ℝ 1 (p θ))
    (hp_pos : ∀ θ ∈ U, ∀ x : ℝ, 0 < p θ x) (hw_pos : ∀ θ ∈ U, ∀ x : ℝ, 0 < w θ x)
    (hdp_cont : ContinuousOn (fun q : ℝ × ℝ ↦ dp q.1 q.2) (U ×ˢ univ))
    (hdr_cont : ContinuousOn (fun q : ℝ × ℝ ↦ dr q.1 q.2) (U ×ˢ univ))
    (hdw_cont : ContinuousOn (fun q : ℝ × ℝ ↦ dw q.1 q.2) (U ×ˢ univ))
    {z₀ : ℝ × ℝ × ℝ × ℝ × ℝ} (hz₀ : z₀.1 < z₀.2.1 ∧ z₀.2.2.1 ∈ U) :
    let lam : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun z ↦
      robinPrincipalEigenvalue (p z.2.2.1) (r z.2.2.1) (w z.2.2.1) z.1 z.2.1 z.2.2.2.1 z.2.2.2.2
    let φ : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ → ℝ := fun z ↦
      robinPrincipalEigenfun (p z.2.2.1) (r z.2.2.1) (w z.2.2.1) z.1 z.2.1 z.2.2.2.1 z.2.2.2.2
    ContinuousAt lam z₀ ∧ ContinuousAt (fun z ↦ φ z z.1) z₀ ∧
    ContinuousAt (fun z ↦ φ z z.2.1) z₀ ∧
    ContinuousAt (fun z ↦ ∫ x in z.1..z.2.1,
      (dr z.2.2.1 x * φ z x ^ 2 - dp z.2.2.1 x * deriv (φ z) x ^ 2 -
        lam z * dw z.2.2.1 x * φ z x ^ 2)) z₀ := by
  intro lam φ
  set a₀ := z₀.1; set b₀ := z₀.2.1; set θ₀ := z₀.2.2.1; set A := a₀ - 1; set B := b₀ + 1
  have hA₀ : A ≤ a₀ := by linarith only
  have hB₀ : b₀ ≤ B := by linarith only
  have hAB : A ≤ B := by linarith only [hz₀.1]
  set av : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := Prod.fst; set bv : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun z ↦ z.2.1
  have ha_t : Tendsto av (𝓝 z₀) (𝓝 a₀) := continuous_fst.continuousAt
  have hb_t : Tendsto bv (𝓝 z₀) (𝓝 b₀) := (continuous_fst.comp continuous_snd).continuousAt
  have hθ_t : Tendsto (fun z : ℝ × ℝ × ℝ × ℝ × ℝ ↦ z.2.2.1) (𝓝 z₀) (𝓝 θ₀) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt
  have hκa_t : Tendsto (fun z : ℝ × ℝ × ℝ × ℝ × ℝ ↦ z.2.2.2.1) (𝓝 z₀) (𝓝 z₀.2.2.2.1) :=
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousAt
  have hκb_t : Tendsto (fun z : ℝ × ℝ × ℝ × ℝ × ℝ ↦ z.2.2.2.2) (𝓝 z₀) (𝓝 z₀.2.2.2.2) :=
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousAt
  have hS5 : IsOpen {z : ℝ × ℝ × ℝ × ℝ × ℝ | z.1 < z.2.1 ∧ z.2.2.1 ∈ U} :=
    (isOpen_lt continuous_fst (continuous_fst.comp continuous_snd)).inter
      (hU.preimage (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  have hz_ev : ∀ᶠ z in 𝓝 z₀, z.1 < z.2.1 ∧ z.2.2.1 ∈ U ∧ A ≤ z.1 ∧ z.2.1 ≤ B := by
    filter_upwards [hS5.mem_nhds hz₀,
      ha_t.eventually (Ici_mem_nhds (by linarith only : A < a₀)),
      hb_t.eventually (Iic_mem_nhds (by linarith only : b₀ < B))] with z h1 h2 h3
    exact ⟨h1.1, h1.2, h2, h3⟩
  have hslice : ∀ {f : ℝ → ℝ → ℝ}, ContinuousOn (fun q : ℝ × ℝ ↦ f q.1 q.2) (U ×ˢ univ) →
      ∀ {θ}, θ ∈ U → ContinuousOn (f θ) (Icc A B) := fun hf _ hθ ↦
    hf.comp (continuous_const.prodMk continuous_id).continuousOn fun _ _ ↦ ⟨hθ, trivial⟩
  have hunif_θ : ∀ {f : ℝ → ℝ → ℝ}, ContinuousOn (fun q : ℝ × ℝ ↦ f q.1 q.2) (U ×ˢ univ) →
      TendstoUniformlyOn (fun z : ℝ × ℝ × ℝ × ℝ × ℝ ↦ f z.2.2.1) (f θ₀) (𝓝 z₀) (Icc A B) :=
    fun {f} hf ↦ Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ hθ_t.eventually
      (p := fun θ ↦ ∀ x ∈ Icc A B, dist (f θ₀ x) (f θ x) < ε)
      ((Metric.tendstoUniformlyOn_iff.1 (tendstoUniformlyOn_Icc_of_jointContinuous hU hz₀.2 hf))
        ε hε)
  have hp_ev : ∀ᶠ z in 𝓝 z₀, ContDiffOn ℝ 1 (p z.2.2.1) (Icc A B) :=
    hz_ev.mono fun _ h ↦ (hp_c1 _ h.2.1).contDiffOn
  have hsub_ab : ∀ᶠ z in 𝓝 z₀, A ≤ z.1 ∧ z.2.1 ≤ B := hz_ev.mono fun _ h ↦ ⟨h.2.2.1, h.2.2.2⟩
  have hlam : ContinuousAt lam z₀ := tendsto_robinPrincipalEigenvalue (q₀ := z₀) hz₀.1 hA₀ hB₀
    (hp_c1 θ₀ hz₀.2) (hp_pos θ₀ hz₀.2) (hslice hr_cont hz₀.2) (hslice hw_cont hz₀.2)
    (fun x _ ↦ hw_pos θ₀ hz₀.2 x) ha_t hb_t hsub_ab hκa_t hκb_t hp_ev
    (hz_ev.mono fun _ h ↦ hslice hr_cont h.2.1) (hz_ev.mono fun _ h ↦ hslice hw_cont h.2.1)
    (hunif_θ hp_cont) (hunif_θ hr_cont) (hunif_θ hw_cont)
  have hunif := tendsto_robinPrincipalEigenfun_uniform (q₀ := z₀) hz₀.1 hA₀ hB₀
    (hp_c1 θ₀ hz₀.2) (hp_pos θ₀ hz₀.2) (hslice hr_cont hz₀.2) (hslice hw_cont hz₀.2)
    (fun x _ ↦ hw_pos θ₀ hz₀.2 x) ha_t hb_t hsub_ab hκa_t hκb_t hp_ev
    (hz_ev.mono fun _ h ↦ hslice hr_cont h.2.1) (hz_ev.mono fun _ h ↦ hslice hw_cont h.2.1)
    (hunif_θ hp_cont) (hunif_θ hr_cont) (hunif_θ hw_cont)
  have hφ₀_c2 : ContDiff ℝ 2 (φ z₀) := contDiff_two_robinPrincipalEigenfun hz₀.1
    (hp_c1 θ₀ hz₀.2) ((hslice hr_cont hz₀.2).mono (Icc_subset_Icc hA₀ hB₀))
    ((hslice hw_cont hz₀.2).mono (Icc_subset_Icc hA₀ hB₀))
    (hp_pos θ₀ hz₀.2) fun x _ ↦ hw_pos θ₀ hz₀.2 x
  have hφ₀_c : ContinuousOn (φ z₀) (Icc A B) := hφ₀_c2.continuous.continuousOn
  have hdφ₀_c : Continuous (deriv (φ z₀)) :=
    (contDiff_one_iff_deriv.1 (hφ₀_c2.of_le one_le_two)).2
  refine ⟨hlam,
    tendsto_robinPrincipalEigenfun_at hz₀.1 (left_mem_Icc.2 hz₀.1.le) hφ₀_c2.continuous ha_t
      (hz_ev.mono fun _ h ↦ left_mem_Icc.2 h.1.le)
      fun ε hε ↦ (hunif ε hε).mono fun _ h x hx ↦ (h x hx).1,
    tendsto_robinPrincipalEigenfun_at hz₀.1 (right_mem_Icc.2 hz₀.1.le) hφ₀_c2.continuous hb_t
      (hz_ev.mono fun _ h ↦ right_mem_Icc.2 h.1.le)
      fun ε hε ↦ (hunif ε hε).mono fun _ h x hx ↦ (h x hx).1, ?_⟩
  have hsub_ev : ∀ᶠ z in 𝓝 z₀, Icc (av z) (bv z) ⊆ Icc A B :=
    hz_ev.mono fun _ h ↦ Icc_subset_Icc h.2.2.1 h.2.2.2
  have hφ_x := tendsto_Icc_unif_of_projIcc hz₀.1 hA₀ hB₀ ha_t hb_t hsub_ev
    hφ₀_c fun ε hε ↦ (hunif ε hε).mono fun _ h x hx ↦ (h x hx).1
  have hdφ_x : ∀ ε > 0, ∀ᶠ z in 𝓝 z₀, ∀ x ∈ Icc (av z) (bv z),
      |deriv (φ z) x - deriv (φ z₀) x| < ε :=
    tendsto_Icc_unif_of_projIcc hz₀.1 hA₀ hB₀ ha_t hb_t hsub_ev hdφ₀_c.continuousOn
      fun ε hε ↦ (hz_ev.and (hunif ε hε)).mono fun z ⟨hz, hzu⟩ x hx ↦ by
        have hss := Icc_subset_Icc hz.2.2.1 hz.2.2.2
        rw [← (global_deriv_eq_of_robinPrincipal (κa := z.2.2.2.1) (κb := z.2.2.2.2) hz.1
          (hp_c1 _ hz.2.1) ((hslice hr_cont hz.2.1).mono hss) ((hslice hw_cont hz.2.1).mono hss)
          (hp_pos _ hz.2.1) fun y _ ↦ hw_pos _ hz.2.1 y).2.2.2.2 x hx]
        exact (hzu x hx).2
  obtain ⟨Mφ, hMφ_nn, hMφ⟩ := exists_bound_abs_on_Icc hAB hφ₀_c
  obtain ⟨Mdφ, hMdφ_nn, hMdφ⟩ := exists_bound_abs_on_Icc hAB hdφ₀_c.continuousOn
  obtain ⟨Mφ2, hMφ2_nn, hMφ2⟩ := exists_bound_abs_on_Icc hAB (hφ₀_c.pow 2)
  obtain ⟨Mdφ2, hMdφ2_nn, hMdφ2⟩ := exists_bound_abs_on_Icc hAB (hdφ₀_c.continuousOn.pow 2)
  obtain ⟨Mdr, hMdr_nn, hMdr⟩ := exists_bound_abs_on_Icc hAB (hslice hdr_cont hz₀.2)
  obtain ⟨Mdp, hMdp_nn, hMdp⟩ := exists_bound_abs_on_Icc hAB (hslice hdp_cont hz₀.2)
  obtain ⟨Mdw, hMdw_nn, hMdw⟩ := exists_bound_abs_on_Icc hAB (hslice hdw_cont hz₀.2)
  have hφ2_x : ∀ ε > 0, ∀ᶠ z in 𝓝 z₀, ∀ x ∈ Icc (av z) (bv z),
      |φ z x ^ 2 - φ z₀ x ^ 2| < ε := by
    simpa only [sq] using
      eventually_Icc_mul av bv hMφ_nn hMφ_nn hsub_ev hMφ hMφ hφ_x hφ_x
  have hdφ2_x : ∀ ε > 0, ∀ᶠ z in 𝓝 z₀, ∀ x ∈ Icc (av z) (bv z),
      |deriv (φ z) x ^ 2 - deriv (φ z₀) x ^ 2| < ε := by
    simpa only [sq] using
      eventually_Icc_mul av bv hMdφ_nn hMdφ_nn hsub_ev hMdφ hMdφ hdφ_x hdφ_x
  have hrst : ∀ {f : ℝ → ℝ → ℝ}, ContinuousOn (fun q : ℝ × ℝ ↦ f q.1 q.2) (U ×ˢ univ) →
      ∀ ε > 0, ∀ᶠ z in 𝓝 z₀, ∀ x ∈ Icc (av z) (bv z), |f z.2.2.1 x - f θ₀ x| < ε :=
    fun hf ε hε ↦ (hsub_ev.and ((Metric.tendstoUniformlyOn_iff.1 (hunif_θ hf)) ε hε)).mono
      fun _ ⟨hss, h⟩ x hx ↦ by have := h x (hss hx); rwa [Real.dist_eq, abs_sub_comm] at this
  have hlam_ev : ∀ ε > 0, ∀ᶠ z in 𝓝 z₀, ∀ x ∈ Icc (av z) (bv z), |lam z - lam z₀| < ε :=
    fun ε hε ↦ (Metric.tendsto_nhds.1 hlam ε hε).mono
      fun _ h _ _ ↦ by simpa only [Real.dist_eq] using h
  have ht1 := eventually_Icc_mul av bv hMdr_nn hMφ2_nn hsub_ev hMdr hMφ2 (hrst hdr_cont) hφ2_x
  have ht2 := eventually_Icc_mul av bv hMdp_nn hMdφ2_nn hsub_ev hMdp hMdφ2 (hrst hdp_cont) hdφ2_x
  have ht3 := eventually_Icc_mul av bv (mul_nonneg (abs_nonneg _) hMdw_nn) hMφ2_nn hsub_ev
    (fun x hx ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hMdw x hx) (abs_nonneg _))
    hMφ2 (eventually_Icc_mul av bv (abs_nonneg _) hMdw_nn hsub_ev (fun _ _ ↦ le_rfl) hMdw
      hlam_ev (hrst hdw_cont)) hφ2_x
  have hint_c : ∀ z : ℝ × ℝ × ℝ × ℝ × ℝ,
      z.1 < z.2.1 → z.2.2.1 ∈ U → A ≤ z.1 → z.2.1 ≤ B →
      ContinuousOn (fun x ↦ dr z.2.2.1 x * φ z x ^ 2 - dp z.2.2.1 x * deriv (φ z) x ^ 2 -
        lam z * dw z.2.2.1 x * φ z x ^ 2) (Icc A B) := fun z hlt hθ hAz hzB ↦ by
    have hss := Icc_subset_Icc hAz hzB
    have hφ_c2 : ContDiff ℝ 2 (φ z) :=
      contDiff_two_robinPrincipalEigenfun (κa := z.2.2.2.1) (κb := z.2.2.2.2) hlt
        (hp_c1 _ hθ) ((hslice hr_cont hθ).mono hss) ((hslice hw_cont hθ).mono hss)
        (hp_pos _ hθ) fun x _ ↦ hw_pos _ hθ x
    have hdφ_c : ContinuousOn (deriv (φ z)) (Icc A B) :=
      (contDiff_one_iff_deriv.1 (hφ_c2.of_le one_le_two)).2.continuousOn
    exact (((hslice hdr_cont hθ).mul (hφ_c2.continuous.continuousOn.pow 2)).sub
      ((hslice hdp_cont hθ).mul (hdφ_c.pow 2))).sub
      ((continuousOn_const.mul (hslice hdw_cont hθ)).mul (hφ_c2.continuous.continuousOn.pow 2))
  refine tendsto_moving_integral_of_unif hz₀.1 hA₀ hB₀ av bv ha_t hb_t
    (hz_ev.mono fun _ h ↦ ⟨h.1.le, Icc_subset_Icc h.2.2.1 h.2.2.2⟩)
    (hint_c z₀ hz₀.1 hz₀.2 hA₀ hB₀)
    (hz_ev.mono fun z hz ↦
      (hint_c z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2).mono (Icc_subset_Icc hz.2.2.1 hz.2.2.2))
    (eventually_Icc_sub _ _ (eventually_Icc_sub _ _ ht1 ht2) ht3)

private lemma tendstoUniformlyOn_zero_slope {a b θ₀ : ℝ} (f : ℝ → ℝ) :
    TendstoUniformlyOn (fun θ x ↦ (f x - f x) / (θ - θ₀)) 0 (𝓝[≠] θ₀) (Icc a b) :=
  Metric.tendstoUniformlyOn_iff.2 fun _ hε ↦ Eventually.of_forall fun _ _ _ ↦ by
    simpa only [sub_self, zero_div, Pi.zero_apply, dist_self] using hε

private lemma hasDerivAt_robinPrincipalEigenvalue_kappa
    {p r w κa κb : ℝ → ℝ} {a b θ₀ dκa dκb : ℝ} (hab : a < b)
    (hp : ContDiff ℝ 1 p) (hp_pos : ∀ x : ℝ, 0 < p x)
    (hr : ContinuousOn r (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hw_pos : ∀ x ∈ Icc a b, 0 < w x)
    (hκa : HasDerivAt κa dκa θ₀) (hκb : HasDerivAt κb dκb θ₀) :
    let φ₀ := robinPrincipalEigenfun p r w a b (κa θ₀) (κb θ₀)
    HasDerivAt (fun θ ↦ robinPrincipalEigenvalue p r w a b (κa θ) (κb θ))
      (dκa * φ₀ a ^ 2 + dκb * φ₀ b ^ 2) θ₀ := by
  intro φ₀
  exact (hasDerivAt_robinPrincipalEigenvalue_param (p := fun _ ↦ p) (r := fun _ ↦ r)
    (w := fun _ ↦ w) (dp := 0) (dr := 0) (dw := 0) hab hp hp_pos hr hw hw_pos
    (Eventually.of_forall fun _ ↦ hp.contDiffOn) (Eventually.of_forall fun _ ↦ hr)
    (Eventually.of_forall fun _ ↦ hw) continuousOn_const continuousOn_const continuousOn_const
    (tendstoUniformlyOn_zero_slope _) (tendstoUniformlyOn_zero_slope _)
    (tendstoUniformlyOn_zero_slope _) hκa hκb).congr_deriv
      (by dsimp only [φ₀]; simp [intervalIntegral.integral_zero])

/-- **Joint Fréchet differentiability** of `(a, b, θ) ↦ ODE.robinPrincipalEigenvalue (p θ)
(r θ) (w θ) a b (κa q) (κb q)` at any `q₀` with `q₀.1 < q₀.2.1` and `q₀.2.2 ∈ U`, allowing
jointly `C^1` dependence of `(p, r, w)` and Fréchet-differentiable endpoint parameters
`(κa, κb)`. -/
theorem hasFDerivAt_robinPrincipalEigenvalue_prod {U : Set ℝ} (hU : IsOpen U)
    {p r w dp dr dw : ℝ → ℝ → ℝ} {κa κb : ℝ × ℝ × ℝ → ℝ}
    {q₀ : ℝ × ℝ × ℝ} {Dκa Dκb : ℝ × ℝ × ℝ →L[ℝ] ℝ}
    (hq₀ : q₀.1 < q₀.2.1 ∧ q₀.2.2 ∈ U)
    (hp_cont : ContinuousOn (fun q : ℝ × ℝ ↦ p q.1 q.2) (U ×ˢ univ))
    (hr_cont : ContinuousOn (fun q : ℝ × ℝ ↦ r q.1 q.2) (U ×ˢ univ))
    (hw_cont : ContinuousOn (fun q : ℝ × ℝ ↦ w q.1 q.2) (U ×ˢ univ))
    (hp_c1 : ∀ θ ∈ U, ContDiff ℝ 1 (p θ))
    (hp_pos : ∀ θ ∈ U, ∀ x : ℝ, 0 < p θ x) (hw_pos : ∀ θ ∈ U, ∀ x : ℝ, 0 < w θ x)
    (hdp_cont : ContinuousOn (fun q : ℝ × ℝ ↦ dp q.1 q.2) (U ×ˢ univ))
    (hdr_cont : ContinuousOn (fun q : ℝ × ℝ ↦ dr q.1 q.2) (U ×ˢ univ))
    (hdw_cont : ContinuousOn (fun q : ℝ × ℝ ↦ dw q.1 q.2) (U ×ˢ univ))
    (hdp : ∀ θ ∈ U, ∀ x : ℝ, HasDerivAt (fun t ↦ p t x) (dp θ x) θ)
    (hdr : ∀ θ ∈ U, ∀ x : ℝ, HasDerivAt (fun t ↦ r t x) (dr θ x) θ)
    (hdw : ∀ θ ∈ U, ∀ x : ℝ, HasDerivAt (fun t ↦ w t x) (dw θ x) θ)
    (hκa : HasFDerivAt κa Dκa q₀) (hκb : HasFDerivAt κb Dκb q₀) :
    let lam₀ := robinPrincipalEigenvalue (p q₀.2.2) (r q₀.2.2) (w q₀.2.2)
      q₀.1 q₀.2.1 (κa q₀) (κb q₀)
    let φ₀ := robinPrincipalEigenfun (p q₀.2.2) (r q₀.2.2) (w q₀.2.2)
      q₀.1 q₀.2.1 (κa q₀) (κb q₀)
    HasFDerivAt
      (fun q : ℝ × ℝ × ℝ ↦
        robinPrincipalEigenvalue (p q.2.2) (r q.2.2) (w q.2.2) q.1 q.2.1 (κa q) (κb q))
      ((φ₀ q₀.1 ^ 2 *
          (-(κa q₀ ^ 2 / p q₀.2.2 q₀.1) - r q₀.2.2 q₀.1 + lam₀ * w q₀.2.2 q₀.1)) •
          ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (-(φ₀ q₀.2.1 ^ 2) *
          (lam₀ * w q₀.2.2 q₀.2.1 - r q₀.2.2 q₀.2.1 - κb q₀ ^ 2 / p q₀.2.2 q₀.2.1)) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        (∫ x in q₀.1..q₀.2.1, (dr q₀.2.2 x * φ₀ x ^ 2 - dp q₀.2.2 x * deriv φ₀ x ^ 2 -
          lam₀ * dw q₀.2.2 x * φ₀ x ^ 2)) •
          (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        φ₀ q₀.1 ^ 2 • Dκa + φ₀ q₀.2.1 ^ 2 • Dκb)
      q₀ := by
  intro lam₀ φ₀
  set Λ : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun z ↦
    robinPrincipalEigenvalue (p z.2.2.1) (r z.2.2.1) (w z.2.2.1) z.1 z.2.1 z.2.2.2.1 z.2.2.2.2
  set Φ : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ → ℝ := fun z ↦
    robinPrincipalEigenfun (p z.2.2.1) (r z.2.2.1) (w z.2.2.1) z.1 z.2.1 z.2.2.2.1 z.2.2.2.2
  set z₀ : ℝ × ℝ × ℝ × ℝ × ℝ := (q₀.1, q₀.2.1, q₀.2.2, κa q₀, κb q₀)
  have hslice : ∀ {f : ℝ → ℝ → ℝ}, ContinuousOn (fun q : ℝ × ℝ ↦ f q.1 q.2) (U ×ˢ univ) →
      ∀ {θ}, θ ∈ U → ∀ s, ContinuousOn (f θ) s := fun hf _ hθ _ ↦
    hf.comp (continuous_const.prodMk continuous_id).continuousOn fun _ _ ↦ ⟨hθ, trivial⟩
  have hpart := continuousAt_robinPrincipal_partials hU hp_cont hr_cont hw_cont hp_c1 hp_pos
    hw_pos hdp_cont hdr_cont hdw_cont (z₀ := z₀) hq₀
  let D₁ : ℝ →L[ℝ] ℝ := (1 : ℝ →L[ℝ] ℝ).smulRight (Φ z₀ z₀.2.1 ^ 2)
  have hd_κb : HasFDerivAt (fun y : ℝ ↦ Λ (z₀.1, z₀.2.1, z₀.2.2.1, z₀.2.2.2.1, y))
      D₁ z₀.2.2.2.2 :=
    ((hasDerivAt_robinPrincipalEigenvalue_kappa (κa := fun _ ↦ z₀.2.2.2.1) (κb := id)
      hq₀.1 (hp_c1 _ hq₀.2) (hp_pos _ hq₀.2) (hslice hr_cont hq₀.2 _) (hslice hw_cont hq₀.2 _)
      (fun x _ ↦ hw_pos _ hq₀.2 x) (hasDerivAt_const z₀.2.2.2.2 z₀.2.2.2.1)
      (hasDerivAt_id z₀.2.2.2.2)).congr_deriv (by dsimp only [Φ, z₀]; simp)).hasFDerivAt
  have hd_κaκb := hasFDerivAt_prod_of_partial isOpen_univ
    (f := fun y : ℝ × ℝ ↦ Λ (z₀.1, z₀.2.1, z₀.2.2.1, y.1, y.2))
    (fx := fun y : ℝ × ℝ ↦ Φ (z₀.1, z₀.2.1, z₀.2.2.1, y.1, y.2) z₀.1 ^ 2)
    (x₀ := z₀.2.2.2.1) (y₀ := z₀.2.2.2.2) (Dy := D₁) (mem_univ _)
    (fun y _ ↦ (hasDerivAt_robinPrincipalEigenvalue_kappa (κa := id) (κb := fun _ ↦ y.2)
      hq₀.1 (hp_c1 _ hq₀.2) (hp_pos _ hq₀.2) (hslice hr_cont hq₀.2 _) (hslice hw_cont hq₀.2 _)
      (fun x _ ↦ hw_pos _ hq₀.2 x) (hasDerivAt_id y.1)
      (hasDerivAt_const y.1 y.2)).congr_deriv (by dsimp only [Φ, z₀]; simp))
    ((hpart.2.1.pow 2).comp₂_of_eq continuousAt_const (continuousAt_const.prodMk
      (continuousAt_const.prodMk continuousAt_id)) rfl) hd_κb
  set fθ : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun z ↦ ∫ x in z.1..z.2.1,
    (dr z.2.2.1 x * Φ z x ^ 2 - dp z.2.2.1 x * deriv (Φ z) x ^ 2 -
      Λ z * dw z.2.2.1 x * Φ z x ^ 2)
  have hd_θκ := hasFDerivAt_prod_of_partial (hU.prod isOpen_univ)
    (f := fun y : ℝ × ℝ × ℝ ↦ Λ (z₀.1, z₀.2.1, y.1, y.2.1, y.2.2))
    (fx := fun y : ℝ × ℝ × ℝ ↦ fθ (z₀.1, z₀.2.1, y.1, y.2.1, y.2.2))
    (x₀ := z₀.2.2.1) (y₀ := (z₀.2.2.2.1, z₀.2.2.2.2)) ⟨hq₀.2, trivial⟩
    (fun y hy ↦ (hasDerivAt_robinPrincipalEigenvalue_param hq₀.1 (hp_c1 _ hy.1) (hp_pos _ hy.1)
        (hslice hr_cont hy.1 _) (hslice hw_cont hy.1 _) (fun x _ ↦ hw_pos _ hy.1 x)
        (Filter.Eventually.mono (hU.mem_nhds hy.1) fun t ht ↦ (hp_c1 t ht).contDiffOn)
        (Filter.Eventually.mono (hU.mem_nhds hy.1) fun t ht ↦ hslice hr_cont ht _)
        (Filter.Eventually.mono (hU.mem_nhds hy.1) fun t ht ↦ hslice hw_cont ht _)
        (hslice hdp_cont hy.1 _) (hslice hdr_cont hy.1 _) (hslice hdw_cont hy.1 _)
        (tendstoUniformlyOn_slope_of_hasDerivAt_continuousOn hU hy.1 (fun θ hθ x _ ↦ hdp θ hθ x)
          hdp_cont)
        (tendstoUniformlyOn_slope_of_hasDerivAt_continuousOn hU hy.1 (fun θ hθ x _ ↦ hdr θ hθ x)
          hdr_cont)
        (tendstoUniformlyOn_slope_of_hasDerivAt_continuousOn hU hy.1 (fun θ hθ x _ ↦ hdw θ hθ x)
          hdw_cont)
        (hasDerivAt_const y.1 y.2.1) (hasDerivAt_const y.1 y.2.2)).congr_deriv (by
      dsimp only [fθ, Φ, Λ, z₀]; simp only [zero_mul, add_zero, zero_add]))
    (hpart.2.2.2.comp₂_of_eq continuousAt_const (continuousAt_const.prodMk continuousAt_id) rfl)
    hd_κaκb
  have hpair_cont : ∀ {g : ℝ → ℝ → ℝ} {u : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ},
      ContinuousOn (fun q : ℝ × ℝ ↦ g q.1 q.2) (U ×ˢ univ) →
      ContinuousAt u z₀ → ContinuousAt (fun w ↦ g w.2.2.1 (u w)) z₀ := fun hg hu ↦
    (hg.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨hq₀.2, trivial⟩)).comp_of_eq
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.prodMk hu) rfl
  set fb : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun z ↦ -(Φ z z.2.1 ^ 2) *
    (Λ z * w z.2.2.1 z.2.1 - r z.2.2.1 z.2.1 - z.2.2.2.2 ^ 2 / p z.2.2.1 z.2.1)
  have hb_c : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ × ℝ ↦ z.2.1) z₀ :=
    (continuous_fst.comp continuous_snd).continuousAt
  have hS₄ : IsOpen {y : ℝ × ℝ × ℝ × ℝ | z₀.1 < y.1 ∧ y.2.1 ∈ U} :=
    (isOpen_lt continuous_const continuous_fst).inter
      (hU.preimage (continuous_fst.comp continuous_snd))
  have hd_bθκ := hasFDerivAt_prod_of_partial hS₄
    (f := fun y : ℝ × ℝ × ℝ × ℝ ↦ Λ (z₀.1, y.1, y.2.1, y.2.2.1, y.2.2.2))
    (fx := fun y : ℝ × ℝ × ℝ × ℝ ↦ fb (z₀.1, y.1, y.2.1, y.2.2.1, y.2.2.2))
    (x₀ := z₀.2.1) (y₀ := (z₀.2.2.1, z₀.2.2.2.1, z₀.2.2.2.2))
    (hq₀ : (z₀.2.1, z₀.2.2.1, z₀.2.2.2.1, z₀.2.2.2.2) ∈ _)
    (fun y hy ↦ (hasDerivAt_robinPrincipalEigenvalue_right (κa := y.2.2.1) hy.1 (lt_add_one y.1)
      (hp_c1 _ hy.2) (hp_pos _ hy.2) (hslice hr_cont hy.2 _) (hslice hw_cont hy.2 _)
      (fun x _ ↦ hw_pos _ hy.2 x) (hasDerivAt_const y.1 y.2.2.2)).congr_deriv
      (by dsimp only [fb, Φ, Λ]; ring))
    ((((hpart.2.2.1.pow 2).neg).mul (((hpart.1.mul (hpair_cont hw_cont hb_c)).sub
      (hpair_cont hr_cont hb_c)).sub
      ((((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
        continuous_snd))).continuousAt.pow 2)).div (hpair_cont hp_cont hb_c)
        (hp_pos _ hq₀.2 _).ne'))).comp₂_of_eq continuousAt_const continuousAt_id rfl) hd_θκ
  set fa : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun z ↦ Φ z z.1 ^ 2 *
    (-(z.2.2.2.1 ^ 2 / p z.2.2.1 z.1) - r z.2.2.1 z.1 + Λ z * w z.2.2.1 z.1)
  have hS₅ : IsOpen {z : ℝ × ℝ × ℝ × ℝ × ℝ | z.1 < z.2.1 ∧ z.2.2.1 ∈ U} :=
    (isOpen_lt continuous_fst (continuous_fst.comp continuous_snd)).inter
      (hU.preimage (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  have hd_all := hasFDerivAt_prod_of_partial hS₅ (f := Λ) (fx := fa)
    (x₀ := z₀.1) (y₀ := (z₀.2.1, z₀.2.2.1, z₀.2.2.2.1, z₀.2.2.2.2)) (hq₀ : z₀ ∈ _)
    (fun z hz ↦ (hasDerivAt_robinPrincipalEigenvalue_left (κb := z.2.2.2.2) (sub_one_lt z.1) hz.1
      (hp_c1 _ hz.2) (hp_pos _ hz.2) (hslice hr_cont hz.2 _) (hslice hw_cont hz.2 _)
      (fun x _ ↦ hw_pos _ hz.2 x) (hasDerivAt_const z.1 z.2.2.2.1)).congr_deriv
      (by dsimp only [fa, Φ, Λ]; ring))
    ((hpart.2.1.pow 2).mul (((((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
      continuous_snd))).continuousAt.pow 2).div (hpair_cont hp_cont continuous_fst.continuousAt)
      (hp_pos _ hq₀.2 _).ne').neg.sub (hpair_cont hr_cont continuous_fst.continuousAt)).add
      (hpart.1.mul (hpair_cont hw_cont continuous_fst.continuousAt)))) hd_bθκ
  have hg : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1, q.2.2, κa q, κb q))
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
            (Dκa.prod Dκb)))) q₀ :=
    (hasFDerivAt_fst (p := q₀)).prodMk (((hasFDerivAt_fst (p := (q₀.2.1, q₀.2.2))).comp q₀
      (hasFDerivAt_snd (p := q₀))).prodMk (((hasFDerivAt_snd (p := (q₀.2.1, q₀.2.2))).comp q₀
        (hasFDerivAt_snd (p := q₀))).prodMk (hκa.prodMk hκb)))
  refine (hd_all.comp q₀ hg).congr_fderiv (ContinuousLinearMap.ext fun ⟨ha, hb, hθ⟩ ↦ ?_)
  simp [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, D₁, fa, fb, fθ, lam₀, φ₀, Λ, Φ, z₀]
  ring

/-- **Joint $C^1$ regularity** of
`(a, b, θ) ↦ ODE.robinPrincipalEigenvalue (p θ) (r θ) (w θ) a b (κa q) (κb q)` on the open
set `{q : ℝ × ℝ × ℝ | q.1 < q.2.1 ∧ q.2.2 ∈ U}`. -/
theorem contDiffOn_robinPrincipalEigenvalue_prod {U : Set ℝ} (hU : IsOpen U)
    {p r w dp dr dw : ℝ → ℝ → ℝ} {κa κb : ℝ × ℝ × ℝ → ℝ}
    (hp_cont : ContinuousOn (fun q : ℝ × ℝ ↦ p q.1 q.2) (U ×ˢ univ))
    (hr_cont : ContinuousOn (fun q : ℝ × ℝ ↦ r q.1 q.2) (U ×ˢ univ))
    (hw_cont : ContinuousOn (fun q : ℝ × ℝ ↦ w q.1 q.2) (U ×ˢ univ))
    (hp_c1 : ∀ θ ∈ U, ContDiff ℝ 1 (p θ))
    (hp_pos : ∀ θ ∈ U, ∀ x : ℝ, 0 < p θ x) (hw_pos : ∀ θ ∈ U, ∀ x : ℝ, 0 < w θ x)
    (hdp_cont : ContinuousOn (fun q : ℝ × ℝ ↦ dp q.1 q.2) (U ×ˢ univ))
    (hdr_cont : ContinuousOn (fun q : ℝ × ℝ ↦ dr q.1 q.2) (U ×ˢ univ))
    (hdw_cont : ContinuousOn (fun q : ℝ × ℝ ↦ dw q.1 q.2) (U ×ˢ univ))
    (hdp : ∀ θ ∈ U, ∀ x : ℝ, HasDerivAt (fun t ↦ p t x) (dp θ x) θ)
    (hdr : ∀ θ ∈ U, ∀ x : ℝ, HasDerivAt (fun t ↦ r t x) (dr θ x) θ)
    (hdw : ∀ θ ∈ U, ∀ x : ℝ, HasDerivAt (fun t ↦ w t x) (dw θ x) θ)
    (hκa : ContDiffOn ℝ 1 κa {q : ℝ × ℝ × ℝ | q.1 < q.2.1 ∧ q.2.2 ∈ U})
    (hκb : ContDiffOn ℝ 1 κb {q : ℝ × ℝ × ℝ | q.1 < q.2.1 ∧ q.2.2 ∈ U}) :
    ContDiffOn ℝ 1
      (fun q : ℝ × ℝ × ℝ ↦
        robinPrincipalEigenvalue (p q.2.2) (r q.2.2) (w q.2.2) q.1 q.2.1 (κa q) (κb q))
      {q : ℝ × ℝ × ℝ | q.1 < q.2.1 ∧ q.2.2 ∈ U} := by
  set S : Set (ℝ × ℝ × ℝ) := {q : ℝ × ℝ × ℝ | q.1 < q.2.1 ∧ q.2.2 ∈ U}
  have hS : IsOpen S := (isOpen_lt continuous_fst (continuous_fst.comp continuous_snd)).inter
    (hU.preimage (continuous_snd.comp continuous_snd))
  have hS_uniq : UniqueDiffOn ℝ S := hS.uniqueDiffOn
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hS_uniq]
  refine ⟨by simp, ?_⟩
  set lam : ℝ × ℝ × ℝ → ℝ := fun q ↦
    robinPrincipalEigenvalue (p q.2.2) (r q.2.2) (w q.2.2) q.1 q.2.1 (κa q) (κb q)
  set φ : ℝ × ℝ × ℝ → ℝ → ℝ := fun q ↦
    robinPrincipalEigenfun (p q.2.2) (r q.2.2) (w q.2.2) q.1 q.2.1 (κa q) (κb q)
  set c₁ : ℝ × ℝ × ℝ → ℝ := fun q ↦
    φ q q.1 ^ 2 * (-(κa q ^ 2 / p q.2.2 q.1) - r q.2.2 q.1 + lam q * w q.2.2 q.1)
  set c₂ : ℝ × ℝ × ℝ → ℝ := fun q ↦
    -(φ q q.2.1 ^ 2) * (lam q * w q.2.2 q.2.1 - r q.2.2 q.2.1 - κb q ^ 2 / p q.2.2 q.2.1)
  set c₃ : ℝ × ℝ × ℝ → ℝ := fun q ↦ ∫ x in q.1..q.2.1,
    (dr q.2.2 x * φ q x ^ 2 - dp q.2.2 x * deriv (φ q) x ^ 2 - lam q * dw q.2.2 x * φ q x ^ 2)
  set f' : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) →L[ℝ] ℝ := fun q ↦
    c₁ q • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
      c₂ q • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
      c₃ q • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
      φ q q.1 ^ 2 • fderivWithin ℝ κa S q + φ q q.2.1 ^ 2 • fderivWithin ℝ κb S q
  refine ⟨f', ?_, fun q hq ↦ (hasFDerivAt_robinPrincipalEigenvalue_prod hU hq hp_cont hr_cont
    hw_cont hp_c1 hp_pos hw_pos hdp_cont hdr_cont hdw_cont hdp hdr hdw
    ((hκa.differentiableOn one_ne_zero q hq).hasFDerivWithinAt.hasFDerivAt (hS.mem_nhds hq))
    ((hκb.differentiableOn one_ne_zero q hq).hasFDerivWithinAt.hasFDerivAt
      (hS.mem_nhds hq))).hasFDerivWithinAt⟩
  rw [contDiffOn_zero]
  set g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ × ℝ := fun q ↦ (q.1, q.2.1, q.2.2, κa q, κb q)
  have hg_cont : ContinuousOn g S := continuousOn_fst.prodMk
    ((continuous_fst.comp continuous_snd).continuousOn.prodMk
      ((continuous_snd.comp continuous_snd).continuousOn.prodMk
        (hκa.continuousOn.prodMk hκb.continuousOn)))
  have hp_at : ∀ q ∈ S, _ := fun q hq ↦ continuousAt_robinPrincipal_partials hU hp_cont hr_cont
    hw_cont hp_c1 hp_pos hw_pos hdp_cont hdr_cont hdw_cont (z₀ := g q) hq
  have hcomp : ∀ {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ}, (∀ q ∈ S, ContinuousAt f (g q)) →
      ContinuousOn (fun q ↦ f (g q)) S := fun hf q hq ↦
    (hf q hq).continuousWithinAt.comp (hg_cont q hq) fun _ _ ↦ mem_univ _
  have hlam_c : ContinuousOn lam S := hcomp fun q hq ↦ (hp_at q hq).1
  have hφa_c : ContinuousOn (fun q ↦ φ q q.1) S := hcomp fun q hq ↦ (hp_at q hq).2.1
  have hφb_c : ContinuousOn (fun q ↦ φ q q.2.1) S := hcomp fun q hq ↦ (hp_at q hq).2.2.1
  have hc₃ : ContinuousOn c₃ S := hcomp fun q hq ↦ (hp_at q hq).2.2.2
  have hqpair : ∀ {f : ℝ → ℝ → ℝ} {u : ℝ × ℝ × ℝ → ℝ},
      ContinuousOn (fun q : ℝ × ℝ ↦ f q.1 q.2) (U ×ˢ univ) →
      ContinuousOn u S → ContinuousOn (fun q ↦ f q.2.2 (u q)) S := fun hf hu ↦
    hf.comp ((continuous_snd.comp continuous_snd).continuousOn.prodMk hu)
      fun _ hq ↦ ⟨hq.2, trivial⟩
  have hb_c : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ q.2.1) S :=
    (continuous_fst.comp continuous_snd).continuousOn
  have hc₁ : ContinuousOn c₁ S := (hφa_c.pow 2).mul
    ((((hκa.continuousOn.pow 2).div (hqpair hp_cont continuousOn_fst)
      fun q hq ↦ (hp_pos _ hq.2 _).ne').neg.sub (hqpair hr_cont continuousOn_fst)).add
      (hlam_c.mul (hqpair hw_cont continuousOn_fst)))
  have hc₂ : ContinuousOn c₂ S := (hφb_c.pow 2).neg.mul
    (((hlam_c.mul (hqpair hw_cont hb_c)).sub (hqpair hr_cont hb_c)).sub
      ((hκb.continuousOn.pow 2).div (hqpair hp_cont hb_c) fun q hq ↦ (hp_pos _ hq.2 _).ne'))
  exact ((((hc₁.smul continuousOn_const).add (hc₂.smul continuousOn_const)).add
    (hc₃.smul continuousOn_const)).add
    ((hφa_c.pow 2).smul (hκa.continuousOn_fderivWithin hS_uniq le_rfl))).add
    ((hφb_c.pow 2).smul (hκb.continuousOn_fderivWithin hS_uniq le_rfl))

end JointRegularity

/-! ### 4. Closed-Form Derivative and Degenerate-Boundary Witnesses -/

section Witnesses

/-- Parameter-derivative witness for the constant-potential Neumann problem:
`d/dc (robinPrincipalEigenvalue 1 (fun _ ↦ c) 1 a b 0 0) = 1`. -/
theorem hasDerivAt_robinPrincipalEigenvalue_const_neumann_param {a b c₀ : ℝ} (hab : a < b) :
    HasDerivAt (fun c ↦ robinPrincipalEigenvalue (fun _ ↦ 1) (fun _ ↦ c) (fun _ ↦ 1) a b 0 0)
      1 c₀ :=
  (hasDerivAt_id c₀).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ robinPrincipalEigenvalue_const_neumann hab)

/-- Left-endpoint derivative witness for the constant-potential Neumann problem:
`d/da (robinPrincipalEigenvalue 1 (fun _ ↦ c) 1 a b 0 0) = 0`. -/
theorem hasDerivAt_robinPrincipalEigenvalue_const_neumann_left {a₀ b c : ℝ} (hab : a₀ < b) :
    HasDerivAt (fun a ↦ robinPrincipalEigenvalue (fun _ ↦ 1) (fun _ ↦ c) (fun _ ↦ 1) a b 0 0)
      0 a₀ :=
  (hasDerivAt_const a₀ c).congr_of_eventuallyEq
    ((eventually_lt_nhds hab).mono fun _ h ↦ robinPrincipalEigenvalue_const_neumann h)

/-- Right-endpoint derivative witness for the constant-potential Neumann problem:
`d/db (robinPrincipalEigenvalue 1 (fun _ ↦ c) 1 a b 0 0) = 0`. -/
theorem hasDerivAt_robinPrincipalEigenvalue_const_neumann_right {a b₀ c : ℝ} (hab : a < b₀) :
    HasDerivAt (fun b ↦ robinPrincipalEigenvalue (fun _ ↦ 1) (fun _ ↦ c) (fun _ ↦ 1) a b 0 0)
      0 b₀ :=
  (hasDerivAt_const b₀ c).congr_of_eventuallyEq
    ((eventually_gt_nhds hab).mono fun _ h ↦ robinPrincipalEigenvalue_const_neumann h)

/-- Nontrivial left-endpoint derivative witness on `[-1, 1]` with `p ≡ 1`, `r ≡ 0`, `w ≡ 1`,
and `κa = κb = Real.tanh 1`: the Kong–Zettl derivative equals
`(Real.sinh 1 * Real.cosh 1 + 1)⁻¹`. -/
theorem deriv_robinPrincipalEigenvalue_cosh_robin_left :
    deriv (fun a ↦ robinPrincipalEigenvalue (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1)
      a 1 (Real.tanh 1) (Real.tanh 1)) (-1) = (Real.sinh 1 * Real.cosh 1 + 1)⁻¹ := by
  set N : ℝ := Real.sinh 1 * Real.cosh 1 + 1
  have hsinh_nn : 0 ≤ Real.sinh 1 := Real.sinh_nonneg_iff.2 zero_le_one
  have hcosh_pos : 0 < Real.cosh 1 := Real.cosh_pos 1
  have hN_pos : 0 < N := by dsimp only [N]; positivity
  set u : ℝ → ℝ := fun x ↦ N⁻¹.sqrt * Real.cosh x
  have hdu : ∀ x : ℝ, deriv u x = N⁻¹.sqrt * Real.sinh x := fun x ↦
    ((Real.hasDerivAt_cosh x).const_mul N⁻¹.sqrt).deriv
  have heig : IsRobinSturmLiouvilleEigenpair (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1)
      (-1) 1 (Real.tanh 1) (Real.tanh 1) 1 u := by
    rw [isRobinSturmLiouvilleEigenpair_iff_deriv (by norm_num) contDiff_const
      (contDiff_const.mul Real.contDiff_cosh)]
    refine ⟨fun x _ ↦ ?_, ?_, ?_⟩
    · have hd2 : HasDerivAt (fun y ↦ (1 : ℝ) * deriv u y) (N⁻¹.sqrt * Real.cosh x) x := by
        simpa only [one_mul, hdu] using (Real.hasDerivAt_sinh x).const_mul N⁻¹.sqrt
      rw [hd2.deriv]; ring
    · rw [one_mul, hdu (-1), Real.sinh_neg, Real.cosh_neg, Real.tanh_eq_sinh_div_cosh]
      field_simp [hcosh_pos.ne']; ring
    · rw [one_mul, hdu 1, Real.tanh_eq_sinh_div_cosh]; field_simp [hcosh_pos.ne']; ring
  have hcosh_int : ∫ x in (-1 : ℝ)..1, Real.cosh x ^ 2 = N := by
    have hd : ∀ x ∈ uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t ↦ (Real.sinh t * Real.cosh t + t) / 2) (Real.cosh x ^ 2) x :=
      fun x _ ↦ (((Real.hasDerivAt_sinh x).mul (Real.hasDerivAt_cosh x)).add
        (hasDerivAt_id x)).div_const 2 |>.congr_deriv
        (by linarith only [Real.cosh_sq_sub_sinh_sq x])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cosh.pow 2).continuousOn.intervalIntegrable),
      Real.sinh_neg, Real.cosh_neg]; dsimp only [N]; ring
  have hnorm_eq : (∫ x in (-1 : ℝ)..1, (1 : ℝ) * u x ^ 2) =
      N⁻¹ * ∫ x in (-1 : ℝ)..1, Real.cosh x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      dsimp only [u]; rw [one_mul, mul_pow, Real.sq_sqrt (inv_nonneg.2 hN_pos.le)]
  have hnorm : ∫ x in (-1 : ℝ)..1, (1 : ℝ) * u x ^ 2 = 1 := by
    rw [hnorm_eq, hcosh_int, inv_mul_cancel₀ hN_pos.ne']
  have heq_on := eqOn_robinPrincipalEigenfun_of_pos_on_Ioo (κa := Real.tanh 1) (κb := Real.tanh 1)
    contDiffOn_const continuousOn_const continuousOn_const (fun _ _ ↦ zero_lt_one)
    (fun _ _ ↦ zero_lt_one) heig
    (fun x _ ↦ mul_pos (Real.sqrt_pos.2 (inv_pos.2 hN_pos)) (Real.cosh_pos x)) hnorm
  have hφ_neg1 : robinPrincipalEigenfun (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1)
      (-1) 1 (Real.tanh 1) (Real.tanh 1) (-1) = N⁻¹.sqrt * Real.cosh 1 := by
    simpa only [u, Real.cosh_neg] using (heq_on (by norm_num : (-1 : ℝ) ∈ Icc (-1) 1)).symm
  have hderiv := hasDerivAt_robinPrincipalEigenvalue_left (p := fun _ ↦ 1) (r := fun _ ↦ 0)
    (w := fun _ ↦ 1) (κa := fun _ ↦ Real.tanh 1) (A := -2) (a₀ := -1) (b := 1) (κa' := 0)
    (κb := Real.tanh 1) (by norm_num) (by norm_num) contDiff_const (fun _ ↦ zero_lt_one)
    continuousOn_const continuousOn_const (fun _ _ ↦ zero_lt_one) (hasDerivAt_const (-1) _)
  rw [hderiv.deriv, robinPrincipalEigenvalue_cosh_robin, hφ_neg1, mul_pow,
    Real.sq_sqrt (inv_nonneg.2 hN_pos.le), Real.tanh_eq_sinh_div_cosh]
  field_simp [hN_pos.ne', hcosh_pos.ne']; linarith only [Real.cosh_sq_sub_sinh_sq 1]

/-- Positivity witness: the left-endpoint derivative of the symmetric `cosh` Robin eigenvalue at
`a = -1` is strictly positive. -/
theorem robinPrincipalEigenvalue_cosh_robin_left_pos :
    0 < deriv (fun a ↦ robinPrincipalEigenvalue (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1)
      a 1 (Real.tanh 1) (Real.tanh 1)) (-1) := by
  rw [deriv_robinPrincipalEigenvalue_cosh_robin_left]
  have hsinh_nn : 0 ≤ Real.sinh 1 := Real.sinh_nonneg_iff.2 zero_le_one
  have hcosh_pos : 0 < Real.cosh 1 := Real.cosh_pos 1; positivity

/-- Degenerate-boundary non-continuity witness at `a = b = 1`: with `κa = κb = 1` (`κa + κb > 0`),
`robinPrincipalEigenvalue` diverges at least like `2 / (1 - a)` as `a → 1⁻`, so it is not
continuous at `a = 1`. -/
theorem not_continuousAt_robinPrincipalEigenvalue_left_endpoint :
    ¬ ContinuousAt (fun a ↦ robinPrincipalEigenvalue (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) a 1 1 1)
      1 := by
  intro hc
  set f : ℝ → ℝ := fun a ↦ robinPrincipalEigenvalue (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) a 1 1 1
  have hsub : Tendsto (fun a : ℝ ↦ 1 - a) (𝓝[<] 1) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨by
    simpa only [id_eq, sub_self] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (continuousWithinAt_id : ContinuousWithinAt id (Iio (1 : ℝ)) 1).tendsto),
    eventually_nhdsWithin_of_forall fun _ (h : _ < 1) ↦ sub_pos.2 h⟩
  have hlt : ∀ᶠ a in 𝓝[<] (1 : ℝ), f a < f 1 + 1 :=
    (hc.continuousWithinAt.tendsto).eventually (gt_mem_nhds (lt_add_one (f 1)))
  have hbig : ∀ᶠ a in 𝓝[<] (1 : ℝ), f 1 + 1 < 2 / (1 - a) := by
    simpa only [div_eq_mul_inv, Function.comp_apply] using
      (tendsto_const_nhds.pos_mul_atTop two_pos
        (tendsto_inv_nhdsGT_zero.comp hsub)).eventually (eventually_gt_atTop (f 1 + 1))
  obtain ⟨a, ha_f, ha_big, ha_lt⟩ :=
    (hlt.and (hbig.and (self_mem_nhdsWithin : ∀ᶠ a : ℝ in 𝓝[<] 1, a < 1))).exists
  have hbd := short_interval_le_robinPrincipalEigenvalue (p := fun _ ↦ 1) (r := fun _ ↦ 0)
    (w := fun _ ↦ 1) (κa := 1) (κb := 1) (wmax := 1) ha_lt contDiffOn_const continuousOn_const
    continuousOn_const (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one) (by norm_num)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
  simp only [mul_one] at hbd; linarith only [ha_f, ha_big, hbd]

/-- Degenerate-boundary non-differentiability witness at `a = b = 1`. -/
theorem not_differentiableAt_robinPrincipalEigenvalue_left_endpoint :
    ¬ DifferentiableAt ℝ
      (fun a ↦ robinPrincipalEigenvalue (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) a 1 1 1) 1 :=
  fun hd ↦ not_continuousAt_robinPrincipalEigenvalue_left_endpoint hd.continuousAt

end Witnesses

end ODE
