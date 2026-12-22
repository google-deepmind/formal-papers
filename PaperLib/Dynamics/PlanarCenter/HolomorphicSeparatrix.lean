module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Analytic.Complexification.Basic
import TauCeti.Analysis.Analytic.IntervalIntegral
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Holomorphic Briot–Bouquet Theorem and Saddle Separatrix Straightening

Near a nondegenerate linear-center equilibrium $(0, 0) \in \mathbb{R}^2$ of a planar real-analytic
vector field $X$ with $DX(0, 0)(q_1, q_2) = (\omega q_2, -\omega q_1)$ ($\omega > 0$),
complexification into conjugate coordinates $(\zeta, \xi) = (x + i y, x - i y)$ transforms $X$ into
a $1 : -1$ resonant holomorphic saddle $(\dot{\zeta}, \dot{\xi}) = (-i\omega \zeta + \cdots,
i\omega \xi + \cdots)$. Blowing up $\zeta = \xi \chi(\xi)$ reduces the holomorphic invariant
separatrix tangent to $\{\zeta = 0\}$ to the non-resonant Briot–Bouquet singular differential
equation $z \chi'(z) + 2 \chi(z) = z H(z, \chi(z))$ at $\lambda = -2$.

Solving this singular equation via contraction on bounded holomorphic functions straightens the
complex separatrix while preserving the real slice $\xi = \bar{\zeta}$, factoring the complex
velocity as $\dot{z} = -i\omega z(1 + G(z, \bar{z}))$.

## Main declarations

- **Parametric Hadamard division and swapped-conjugation analyticity**:
  `Dynamics.exists_analyticAt_factor_fst`,
  `Dynamics.analyticOnNhd_conj_swap`,
  `Dynamics.analyticAt_conj_swap_of_analyticAt`.
- **Holomorphic Briot–Bouquet theorem at $\lambda = -2$**:
  `Dynamics.exists_analyticAt_briotBouquet_neg_two`,
  `Dynamics.deriv_zero_of_briotBouquet_neg_two`.
- **Real-slice-preserving saddle separatrix straightening**:
  `Dynamics.exists_realAnalytic_separatrix_straightening`.
- **Concrete positive and resonant-sharpness witnesses**:
  `Dynamics.exists_analyticAt_briotBouquet_neg_two_const_one`,
  `Dynamics.not_exists_analyticAt_briotBouquet_pos_one`.

## References

* F. J. S. Nascimento, *Analytic conjugation between planar differential systems and potential
  systems*, arXiv:2404.02036 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped NNReal Topology

namespace Dynamics

/-! ### Parametric Hadamard factorization and swapped-conjugation analyticity -/

section HadamardAndConjugation

/-- **Parametric holomorphic Hadamard factorization**: if $f \colon \mathbb{C} \times E \to
\mathbb{C}$ is complex-analytic at $(0, p_0)$ and $f(0, p) = 0$ for $p$ near $p_0$, then there
exists a complex-analytic germ $q$ at $(0, p_0)$ with $q(0, p) = Df(0, p)(1, 0)$ near $p_0$ and
$f(z, p) = z \, q(z, p)$ near $(0, p_0)$. -/
theorem exists_analyticAt_factor_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ × E → ℂ} {p₀ : E} (hf : AnalyticAt ℂ f (0, p₀))
    (h0 : ∀ᶠ p in 𝓝 p₀, f (0, p) = 0) :
    ∃ q : ℂ × E → ℂ, AnalyticAt ℂ q (0, p₀) ∧
      (∀ᶠ p in 𝓝 p₀, q (0, p) = fderiv ℂ f (0, p) (1, 0)) ∧
      ∀ᶠ x in 𝓝 ((0 : ℂ), p₀), f x = x.1 * q x := by
  let c : ℂ × E := (0, p₀)
  let L : ℝ → (ℂ × E) →L[ℂ] (ℂ × E) := fun t ↦
    ((t : ℂ) • ContinuousLinearMap.fst ℂ ℂ E).prod (ContinuousLinearMap.snd ℂ ℂ E)
  have hLapply (t : ℝ) (x : ℂ × E) : c + L t (x - c) = ((t : ℂ) * x.1, x.2) := by
    ext <;> simp [c, L]
  have hLc : Continuous L := by
    have heq : L = fun t : ℝ ↦
        (t : ℂ) • ((ContinuousLinearMap.inl ℂ ℂ E).comp (ContinuousLinearMap.fst ℂ ℂ E)) +
        (ContinuousLinearMap.inr ℂ ℂ E).comp (ContinuousLinearMap.snd ℂ ℂ E) := by
      funext t; refine ContinuousLinearMap.ext fun v ↦ Prod.ext ?_ ?_ <;> simp [L]
    rw [heq]; exact (Complex.continuous_ofReal.smul continuous_const).add continuous_const
  have hL1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖L t‖ ≤ 1 := by
    intro t ht
    refine (L t).opNorm_le_bound zero_le_one fun v ↦ ?_
    rw [one_mul, Prod.norm_def]
    refine max_le ?_ (norm_snd_le v)
    simp only [L, ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.coe_fst',
      smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    calc t * ‖v.1‖ ≤ 1 * ‖v‖ := mul_le_mul ht.2 (norm_fst_le v) (norm_nonneg _) zero_le_one
      _ = ‖v‖ := one_mul _
  let g : ℂ × E → ℂ := fun y ↦ fderiv ℂ f y (1, 0)
  let q : ℂ × E → ℂ := fun x ↦ ∫ t in (0 : ℝ)..1, g (c + L t (x - c))
  have hg : AnalyticAt ℂ g c :=
    ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : E))).analyticAt _).comp hf.fderiv
  have hq_an : AnalyticAt ℂ q c :=
    hg.intervalIntegral_comp hLc.aestronglyMeasurable
      (.of_forall fun t ht ↦ hL1 t <| Ioc_subset_Icc_self <| by rwa [uIoc_of_le zero_le_one] at ht)
  refine ⟨q, hq_an, Eventually.of_forall fun p ↦ ?_, ?_⟩
  · have hcp : ∀ t : ℝ, c + L t ((0, p) - c) = (0, p) := fun t ↦ by simpa using hLapply t (0, p)
    change (∫ t in (0 : ℝ)..1, g (c + L t ((0, p) - c))) = g (0, p)
    simp_rw [hcp]; simp
  · obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hf.eventually_analyticAt
    obtain ⟨ρ₀, hρ₀, h0_ball⟩ := Metric.eventually_nhds_iff_ball.mp h0
    filter_upwards [ball_mem_nhds c (lt_min hρ hρ₀)] with x hx
    have hx_ρ : x ∈ ball c ρ := ball_subset_ball (min_le_left _ _) hx
    have hx2_ρ₀ : x.2 ∈ ball p₀ ρ₀ := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff] at hx
      exact mem_ball.mpr (hx.2.trans_le (min_le_right _ _))
    have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ((t : ℂ) * x.1, x.2) ∈ ball c ρ := by
      rw [← hLapply t x, mem_ball, dist_eq_norm, add_sub_cancel_left]
      calc ‖L t (x - c)‖ ≤ ‖L t‖ * ‖x - c‖ := (L t).le_opNorm _
        _ ≤ 1 * ‖x - c‖ := mul_le_mul_of_nonneg_right (hL1 t ht) (norm_nonneg _)
        _ = dist x c := by rw [one_mul, dist_eq_norm]
        _ < ρ := mem_ball.mp hx_ρ
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ f ((t : ℂ) * x.1, x.2)) (x.1 * g ((t : ℂ) * x.1, x.2)) t := by
      intro t ht; rw [uIcc_of_le zero_le_one] at ht
      have h1 : HasFDerivAt (fun u : ℂ ↦ (u * x.1, x.2))
          ((x.1 • ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] E)) (t : ℂ) :=
        ((hasFDerivAt_id (t : ℂ)).mul_const x.1).prodMk (hasFDerivAt_const x.2 (t : ℂ))
      have h2 := (hball _ (hmem t ht)).differentiableAt.hasFDerivAt
      have h3 : HasDerivAt (fun u : ℂ ↦ f (u * x.1, x.2))
          (x.1 * g ((t : ℂ) * x.1, x.2)) (t : ℂ) := by
        refine (h2.comp (t : ℂ) h1).hasDerivAt.congr_deriv ?_
        have harg : ((x.1 • ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] E)) 1 =
            x.1 • ((1 : ℂ), (0 : E)) := by ext <;> simp
        simp only [ContinuousLinearMap.comp_apply, harg, map_smul, smul_eq_mul, g]
      simpa [Function.comp_def] using h3.comp_ofReal
    have hcont : ContinuousOn (fun t : ℝ ↦ x.1 * g ((t : ℂ) * x.1, x.2)) (Icc 0 1) := by
      refine continuousOn_const.mul fun t ht ↦ ?_
      have hca : ContinuousAt g ((t : ℂ) * x.1, x.2) :=
        (((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : E))).analyticAt _).comp
          (hball _ (hmem t ht)).fderiv).continuousAt
      have harg_c : ContinuousAt (fun u : ℝ ↦ ((u : ℂ) * x.1, x.2)) t :=
        ((Complex.continuous_ofReal.mul continuous_const).prodMk continuous_const).continuousAt
      exact (ContinuousAt.comp (f := fun u : ℝ ↦ ((u : ℂ) * x.1, x.2)) (g := g) hca harg_c
        ).continuousWithinAt
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable_of_Icc zero_le_one)
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
      h0_ball x.2 hx2_ρ₀, sub_zero] at hFTC
    rw [← hFTC, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      change x.1 * g ((t : ℂ) * x.1, x.2) = x.1 * g (c + L t (x - c)); rw [hLapply]

private lemma exists_analyticAt_factor_fst_sq {A : ℂ × ℂ → ℂ}
    (hA : AnalyticAt ℂ A (0, 0)) (hA0 : A (0, 0) = 0) (hDA : fderiv ℂ A (0, 0) = 0) :
    ∃ B : ℂ × ℂ → ℂ, AnalyticAt ℂ B (0, 0) ∧
      ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), A (p.1 * p.2, p.1) = p.1 ^ 2 * B p := by
  let μ : ℂ × ℂ → ℂ × ℂ := fun p ↦ (p.1 * p.2, p.1)
  have hμ : ∀ p, AnalyticAt ℂ μ p := fun p ↦ (analyticAt_fst.mul analyticAt_snd).prod analyticAt_fst
  obtain ⟨q₁, hq₁_an, hq₁_0, hq₁_eq⟩ := exists_analyticAt_factor_fst
    (hA.comp_of_eq (hμ (0, 0)) (by simp [μ])) (Eventually.of_forall fun w ↦ by simp [μ, hA0])
  have hq₁_zero : ∀ᶠ w in 𝓝 (0 : ℂ), q₁ (0, w) = 0 := by
    filter_upwards [hq₁_0] with w hw
    rw [hw]
    have h2 : HasFDerivAt A (0 : ℂ × ℂ →L[ℂ] ℂ) (μ (0, w)) := by
      rw [show μ (0, w) = (0, 0) by simp [μ]]; exact hDA ▸ hA.differentiableAt.hasFDerivAt
    have hcomp := (h2.comp (0, w) (hμ (0, w)).differentiableAt.hasFDerivAt).fderiv
    change fderiv ℂ (A ∘ μ) (0, w) (1, 0) = 0; rw [hcomp]; simp
  obtain ⟨B, hB_an, _, hB_eq⟩ := exists_analyticAt_factor_fst hq₁_an hq₁_zero
  refine ⟨B, hB_an, ?_⟩
  filter_upwards [hq₁_eq, hB_eq] with p hp₁ hp₂
  calc A (p.1 * p.2, p.1) = p.1 * q₁ p := hp₁
    _ = p.1 * (p.1 * B p) := by rw [hp₂]
    _ = p.1 ^ 2 * B p := by ring

/-- Swapped-conjugation reflection $(z, w) \mapsto \overline{G(\bar{w}, \bar{z})}$ preserves
complex analyticity on any open ball around $(0, 0) \in \mathbb{C} \times \mathbb{C}$. -/
theorem analyticOnNhd_conj_swap {G : ℂ × ℂ → ℂ} {R : ℝ}
    (hG : AnalyticOnNhd ℂ G (ball 0 R)) :
    AnalyticOnNhd ℂ (fun q : ℂ × ℂ ↦ star (G (star q.2, star q.1))) (ball 0 R) := by
  let swapC : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) := ContinuousLinearEquiv.prodComm ℂ ℂ ℂ
  have h_swap : AnalyticOnNhd ℂ (G ∘ swapC) (ball 0 R) := fun q hq ↦ by
    have hmem : swapC q ∈ ball (0 : ℂ × ℂ) R := by
      simpa [swapC, mem_ball_zero_iff, Prod.norm_def, max_comm] using hq
    exact (hG _ hmem).comp (swapC.analyticAt q)
  intro q hq
  have hsq : star q ∈ ball (0 : ℂ × ℂ) R := by
    simpa [mem_ball_zero_iff, Prod.norm_def] using hq
  have h_ss : AnalyticAt ℂ (star ∘ (G ∘ swapC) ∘ star) (star (star q)) :=
    (h_swap _ hsq).star_star
  simpa only [star_star] using
    (h_ss.congr (Eventually.of_forall fun p ↦ by rfl))

/-- Swapped-conjugation reflection $(z, w) \mapsto \overline{G(\bar{w}, \bar{z})}$ preserves
complex analyticity at $(0, 0) \in \mathbb{C} \times \mathbb{C}$. -/
theorem analyticAt_conj_swap_of_analyticAt {G : ℂ × ℂ → ℂ} (hG : AnalyticAt ℂ G (0, 0)) :
    AnalyticAt ℂ (fun q : ℂ × ℂ ↦ star (G (star q.2, star q.1))) (0, 0) := by
  obtain ⟨r, hr, hG_ball⟩ := hG.exists_ball_analyticOnNhd
  exact (analyticOnNhd_conj_swap hG_ball) (0, 0) (mem_ball_self hr)

end HadamardAndConjugation

/-! ### Holomorphic Briot–Bouquet theorem at $\lambda = -2$ -/

section BriotBouquet

private lemma hasDerivAt_integral_tsq_mul {δ : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 δ)) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) δ) :
    HasDerivAt (fun z : ℂ ↦ ∫ t in (0 : ℝ)..1, (t : ℂ) ^ 2 * g ((t : ℂ) * z))
      (∫ t in (0 : ℝ)..1, (t : ℂ) ^ 3 * deriv g ((t : ℂ) * z₀)) z₀ ∧
    z₀ * (∫ t in (0 : ℝ)..1, (t : ℂ) ^ 3 * deriv g ((t : ℂ) * z₀)) +
      3 * (∫ t in (0 : ℝ)..1, (t : ℂ) ^ 2 * g ((t : ℂ) * z₀)) = g z₀ := by
  have hz₀_lt : ‖z₀‖ < δ := mem_ball_zero_iff.mp hz₀
  have hδ : 0 < δ := (norm_nonneg z₀).trans_lt hz₀_lt
  let ρ : ℝ := (δ - ‖z₀‖) / 2
  have hρ : 0 < ρ := by dsimp only [ρ]; linarith
  let r₁ : ℝ := ‖z₀‖ + ρ
  have hr₁_lt : r₁ < δ := by dsimp only [r₁, ρ]; linarith
  have hr₁_pos : 0 < r₁ := by dsimp only [r₁]; linarith [norm_nonneg z₀]
  have hg_an : AnalyticOnNhd ℂ g (ball 0 δ) := hg.analyticOnNhd isOpen_ball
  have hdg_cont : ContinuousOn (deriv g) (closedBall 0 r₁) :=
    (hg_an.deriv.continuousOn).mono (closedBall_subset_ball hr₁_lt)
  obtain ⟨wM, _, hwM⟩ := (isCompact_closedBall (0 : ℂ) r₁).exists_isMaxOn
    (nonempty_closedBall.mpr hr₁_pos.le) (continuous_norm.comp_continuousOn hdg_cont)
  let K : ℝ := ‖deriv g wM‖
  have hmem : ∀ z ∈ ball z₀ ρ, ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * z ∈ closedBall (0 : ℂ) r₁ := by
    intro z hz t ht
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    have hz_lt : ‖z - z₀‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hz
    have htr : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by simpa [sub_add_cancel] using norm_add_le (z - z₀) z₀
    have hz_norm : ‖z‖ < r₁ := by dsimp only [r₁]; linarith
    calc t * ‖z‖ ≤ 1 * r₁ := mul_le_mul ht.2 hz_norm.le (norm_nonneg _) zero_le_one
      _ = r₁ := one_mul r₁
  let F : ℂ → ℝ → ℂ := fun z t ↦ (t : ℂ) ^ 2 * g ((t : ℂ) * z)
  let F' : ℂ → ℝ → ℂ := fun z t ↦ (t : ℂ) ^ 3 * deriv g ((t : ℂ) * z)
  have hF_cont : ∀ z ∈ ball z₀ ρ, ContinuousOn (F z) (Icc 0 1) := fun z hz ↦
    (Complex.continuous_ofReal.pow 2).continuousOn.mul
      ((hg_an.continuousOn).comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
        fun t ht ↦ closedBall_subset_ball hr₁_lt (hmem z hz t ht))
  have hF'_cont : ContinuousOn (F' z₀) (Icc 0 1) :=
    (Complex.continuous_ofReal.pow 3).continuousOn.mul
      (hdg_cont.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
        fun t ht ↦ hmem z₀ (mem_ball_self hρ) t ht)
  have hparam := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := F') (x₀ := z₀) (s := ball z₀ ρ) (bound := fun _ ↦ K)
    (ball_mem_nhds z₀ hρ)
    (by
      filter_upwards [ball_mem_nhds z₀ hρ] with z hz
      exact ((hF_cont z hz).mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)
        ).aestronglyMeasurable measurableSet_uIoc)
    ((hF_cont z₀ (mem_ball_self hρ)).intervalIntegrable_of_Icc zero_le_one)
    ((hF'_cont.mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)
      ).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun t ht z hz ↦ by
      rw [uIoc_of_le zero_le_one] at ht; have ht' := Ioc_subset_Icc_self ht
      dsimp only [F']
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht'.1]
      exact (mul_le_mul (pow_le_one₀ ht'.1 ht'.2) (hwM (hmem z hz t ht')) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul K))
    intervalIntegrable_const
    (Eventually.of_forall fun t ht z hz ↦ by
      rw [uIoc_of_le zero_le_one] at ht; have ht' := Ioc_subset_Icc_self ht
      have htz : (t : ℂ) * z ∈ ball (0 : ℂ) δ := closedBall_subset_ball hr₁_lt (hmem z hz t ht')
      have hd1 : HasDerivAt (fun u : ℂ ↦ (t : ℂ) * u) (t : ℂ) z := by
        simpa using (hasDerivAt_id z).const_mul (t : ℂ)
      have hd2 := (hg_an _ htz).differentiableAt.hasDerivAt
      exact ((hd2.comp z hd1).const_mul ((t : ℂ) ^ 2)).congr_deriv (by dsimp only [F']; ring))
  refine ⟨hparam.2, ?_⟩
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ z₀ * F' z₀ t) volume 0 1 := hparam.1.const_mul z₀
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ 3 * F z₀ t) volume 0 1 :=
    ((hF_cont z₀ (mem_ball_self hρ)).intervalIntegrable_of_Icc zero_le_one).const_mul 3
  rw [← intervalIntegral.integral_const_mul z₀, ← intervalIntegral.integral_const_mul 3,
    ← intervalIntegral.integral_add hint1 hint2]
  have hFTC : ∫ t in (0 : ℝ)..1, (z₀ * F' z₀ t + 3 * F z₀ t) =
      ((1 : ℝ) : ℂ) ^ 3 * g (((1 : ℝ) : ℂ) * z₀) -
        ((0 : ℝ) : ℂ) ^ 3 * g (((0 : ℝ) : ℂ) * z₀) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ ↦ (u : ℂ) ^ 3 * g ((u : ℂ) * z₀)) (fun t ht ↦ ?_) (hint1.add hint2)
    rw [uIcc_of_le zero_le_one] at ht
    have htz : (t : ℂ) * z₀ ∈ ball (0 : ℂ) δ :=
      closedBall_subset_ball hr₁_lt (hmem z₀ (mem_ball_self hρ) t ht)
    have h_pow : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ 3) (3 * (t : ℂ) ^ 2) t := by
      simpa [Function.comp_def] using (by simpa using hasDerivAt_pow 3 (t : ℂ) :
        HasDerivAt (fun w : ℂ ↦ w ^ 3) (3 * (t : ℂ) ^ 2) (t : ℂ)).comp_ofReal
    have h_g : HasDerivAt (fun u : ℝ ↦ g ((u : ℂ) * z₀)) (deriv g ((t : ℂ) * z₀) * z₀) t := by
      have hm : HasDerivAt (fun w : ℂ ↦ w * z₀) z₀ (t : ℂ) := by
        simpa using (hasDerivAt_id (t : ℂ)).mul_const z₀
      simpa [Function.comp_def] using
        ((hg_an _ htz).differentiableAt.hasDerivAt.comp (t : ℂ) hm).comp_ofReal
    refine (h_pow.mul h_g).congr_deriv ?_; dsimp only [F, F']; ring
  rw [hFTC]; simp

/-- **Holomorphic Briot–Bouquet theorem at $\lambda = -2$**: for every holomorphic germ
$H \colon \mathbb{C} \times \mathbb{C} \to \mathbb{C}$ analytic at $(0, 0)$, there exists a
holomorphic germ $\chi \colon \mathbb{C} \to \mathbb{C}$ analytic at $0$ with $\chi(0) = 0$ solving
$z \chi'(z) + 2 \chi(z) = z H(z, \chi(z))$ on a neighborhood of $0 \in \mathbb{C}$. -/
theorem exists_analyticAt_briotBouquet_neg_two {H : ℂ × ℂ → ℂ} (hH : AnalyticAt ℂ H (0, 0)) :
    ∃ χ : ℂ → ℂ, AnalyticAt ℂ χ 0 ∧ χ 0 = 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), z * deriv χ z + 2 * χ z = z * H (z, χ z) := by
  classical
  obtain ⟨R₁, hR₁, hH_ball⟩ := Metric.isOpen_iff.mp (isOpen_analyticAt ℂ H) 0 hH
  let R₀ : ℝ := R₁ / 2
  have hR₀ : 0 < R₀ := half_pos hR₁
  have hH_an : AnalyticOnNhd ℂ H (ball 0 R₁) := fun p hp ↦ hH_ball hp
  have hsub : closedBall (0 : ℂ × ℂ) R₀ ⊆ ball 0 R₁ :=
    closedBall_subset_ball (by dsimp only [R₀]; linarith)
  have hK₀ : IsCompact (closedBall (0 : ℂ × ℂ) R₀) := isCompact_closedBall _ _
  have hne₀ : (closedBall (0 : ℂ × ℂ) R₀).Nonempty := nonempty_closedBall.mpr hR₀.le
  obtain ⟨pM, _, hpM⟩ := hK₀.exists_isMaxOn hne₀
    (continuous_norm.comp_continuousOn (hH_an.continuousOn.mono hsub))
  obtain ⟨pL, _, hpL⟩ := hK₀.exists_isMaxOn hne₀
    (continuous_norm.comp_continuousOn (hH_an.fderiv.continuousOn.mono hsub))
  let M : ℝ := ‖H pM‖
  let L : ℝ := ‖fderiv ℂ H pL‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  have hL_nn : 0 ≤ L := norm_nonneg _
  have hH_lip : LipschitzOnWith L.toNNReal H (closedBall 0 R₀) := by
    refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℂ)
      (fun p hp ↦ (hH_an p (hsub hp)).differentiableAt) (fun p hp ↦ ?_) (convex_closedBall 0 R₀)
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hL_nn]; exact hpL hp
  let δ : ℝ := min (R₀ / 2) (min (R₀ / (M + 1)) (1 / (2 * (L + 1))))
  have hδ : 0 < δ := lt_min (half_pos hR₀) (lt_min (div_pos hR₀ (by positivity)) (by positivity))
  have hδ_le : δ ≤ R₀ := (min_le_left _ _).trans (by linarith)
  have hδM : δ * M ≤ R₀ := by
    calc δ * M ≤ (R₀ / (M + 1)) * M :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hM_nn
      _ ≤ (R₀ / (M + 1)) * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = R₀ := div_mul_cancel₀ R₀ (by linarith)
  have hδL : δ * L ≤ 1 / 2 := by
    calc δ * L ≤ (1 / (2 * (L + 1))) * L :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hL_nn
      _ ≤ (1 / (2 * (L + 1))) * (L + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / 2 := by field_simp
  let K : Set ℂ := closedBall (0 : ℂ) δ
  let U : Set ℂ := ball (0 : ℂ) δ
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 δ)
  have hUK : U ⊆ K := ball_subset_closedBall
  let extFun : C(K, ℂ) → (ℂ → ℂ) := fun χ z ↦ if hz : z ∈ K then χ ⟨z, hz⟩ else 0
  let S : Set C(K, ℂ) := {χ | (∀ z : K, ‖χ z‖ ≤ R₀) ∧ DifferentiableOn ℂ (extFun χ) U}
  have hS_closed : IsClosed S := by
    rw [← isSeqClosed_iff_isClosed]; intro u χ hu hlim
    refine ⟨fun z ↦ le_of_tendsto (((ContinuousMap.tendsto_iff_tendstoUniformly.mp hlim).tendsto_at
      z).norm) (Eventually.of_forall fun n ↦ (hu n).1 z), ?_⟩
    refine TendstoUniformlyOn.differentiableOn (l := (atTop : Filter ℕ))
      (F := fun n ↦ extFun (u n)) ?_ (Eventually.of_forall fun n ↦ (hu n).2) isOpen_ball
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim ε hε
    rw [Filter.eventually_atTop]
    refine ⟨N₀, fun n hn z hz ↦ ?_⟩
    have hzK : z ∈ K := hUK hz
    simp only [extFun, hzK, ↓reduceDIte]
    rw [dist_comm]
    exact (ContinuousMap.dist_apply_le_dist (f := u n) (g := χ) ⟨z, hzK⟩).trans_lt (hN₀ n hn)
  have : CompleteSpace ↥S := hS_closed.completeSpace_coe
  have hS_ne : Nonempty ↥S := ⟨⟨0, fun _ ↦ by simp [hR₀.le], fun z₀ hz₀ ↦
    ((differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq (by
      filter_upwards [isOpen_ball.mem_nhds hz₀] with z hz
      have hzK : z ∈ K := hUK hz; simp [extFun, hzK])).differentiableWithinAt⟩⟩
  have hscaleK : ∀ (z : K) (t : ℝ), (((max 0 (min 1 t) : ℝ) : ℂ) * z.val) ∈ K := fun z t ↦ by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
    calc max 0 (min 1 t) * ‖z.val‖ ≤ 1 * δ :=
          mul_le_mul (max_le zero_le_one (min_le_left _ _))
            (mem_closedBall_zero_iff.mp z.property) (norm_nonneg _) zero_le_one
      _ = δ := one_mul δ
  have hpair_mem : ∀ (χ : C(K, ℂ)), χ ∈ S → ∀ (z : K) (t : ℝ),
      ((((max 0 (min 1 t) : ℝ) : ℂ) * z.val),
        χ ⟨((max 0 (min 1 t) : ℝ) : ℂ) * z.val, hscaleK z t⟩) ∈ closedBall (0 : ℂ × ℂ) R₀ :=
    fun χ hχ z t ↦ by
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      exact max_le ((mem_closedBall_zero_iff.mp (hscaleK z t)).trans hδ_le) (hχ.1 _)
  let briotRaw (χ : C(K, ℂ)) (z : K) : ℂ := z.val * ∫ t in (0 : ℝ)..1,
    (t : ℂ) ^ 2 * H (((max 0 (min 1 t) : ℝ) : ℂ) * z.val,
      χ ⟨((max 0 (min 1 t) : ℝ) : ℂ) * z.val, hscaleK z t⟩)
  have hbriot_cont : ∀ χ ∈ S, Continuous (briotRaw χ) := fun χ hχ ↦ by
    refine continuous_subtypeVal.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1)
    have hclamp : Continuous (fun q : K × ℝ ↦ ((max 0 (min 1 q.2) : ℝ) : ℂ) * q.1.val) :=
      (Complex.continuous_ofReal.comp
        (continuous_const.max (continuous_const.min continuous_snd))).mul
        (continuous_subtypeVal.comp continuous_fst)
    exact ((Complex.continuous_ofReal.comp continuous_snd).pow 2).mul
      ((hH_an.continuousOn.mono hsub).comp_continuous
        (hclamp.prodMk (χ.continuous.comp (hclamp.subtype_mk _)))
        fun q ↦ hpair_mem χ hχ q.1 q.2)
  have hbriot_mem : ∀ (χ : C(K, ℂ)) (hχ : χ ∈ S),
      (⟨briotRaw χ, hbriot_cont χ hχ⟩ : C(K, ℂ)) ∈ S := by
    intro χ hχ; refine ⟨fun z ↦ ?_, fun z₀ hz₀ ↦ ?_⟩
    · dsimp only [ContinuousMap.coe_mk, briotRaw]; rw [norm_mul]
      have hbd : ∀ t ∈ uIoc (0 : ℝ) 1, ‖(t : ℂ) ^ 2 * H _‖ ≤ M := fun t ht ↦ by
        rw [uIoc_of_le zero_le_one] at ht; have ht' := Ioc_subset_Icc_self ht
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht'.1]
        exact (mul_le_mul (pow_le_one₀ ht'.1 ht'.2) (hpM (hpair_mem χ hχ z t)) (norm_nonneg _)
          zero_le_one).trans_eq (one_mul M)
      calc ‖z.val‖ * ‖∫ t in (0 : ℝ)..1, _‖
          ≤ δ * (M * |1 - 0|) := mul_le_mul (mem_closedBall_zero_iff.mp z.property)
              (intervalIntegral.norm_integral_le_of_norm_le_const hbd) (norm_nonneg _) hδ.le
        _ = δ * M := by norm_num
        _ ≤ R₀ := hδM
    · let g : ℂ → ℂ := fun w ↦ H (w, extFun χ w)
      have hg_diff : DifferentiableOn ℂ g U := fun w hw ↦ by
        have hwK : w ∈ K := hUK hw
        have hmem_p : (w, extFun χ w) ∈ ball (0 : ℂ × ℂ) R₁ := hsub <| by
          rw [mem_closedBall_zero_iff, Prod.norm_def]
          exact max_le ((mem_closedBall_zero_iff.mp hwK).trans hδ_le)
            (by simpa [extFun, hwK] using hχ.1 ⟨w, hwK⟩)
        exact ((hH_an _ hmem_p).differentiableAt.comp w
          (differentiableAt_id.prodMk (hχ.2.differentiableAt
            (isOpen_ball.mem_nhds hw)))).differentiableWithinAt
      have hev : extFun ⟨briotRaw χ, hbriot_cont χ hχ⟩ =ᶠ[𝓝 z₀]
          fun z : ℂ ↦ z * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ 2 * g ((t : ℂ) * z) := by
        filter_upwards [isOpen_ball.mem_nhds hz₀] with z hz
        have hzK : z ∈ K := hUK hz
        simp only [extFun, hzK, ↓reduceDIte, ContinuousMap.coe_mk, briotRaw]
        congr 1; refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le zero_le_one] at ht
        have hcl : max (0 : ℝ) (min 1 t) = t := by rw [min_eq_right ht.2, max_eq_right ht.1]
        have htzK : (t : ℂ) * z ∈ K := by simpa [hcl] using hscaleK ⟨z, hzK⟩ t
        simp [g, extFun, hcl, htzK]
      exact ((differentiableAt_id.mul
        (hasDerivAt_integral_tsq_mul hg_diff hz₀).1.differentiableAt).congr_of_eventuallyEq
        hev).differentiableWithinAt
  let T : ↥S → ↥S := fun χ ↦
    ⟨⟨briotRaw χ.val, hbriot_cont χ.val χ.property⟩, hbriot_mem χ.val χ.property⟩
  have hT_contr : ContractingWith (1 / 2 : ℝ≥0) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun χ₁ χ₂ ↦ ?_⟩
    change dist (⟨briotRaw χ₁.val, hbriot_cont χ₁.val χ₁.property⟩ : C(K, ℂ))
        ⟨briotRaw χ₂.val, hbriot_cont χ₂.val χ₂.property⟩ ≤
      ((1 / 2 : ℝ≥0) : ℝ) * dist χ₁.val χ₂.val
    rw [ContinuousMap.dist_le (mul_nonneg (by positivity) dist_nonneg)]; intro z
    simp only [ContinuousMap.coe_mk, briotRaw]; rw [dist_eq_norm, ← mul_sub, norm_mul]
    have hint : ∀ χ ∈ S, IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ 2 *
        H (((max 0 (min 1 t) : ℝ) : ℂ) * z.val,
          χ ⟨((max 0 (min 1 t) : ℝ) : ℂ) * z.val, hscaleK z t⟩)) volume 0 1 := fun χ hχ ↦ by
      have hcl : Continuous (fun t : ℝ ↦ ((max 0 (min 1 t) : ℝ) : ℂ) * z.val) :=
        (Complex.continuous_ofReal.comp
          (continuous_const.max (continuous_const.min continuous_id))).mul continuous_const
      exact ((Complex.continuous_ofReal.pow 2).mul ((hH_an.continuousOn.mono hsub).comp_continuous
        (hcl.prodMk (χ.continuous.comp (hcl.subtype_mk _)))
        fun t ↦ hpair_mem χ hχ z t)).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_sub (hint χ₁.val χ₁.property) (hint χ₂.val χ₂.property)]
    have hbd : ∀ t ∈ uIoc (0 : ℝ) 1, ‖(t : ℂ) ^ 2 * H _ - (t : ℂ) ^ 2 * H _‖ ≤
        L * dist χ₁.val χ₂.val := fun t ht ↦ by
      rw [uIoc_of_le zero_le_one] at ht; have ht' := Ioc_subset_Icc_self ht
      rw [← mul_sub, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht'.1]
      let zs : K := ⟨((max 0 (min 1 t) : ℝ) : ℂ) * z.val, hscaleK z t⟩
      have hlip := hH_lip.dist_le_mul _ (hpair_mem χ₁.val χ₁.property z t) _
        (hpair_mem χ₂.val χ₂.property z t)
      rw [Real.coe_toNNReal _ hL_nn, dist_eq_norm] at hlip
      have hp_dist : dist (zs.val, χ₁.val zs) (zs.val, χ₂.val zs) ≤ dist χ₁.val χ₂.val := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        exact ContinuousMap.dist_apply_le_dist zs
      exact (mul_le_mul (pow_le_one₀ ht'.1 ht'.2) (hlip.trans (mul_le_mul_of_nonneg_left hp_dist
        hL_nn)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    calc ‖z.val‖ * ‖∫ t in (0 : ℝ)..1, _‖
        ≤ δ * ((L * dist χ₁.val χ₂.val) * |1 - 0|) :=
          mul_le_mul (mem_closedBall_zero_iff.mp z.property)
            (intervalIntegral.norm_integral_le_of_norm_le_const hbd) (norm_nonneg _) hδ.le
      _ = (δ * L) * dist χ₁.val χ₂.val := by norm_num; ring
      _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist χ₁.val χ₂.val :=
          mul_le_mul_of_nonneg_right (by simpa using hδL) dist_nonneg
  let χ_fix : ↥S := hT_contr.fixedPoint T
  let χ : ℂ → ℂ := extFun χ_fix.val
  have hχ_an_U : AnalyticOnNhd ℂ χ U := χ_fix.property.2.analyticOnNhd isOpen_ball
  have hχ_eq_briot : ∀ z : K, χ z.val = briotRaw χ_fix.val z := fun z ↦ by
    have h1 := congrArg (fun x : ↥S ↦ x.val z) hT_contr.fixedPoint_isFixedPt
    have h2 : χ z.val = χ_fix.val z := by simp [χ, extFun]
    rw [h2, ← h1]; rfl
  have hχ0 : χ 0 = 0 := by rw [hχ_eq_briot ⟨0, mem_closedBall_self hδ.le⟩]; simp [briotRaw]
  let g : ℂ → ℂ := fun w ↦ H (w, χ w)
  have hg_diff : DifferentiableOn ℂ g U := fun w hw ↦ by
    have hwK : w ∈ K := hUK hw
    have hmem_p : (w, χ w) ∈ ball (0 : ℂ × ℂ) R₁ := hsub <| by
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      exact max_le ((mem_closedBall_zero_iff.mp hwK).trans hδ_le)
        (by simpa [χ, extFun, hwK] using χ_fix.property.1 ⟨w, hwK⟩)
    exact ((hH_an _ hmem_p).differentiableAt.comp w
      (differentiableAt_id.prodMk (hχ_an_U w hw).differentiableAt)).differentiableWithinAt
  let ψ : ℂ → ℂ := fun z ↦ ∫ t in (0 : ℝ)..1, (t : ℂ) ^ 2 * g ((t : ℂ) * z)
  have hχ_ψ : ∀ z ∈ U, χ z = z * ψ z := fun z hz ↦ by
    have hzK : z ∈ K := hUK hz
    rw [hχ_eq_briot ⟨z, hzK⟩]; dsimp only [briotRaw, ψ]; congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hcl : max (0 : ℝ) (min 1 t) = t := by rw [min_eq_right ht.2, max_eq_right ht.1]
    have htzK : (t : ℂ) * z ∈ K := by simpa [hcl] using hscaleK ⟨z, hzK⟩ t
    simp [g, χ, extFun, hcl, htzK]
  refine ⟨χ, hχ_an_U 0 (mem_ball_self hδ), hχ0, ?_⟩
  filter_upwards [ball_mem_nhds (0 : ℂ) hδ] with z hz
  obtain ⟨hψ_hd, hψ_ode⟩ := hasDerivAt_integral_tsq_mul hg_diff hz
  have hχ_hd : HasDerivAt χ (1 * ψ z + z * deriv ψ z) z :=
    ((hasDerivAt_id' z).mul (hψ_hd.deriv ▸ hψ_hd)).congr_of_eventuallyEq
      (by filter_upwards [isOpen_ball.mem_nhds hz] with u hu using hχ_ψ u hu)
  rw [hχ_hd.deriv]; nth_rw 1 [hχ_ψ z hz]
  calc z * (1 * ψ z + z * deriv ψ z) + 2 * (z * ψ z) = z * (z * deriv ψ z + 3 * ψ z) := by ring
    _ = z * g z := by rw [hψ_hd.deriv, hψ_ode]
    _ = z * H (z, χ z) := rfl

/-- Any holomorphic solution $\chi$ of $z \chi'(z) + 2 \chi(z) = z H(z, \chi(z))$ near $0$ satisfies
$\chi(0) = 0$ and $\chi'(0) = H(0, 0) / 3$. -/
theorem deriv_zero_of_briotBouquet_neg_two {H : ℂ × ℂ → ℂ} {χ : ℂ → ℂ}
    (hH : AnalyticAt ℂ H (0, 0)) (hχ : AnalyticAt ℂ χ 0)
    (heq : ∀ᶠ z in 𝓝 (0 : ℂ), z * deriv χ z + 2 * χ z = z * H (z, χ z)) :
    χ 0 = 0 ∧ deriv χ 0 = H (0, 0) / 3 := by
  have h0_raw : (0 : ℂ) * deriv χ 0 + 2 * χ 0 = (0 : ℂ) * H (0, χ 0) := heq.self_of_nhds
  simp only [zero_mul, zero_add] at h0_raw
  have hχ0 : χ 0 = 0 := (mul_eq_zero.mp h0_raw).resolve_left two_ne_zero
  have hd_lhs : HasDerivAt (fun z : ℂ ↦ z * deriv χ z + 2 * χ z) (3 * deriv χ 0) 0 :=
    (((hasDerivAt_id' (0 : ℂ)).mul hχ.deriv.differentiableAt.hasDerivAt).add
      (hχ.differentiableAt.hasDerivAt.const_mul (2 : ℂ))).congr_deriv (by ring)
  have hd_rhs : HasDerivAt (fun z : ℂ ↦ z * H (z, χ z)) (H (0, 0)) 0 :=
    ((hasDerivAt_id' (0 : ℂ)).mul
      (hH.comp_of_eq (analyticAt_id.prod hχ) (Prod.ext rfl hχ0)).differentiableAt.hasDerivAt
      ).congr_deriv (by simp [hχ0])
  have h3 : 3 * deriv χ 0 = H (0, 0) :=
    (hd_lhs.congr_of_eventuallyEq (EventuallyEq.symm heq)).unique hd_rhs
  exact ⟨hχ0, eq_div_of_mul_eq (by norm_num) (by linear_combination h3)⟩

end BriotBouquet

/-! ### Real-slice-preserving saddle separatrix straightening -/

section SeparatrixStraightening

/-- **Real-slice-preserving saddle separatrix straightening**: given a planar real-analytic vector
field $X \colon \mathbb{R} \times \mathbb{R} \to \mathbb{R} \times \mathbb{R}$ at $(0, 0)$ with
$X(0, 0) = (0, 0)$ and linear-center Jacobian $DX(0, 0)(q_1, q_2) = (\omega q_2, -\omega q_1)$
($\omega > 0$), there exist a real-analytic `OpenPartialHomeomorph` $\Phi_{\mathrm{sep}}$ fixing
$(0, 0)$ with $D\Phi_{\mathrm{sep}}(0, 0) = \mathrm{id}$ and a holomorphic germ
$G \colon \mathbb{C} \times \mathbb{C} \to \mathbb{C}$ analytic at $(0, 0)$ with $G(0, 0) = 0$ such
that the pushforward $X_1(p) := D\Phi_{\mathrm{sep}}(\Phi_{\mathrm{sep}}^{-1}(p))
(X(\Phi_{\mathrm{sep}}^{-1}(p)))$ satisfies
$((X_1(u, v))_1 : \mathbb{C}) + i ((X_1(u, v))_2 : \mathbb{C}) = -i \omega z (1 + G(z, \bar{z}))$
with $z = u + i v$ for all $p = (u, v)$ near $(0, 0)$. -/
theorem exists_realAnalytic_separatrix_straightening {X : ℝ × ℝ → ℝ × ℝ} {ω : ℝ}
    (hX : AnalyticAt ℝ X (0, 0)) (hX0 : X (0, 0) = (0, 0)) (hω : 0 < ω)
    (hDX : ∀ q : ℝ × ℝ, fderiv ℝ X (0, 0) q = (ω * q.2, -ω * q.1)) :
    ∃ (Φ_sep : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (G : ℂ × ℂ → ℂ),
      (0, 0) ∈ Φ_sep.source ∧ Φ_sep (0, 0) = (0, 0) ∧
      AnalyticOnNhd ℝ Φ_sep Φ_sep.source ∧ AnalyticOnNhd ℝ Φ_sep.symm Φ_sep.target ∧
      (∀ q : ℝ × ℝ, fderiv ℝ Φ_sep (0, 0) q = q) ∧
      AnalyticAt ℂ G (0, 0) ∧ G (0, 0) = 0 ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
        let X₁ : ℝ × ℝ → ℝ × ℝ := fun q ↦ fderiv ℝ Φ_sep (Φ_sep.symm q) (X (Φ_sep.symm q))
        let z : ℂ := (p.1 : ℂ) + Complex.I * (p.2 : ℂ)
        ((X₁ p).1 : ℂ) + Complex.I * ((X₁ p).2 : ℂ) =
          -Complex.I * (ω : ℂ) * z * (1 + G (z, star z)) := by
  let toPiR : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun i ↦
      if i = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ
  let fromPiR : (Fin 2 → ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.proj (0 : Fin 2)).prod (ContinuousLinearMap.proj (1 : Fin 2))
  let X_pi : (Fin 2 → ℝ) → (Fin 2 → ℝ) := toPiR ∘ X ∘ fromPiR
  have hX_pi : AnalyticAt ℝ X_pi 0 :=
    (toPiR.analyticAt _).comp (hX.comp_of_eq (fromPiR.analyticAt 0) rfl)
  obtain ⟨r_X, hr_X, X_C, hXC_an_raw, hXC_real, _⟩ := hX_pi.exists_complexification_pi
  have h0_pi : (fun _ : Fin 2 ↦ ((0 : ℝ) : ℂ)) = (0 : Fin 2 → ℂ) := by ext; simp
  have hXC_an : AnalyticOnNhd ℂ X_C (ball 0 r_X) := h0_pi ▸ hXC_an_raw
  have hXC0 : X_C 0 = 0 := by
    have h0 := hXC_real 0 (mem_ball_self hr_X)
    rw [show (fun i : Fin 2 ↦ (((0 : Fin 2 → ℝ) i : ℝ) : ℂ)) = 0 by ext; simp] at h0
    rw [h0]; ext k; fin_cases k <;> simp [X_pi, toPiR, fromPiR, hX0]
  let embR : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℂ) := ContinuousLinearMap.piMap fun _ ↦ Complex.ofRealCLM
  have hDXC_real : ∀ v : Fin 2 → ℝ,
      fderiv ℂ X_C 0 (embR v) = embR (toPiR (fderiv ℝ X (0, 0) (fromPiR v))) := by
    have hd1 : HasFDerivAt (X_C ∘ embR)
        (((fderiv ℂ X_C 0).restrictScalars ℝ).comp embR) 0 :=
      (map_zero embR ▸ (hXC_an 0 (mem_ball_self hr_X)).differentiableAt.hasFDerivAt.restrictScalars
        ℝ).comp 0 embR.hasFDerivAt
    have hd2 : HasFDerivAt (embR ∘ X_pi)
        (embR.comp (toPiR.comp ((fderiv ℝ X (0, 0)).comp fromPiR))) 0 := by
      have hc : HasFDerivAt (toPiR ∘ X) (toPiR.comp (fderiv ℝ X (0, 0))) (fromPiR 0) := by
        rw [map_zero]; exact toPiR.hasFDerivAt.comp (0, 0) hX.differentiableAt.hasFDerivAt
      exact embR.hasFDerivAt.comp 0 (hc.comp 0 fromPiR.hasFDerivAt)
    have heq := (hd1.congr_of_eventuallyEq (by
      filter_upwards [ball_mem_nhds (0 : Fin 2 → ℝ) hr_X] with v hv
      exact (hXC_real v hv).symm)).unique hd2
    exact fun v ↦ DFunLike.congr_fun heq v
  have hDXC : ∀ u : Fin 2 → ℂ,
      fderiv ℂ X_C 0 u 0 = (ω : ℂ) * u 1 ∧ fderiv ℂ X_C 0 u 1 = -(ω : ℂ) * u 0 := by
    have he0 := hDXC_real (Pi.single 0 1)
    have he1 := hDXC_real (Pi.single 1 1)
    have hs0 : embR (Pi.single 0 1) = Pi.single (0 : Fin 2) (1 : ℂ) := by
      ext i; fin_cases i <;> simp [embR]
    have hs1 : embR (Pi.single 1 1) = Pi.single (1 : Fin 2) (1 : ℂ) := by
      ext i; fin_cases i <;> simp [embR]
    have hfp0 : fromPiR (Pi.single 0 1) = (1, 0) := by ext <;> simp [fromPiR]
    have hfp1 : fromPiR (Pi.single 1 1) = (0, 1) := by ext <;> simp [fromPiR]
    have h0v : embR (toPiR (fderiv ℝ X (0, 0) (1, 0))) = ![0, -(ω : ℂ)] := by
      ext i; fin_cases i <;> simp [embR, toPiR, hDX]
    have h1v : embR (toPiR (fderiv ℝ X (0, 0) (0, 1))) = ![(ω : ℂ), 0] := by
      ext i; fin_cases i <;> simp [embR, toPiR, hDX]
    rw [hs0, hfp0, h0v] at he0; rw [hs1, hfp1, h1v] at he1
    intro u
    have hu : u = u 0 • Pi.single (0 : Fin 2) (1 : ℂ) + u 1 • Pi.single (1 : Fin 2) (1 : ℂ) := by
      ext i; fin_cases i <;> simp
    constructor
    · conv_lhs => rw [hu]
      rw [map_add, map_smul, map_smul, he0, he1]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      ring
    · conv_lhs => rw [hu]
      rw [map_add, map_smul, map_smul, he0, he1]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      ring
  let fromConj : (ℂ × ℂ) →L[ℂ] (Fin 2 → ℂ) := ContinuousLinearMap.pi fun i ↦
    if i = 0 then (2 : ℂ)⁻¹ • (ContinuousLinearMap.fst ℂ ℂ ℂ + ContinuousLinearMap.snd ℂ ℂ ℂ)
    else (2 * Complex.I)⁻¹ • (ContinuousLinearMap.fst ℂ ℂ ℂ - ContinuousLinearMap.snd ℂ ℂ ℂ)
  let F : ℂ × ℂ → ℂ := fun q ↦ X_C (fromConj q) 0 + Complex.I * X_C (fromConj q) 1
  let F_tilde : ℂ × ℂ → ℂ := fun q ↦ X_C (fromConj q) 0 - Complex.I * X_C (fromConj q) 1
  have hFC_comp : AnalyticAt ℂ (X_C ∘ fromConj) (0, 0) :=
    (hXC_an 0 (mem_ball_self hr_X)).comp_of_eq (fromConj.analyticAt (0, 0)) (map_zero fromConj)
  have hF_an : AnalyticAt ℂ F (0, 0) :=
    ((ContinuousLinearMap.proj (0 : Fin 2)).analyticAt _ |>.comp hFC_comp).add
      (analyticAt_const.mul ((ContinuousLinearMap.proj (1 : Fin 2)).analyticAt _ |>.comp hFC_comp))
  have hFt_an : AnalyticAt ℂ F_tilde (0, 0) :=
    ((ContinuousLinearMap.proj (0 : Fin 2)).analyticAt _ |>.comp hFC_comp).sub
      (analyticAt_const.mul ((ContinuousLinearMap.proj (1 : Fin 2)).analyticAt _ |>.comp hFC_comp))
  have hF0 : F (0, 0) = 0 := by
    have h0 := fromConj.map_zero; change X_C (fromConj 0) 0 + Complex.I * X_C (fromConj 0) 1 = 0
    rw [h0, hXC0]; simp
  have hFt0 : F_tilde (0, 0) = 0 := by
    have h0 := fromConj.map_zero; change X_C (fromConj 0) 0 - Complex.I * X_C (fromConj 0) 1 = 0
    rw [h0, hXC0]; simp
  have h2I_inv : (2 * Complex.I)⁻¹ = -Complex.I / 2 := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    rw [mul_inv_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    calc 1 = -(Complex.I * Complex.I) := by simp
      _ = 2 * Complex.I * (-Complex.I / 2) := by ring
  have hDF_all : HasFDerivAt F ((-Complex.I * (ω : ℂ)) • ContinuousLinearMap.fst ℂ ℂ ℂ) (0, 0) ∧
      HasFDerivAt F_tilde ((Complex.I * (ω : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ) (0, 0) := by
    have hcomp : HasFDerivAt (X_C ∘ fromConj) ((fderiv ℂ X_C 0).comp fromConj) (0, 0) := by
      have hc : HasFDerivAt X_C (fderiv ℂ X_C 0) (fromConj (0, 0)) := by
        change HasFDerivAt X_C (fderiv ℂ X_C 0) (fromConj 0)
        rw [fromConj.map_zero]; exact (hXC_an 0 (mem_ball_self hr_X)).differentiableAt.hasFDerivAt
      exact hc.comp (0, 0) fromConj.hasFDerivAt
    have hd0 :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).hasFDerivAt.comp (0, 0) hcomp
    have hd1 :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).hasFDerivAt.comp (0, 0) hcomp
    have hfrom_0 : ∀ q : ℂ × ℂ, fromConj q 0 = (2 : ℂ)⁻¹ * (q.1 + q.2) := fun q ↦ by
      simp only [fromConj, ContinuousLinearMap.pi_apply, ↓reduceIte, smul_apply, add_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    have hfrom_1 : ∀ q : ℂ × ℂ, fromConj q 1 = (-Complex.I / 2) * (q.1 - q.2) := fun q ↦ by
      simp [fromConj, h2I_inv]
    constructor
    · refine (hd0.add (hd1.const_mul Complex.I)).congr_fderiv (ContinuousLinearMap.ext fun q ↦ ?_)
      have h01 := hDXC (fromConj q)
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        smul_apply, smul_eq_mul, ContinuousLinearMap.coe_fst']
      rw [h01.1, h01.2, hfrom_0, hfrom_1]; ring
    · refine (hd0.sub (hd1.const_mul Complex.I)).congr_fderiv (ContinuousLinearMap.ext fun q ↦ ?_)
      have h01 := hDXC (fromConj q)
      simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        smul_apply, smul_eq_mul, ContinuousLinearMap.coe_snd']
      rw [h01.1, h01.2, hfrom_0, hfrom_1]; ring
  let A : ℂ × ℂ → ℂ := fun q ↦ F q - (-Complex.I * (ω : ℂ) * q.1)
  let A_tilde : ℂ × ℂ → ℂ := fun q ↦ F_tilde q - Complex.I * (ω : ℂ) * q.2
  have hDA0 : fderiv ℂ A (0, 0) = 0 := by
    have hd := hDF_all.1.sub (hasFDerivAt_fst.const_mul (-Complex.I * (ω : ℂ)))
    rw [sub_self] at hd; exact hd.fderiv
  have hDAt0 : fderiv ℂ A_tilde (0, 0) = 0 := by
    have hd := hDF_all.2.sub (hasFDerivAt_snd.const_mul (Complex.I * (ω : ℂ)))
    rw [sub_self] at hd; exact hd.fderiv
  obtain ⟨B₁, hB₁_an, hB₁_eq⟩ := exists_analyticAt_factor_fst_sq
    (hF_an.sub (analyticAt_const.mul analyticAt_fst)) (by simp [hF0]) hDA0
  obtain ⟨B₂, hB₂_an, hB₂_eq⟩ := exists_analyticAt_factor_fst_sq
    (hFt_an.sub (analyticAt_const.mul analyticAt_snd)) (by simp [hFt0]) hDAt0
  have hIω_ne : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω.ne')
  let H_bb : ℂ × ℂ → ℂ := fun p ↦ (B₁ p + p.2 * B₂ p) / (Complex.I * (ω : ℂ) + p.1 * B₂ p)
  have hH_bb : AnalyticAt ℂ H_bb (0, 0) :=
    (hB₁_an.add (analyticAt_snd.mul hB₂_an)).div
      (analyticAt_const.add (analyticAt_fst.mul hB₂_an)) (by simpa using hIω_ne)
  obtain ⟨χ, hχ_an, hχ0, hχ_ode⟩ := exists_analyticAt_briotBouquet_neg_two hH_bb
  let ψ : ℂ → ℂ := fun ξ ↦ ξ * χ ξ
  have hψ_an : AnalyticAt ℂ ψ 0 := analyticAt_id.mul hχ_an
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ_hd0 : HasDerivAt ψ 0 0 :=
    ((hasDerivAt_id' (0 : ℂ)).mul hχ_an.differentiableAt.hasDerivAt).congr_deriv (by simp [hχ0])
  have hψ_d0 : deriv ψ 0 = 0 := hψ_hd0.deriv
  have hψ_sep : ∀ᶠ ξ in 𝓝 (0 : ℂ), deriv ψ ξ * F_tilde (ψ ξ, ξ) = F (ψ ξ, ξ) := by
    have hpair_tendsto : Tendsto (fun ξ : ℂ ↦ (ξ, χ ξ)) (𝓝 0) (𝓝 (0, 0)) := by
      have hχt := hχ_an.continuousAt.tendsto; rw [hχ0] at hχt
      exact tendsto_id.prodMk_nhds hχt
    have hden_ne : ∀ᶠ ξ in 𝓝 (0 : ℂ), Complex.I * (ω : ℂ) + ξ * B₂ (ξ, χ ξ) ≠ 0 := by
      have ht : Tendsto (fun ξ : ℂ ↦ Complex.I * (ω : ℂ) + ξ * B₂ (ξ, χ ξ)) (𝓝 0)
          (𝓝 (Complex.I * (ω : ℂ) + 0 * B₂ (0, 0))) :=
        tendsto_const_nhds.add (tendsto_id.mul (hB₂_an.continuousAt.tendsto.comp hpair_tendsto))
      rw [zero_mul, add_zero] at ht; exact ht.eventually (isOpen_ne.mem_nhds hIω_ne)
    filter_upwards [hχ_an.eventually_analyticAt, hχ_ode, hden_ne,
      hpair_tendsto.eventually hB₁_eq, hpair_tendsto.eventually hB₂_eq]
      with ξ hχ_ξ hode hden hA₁ hA₂
    have hdψ : deriv ψ ξ = χ ξ + ξ * deriv χ ξ := by
      have hd := (hasDerivAt_id' ξ).mul hχ_ξ.differentiableAt.hasDerivAt
      rw [one_mul] at hd; exact hd.deriv
    have hF_val : F (ψ ξ, ξ) = -Complex.I * (ω : ℂ) * (ξ * χ ξ) + ξ ^ 2 * B₁ (ξ, χ ξ) := by
      have h : F (ξ * χ ξ, ξ) = A (ξ * χ ξ, ξ) + (-Complex.I * (ω : ℂ) * (ξ * χ ξ)) := by simp [A]
      rw [show ψ ξ = ξ * χ ξ from rfl, h]
      have hA₁' : A (ξ * χ ξ, ξ) = ξ ^ 2 * B₁ (ξ, χ ξ) := by simpa [A, mul_assoc] using hA₁
      rw [hA₁']; ring
    have hFt_val : F_tilde (ψ ξ, ξ) = Complex.I * (ω : ℂ) * ξ + ξ ^ 2 * B₂ (ξ, χ ξ) := by
      have h : F_tilde (ξ * χ ξ, ξ) = A_tilde (ξ * χ ξ, ξ) + Complex.I * (ω : ℂ) * ξ := by
        simp [A_tilde]
      rw [show ψ ξ = ξ * χ ξ from rfl, h]
      have hA₂' : A_tilde (ξ * χ ξ, ξ) = ξ ^ 2 * B₂ (ξ, χ ξ) := by
        simpa [A_tilde, mul_assoc] using hA₂
      rw [hA₂']; ring
    have hmul : (ξ * deriv χ ξ + 2 * χ ξ) * (Complex.I * (ω : ℂ) + ξ * B₂ (ξ, χ ξ)) =
        ξ * (B₁ (ξ, χ ξ) + χ ξ * B₂ (ξ, χ ξ)) := by
      rw [hode]; dsimp only [H_bb]; rw [mul_assoc, div_mul_cancel₀ _ hden]
    rw [hdψ, hF_val, hFt_val]; linear_combination ξ * hmul
  let L_plus : (ℝ × ℝ) →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    Complex.I • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  let L_minus : (ℝ × ℝ) →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) -
    Complex.I • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  let reImCLM : ℂ →L[ℝ] (ℝ × ℝ) := Complex.reCLM.prod Complex.imCLM
  let Z_R : ℝ × ℝ → ℂ := fun q ↦ L_plus q - ψ (L_minus q)
  let φ : ℝ × ℝ → ℝ × ℝ := fun q ↦ reImCLM (Z_R q)
  have hφ_an : AnalyticAt ℝ φ (0, 0) := (reImCLM.analyticAt _).comp
    ((L_plus.analyticAt (0, 0)).sub
      ((hψ_an.restrictScalars (𝕜 := ℝ)).comp_of_eq (L_minus.analyticAt (0, 0)) (map_zero L_minus)))
  have hφ0 : φ (0, 0) = (0, 0) := by
    have h0 : (0, 0) = (0 : ℝ × ℝ) := rfl
    change reImCLM (L_plus 0 - ψ (L_minus 0)) = 0
    rw [L_plus.map_zero, L_minus.map_zero, hψ0, sub_self, reImCLM.map_zero]
  have hφ_hd : HasFDerivAt φ (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (0, 0) := by
    have hψ_R : HasFDerivAt (fun q : ℝ × ℝ ↦ ψ (L_minus q)) (0 : (ℝ × ℝ) →L[ℝ] ℂ) (0, 0) := by
      have hdψ0 : HasFDerivAt ψ (0 : ℂ →L[ℝ] ℂ) (L_minus 0) := by
        rw [L_minus.map_zero]; simpa using hψ_hd0.hasFDerivAt.restrictScalars ℝ
      exact (hdψ0.comp (0, 0) L_minus.hasFDerivAt).congr_fderiv (by simp)
    have hZ_hd : HasFDerivAt Z_R L_plus (0, 0) :=
      (L_plus.hasFDerivAt.sub hψ_R).congr_fderiv (by simp)
    refine (reImCLM.hasFDerivAt.comp (0, 0) hZ_hd).congr_fderiv (ContinuousLinearMap.ext fun q ↦ ?_)
    ext <;> simp [reImCLM, L_plus]
  obtain ⟨Φ_sep, hΦ_coe, h0_src, _, hΦ_an_src, hΦ_an_symm⟩ :=
    hφ_an.exists_openPartialHomeomorph
      (L := ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) hφ_hd.fderiv univ_mem
  have hΦ0 : Φ_sep (0, 0) = (0, 0) := by rw [hΦ_coe, hφ0]
  let ψ_tilde : ℂ → ℂ := fun ζ ↦ star (ψ (star ζ))
  have hψt_an0 : AnalyticAt ℂ ψ_tilde 0 := by
    simpa [ψ_tilde, Function.comp_def] using hψ_an.star_star
  have hψt_hd0 : HasDerivAt ψ_tilde 0 0 := by
    have hd : deriv ψ_tilde 0 = 0 := by
      simpa [ψ_tilde, Function.comp_def, Complex.star_def, hψ_d0] using
        congrFun (deriv_star_conj (f := ψ)) (0 : ℂ)
    have hda := hψt_an0.differentiableAt.hasDerivAt
    rwa [hd] at hda
  let Ψ_C : ℂ × ℂ → ℂ × ℂ := fun q ↦ (q.1 - ψ q.2, q.2 - ψ_tilde q.1)
  have hΨ_an : AnalyticAt ℂ Ψ_C (0, 0) :=
    (analyticAt_fst.sub (hψ_an.comp_of_eq analyticAt_snd rfl)).prod
      (analyticAt_snd.sub (hψt_an0.comp_of_eq analyticAt_fst rfl))
  have hΨ_hd : HasFDerivAt Ψ_C (ContinuousLinearMap.id ℂ (ℂ × ℂ)) (0, 0) := by
    have h1 : HasFDerivAt (fun q : ℂ × ℂ ↦ q.1 - ψ q.2) (ContinuousLinearMap.fst ℂ ℂ ℂ) (0, 0) := by
      have hsub := (hasFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := (0, 0))).sub
        ((hψ_hd0.hasFDerivAt.comp (0, 0) (hasFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ))))
      exact hsub.congr_fderiv (by simp)
    have h2 : HasFDerivAt (fun q : ℂ × ℂ ↦ q.2 - ψ_tilde q.1)
        (ContinuousLinearMap.snd ℂ ℂ ℂ) (0, 0) := by
      have hsub := (hasFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := (0, 0))).sub
        ((hψt_hd0.hasFDerivAt.comp (0, 0) (hasFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ))))
      exact hsub.congr_fderiv (by simp)
    refine (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun q ↦ by ext <;> simp)
  obtain ⟨Θ_C, hΘ_coe, h0_Θsrc, _, _, hΘ_an_symm⟩ :=
    hΨ_an.exists_openPartialHomeomorph
      (L := ContinuousLinearEquiv.refl ℂ (ℂ × ℂ)) hΨ_hd.fderiv univ_mem
  have hΘ0 : Θ_C (0, 0) = (0, 0) := by rw [hΘ_coe]; simp [Ψ_C, ψ_tilde, hψ0]
  have h0_Θtgt : ((0, 0) : ℂ × ℂ) ∈ Θ_C.target := hΘ0 ▸ Θ_C.map_source h0_Θsrc
  have hΘsymm0 : Θ_C.symm (0, 0) = (0, 0) :=
    (congrArg Θ_C.symm hΘ0.symm).trans (Θ_C.left_inv h0_Θsrc)
  have hΘsymm_an0 : AnalyticAt ℂ Θ_C.symm (0, 0) := hΘ_an_symm (0, 0) h0_Θtgt
  have hΘsymm_hd : HasFDerivAt Θ_C.symm (ContinuousLinearMap.id ℂ (ℂ × ℂ)) (0, 0) := by
    have hcomp := (hΘsymm0 ▸ hΨ_hd).comp (0, 0) hΘsymm_an0.differentiableAt.hasFDerivAt
    have hev : (Ψ_C ∘ Θ_C.symm) =ᶠ[𝓝 ((0, 0) : ℂ × ℂ)] id := by
      filter_upwards [Θ_C.open_target.mem_nhds h0_Θtgt] with r hr
      simpa [hΘ_coe] using Θ_C.right_inv hr
    have hid := (hcomp.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id (0, 0))
    rw [ContinuousLinearMap.id_comp] at hid
    exact hid ▸ hΘsymm_an0.differentiableAt.hasFDerivAt
  let F₁ : ℂ × ℂ → ℂ := fun r ↦ F (Θ_C.symm r) - deriv ψ (Θ_C.symm r).2 * F_tilde (Θ_C.symm r)
  have hF₁_an : AnalyticAt ℂ F₁ (0, 0) :=
    (hF_an.comp_of_eq hΘsymm_an0 hΘsymm0).sub
      ((hψ_an.deriv.comp_of_eq (analyticAt_snd.comp hΘsymm_an0)
        (by simp [hΘsymm0])).mul (hFt_an.comp_of_eq hΘsymm_an0 hΘsymm0))
  have hF₁_zero : ∀ᶠ w in 𝓝 (0 : ℂ), F₁ (0, w) = 0 := by
    have hcont0 : ContinuousAt (fun w : ℂ ↦ Θ_C.symm (0, w)) 0 :=
      hΘsymm_an0.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    have htgt_ev : ∀ᶠ w in 𝓝 (0 : ℂ), ((0 : ℂ), w) ∈ Θ_C.target :=
      (continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds
        (Θ_C.open_target.mem_nhds h0_Θtgt)
    have hsep_ev : ∀ᶠ w in 𝓝 (0 : ℂ),
        deriv ψ (Θ_C.symm (0, w)).2 * F_tilde (ψ (Θ_C.symm (0, w)).2, (Θ_C.symm (0, w)).2) =
          F (ψ (Θ_C.symm (0, w)).2, (Θ_C.symm (0, w)).2) := by
      have ht2 : Tendsto (fun w : ℂ ↦ (Θ_C.symm (0, w)).2) (𝓝 0) (𝓝 0) := by
        have ht := (continuousAt_snd.comp hcont0).tendsto
        change Tendsto (fun w : ℂ ↦ (Θ_C.symm (0, w)).2) (𝓝 0) (𝓝 (Θ_C.symm (0, 0)).2) at ht
        simpa [hΘsymm0] using ht
      exact ht2.eventually hψ_sep
    filter_upwards [htgt_ev, hsep_ev] with w hw hsep
    have hrinv : Ψ_C (Θ_C.symm (0, w)) = (0, w) := by simpa [hΘ_coe] using Θ_C.right_inv hw
    have hpair : Θ_C.symm (0, w) = (ψ (Θ_C.symm (0, w)).2, (Θ_C.symm (0, w)).2) :=
      Prod.ext (sub_eq_zero.mp (congrArg Prod.fst hrinv)) rfl
    dsimp only [F₁]; rw [hpair, hsep, sub_self]
  have hDF₁ : fderiv ℂ F₁ (0, 0) (1, 0) = -Complex.I * (ω : ℂ) := by
    have hd1 : HasFDerivAt (F ∘ Θ_C.symm)
        ((-Complex.I * (ω : ℂ)) • ContinuousLinearMap.fst ℂ ℂ ℂ) (0, 0) :=
      ((hΘsymm0 ▸ hDF_all.1).comp (0, 0) hΘsymm_hd).congr_fderiv (by simp)
    have hd2 : HasFDerivAt (fun r : ℂ × ℂ ↦ deriv ψ (Θ_C.symm r).2)
        (fderiv ℂ (fun r : ℂ × ℂ ↦ deriv ψ (Θ_C.symm r).2) (0, 0)) (0, 0) :=
      (hψ_an.deriv.comp_of_eq (analyticAt_snd.comp hΘsymm_an0)
        (by simp [hΘsymm0])).differentiableAt.hasFDerivAt
    have hd3 : HasFDerivAt (F_tilde ∘ Θ_C.symm)
        ((Complex.I * (ω : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ) (0, 0) :=
      ((hΘsymm0 ▸ hDF_all.2).comp (0, 0) hΘsymm_hd).congr_fderiv (by simp)
    have hfderiv_eq := (hd1.sub (hd2.mul hd3)).fderiv
    change fderiv ℂ F₁ (0, 0) (1, 0) = -Complex.I * (ω : ℂ)
    rw [show F₁ = (F ∘ Θ_C.symm) - (fun r ↦ deriv ψ (Θ_C.symm r).2) * (F_tilde ∘ Θ_C.symm) from rfl,
      hfderiv_eq]
    simp [hΘsymm0, hψ_d0, hFt0]
  obtain ⟨Q, hQ_an, hQ0_ev, hQ_eq⟩ := exists_analyticAt_factor_fst hF₁_an hF₁_zero
  have hQ0 : Q (0, 0) = -Complex.I * (ω : ℂ) := by rw [hQ0_ev.self_of_nhds, hDF₁]
  have hnIω_ne : -Complex.I * (ω : ℂ) ≠ 0 := by rw [neg_mul]; exact neg_ne_zero.mpr hIω_ne
  let G : ℂ × ℂ → ℂ := fun r ↦ Q r / (-Complex.I * (ω : ℂ)) - 1
  have hG0 : G (0, 0) = 0 := by
    change Q (0, 0) / (-Complex.I * (ω : ℂ)) - 1 = 0; rw [hQ0, div_self hnIω_ne, sub_self]
  refine ⟨Φ_sep, G, h0_src, hΦ0, hΦ_coe ▸ hΦ_an_src, hΦ_an_symm,
    fun q ↦ by rw [hΦ_coe, hφ_hd.fderiv]; rfl,
    (hQ_an.div analyticAt_const hnIω_ne).sub analyticAt_const, hG0, ?_⟩
  let toConjR : (ℝ × ℝ) →L[ℝ] (ℂ × ℂ) := L_plus.prod L_minus
  have h0_Φtgt : ((0, 0) : ℝ × ℝ) ∈ Φ_sep.target := hΦ0 ▸ Φ_sep.map_source h0_src
  have hΦsymm0 : Φ_sep.symm (0, 0) = (0, 0) :=
    (congrArg Φ_sep.symm hΦ0.symm).trans (Φ_sep.left_inv h0_src)
  have hΨ_real : ∀ q : ℝ × ℝ, Ψ_C (toConjR q) = toConjR (φ q) := fun q ↦ by
    have hconj : star (L_plus q) = L_minus q := by
      simp only [L_plus, L_minus, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
        Complex.ofRealCLM_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_apply, smul_eq_mul, star_add, star_mul']
      simp [sub_eq_add_neg]
    have hZ_re_im : (Z_R q).re + Complex.I * (Z_R q).im = Z_R q := by
      rw [mul_comm Complex.I]; exact Complex.re_add_im (Z_R q)
    ext
    · change L_plus q - ψ (L_minus q) = L_plus (reImCLM (Z_R q))
      have hLp : L_plus (reImCLM (Z_R q)) = (Z_R q).re + Complex.I * (Z_R q).im := by
        simp [L_plus, reImCLM]
      rw [hLp, hZ_re_im]
    · have hst : L_minus q - ψ_tilde (L_plus q) = star (Z_R q) := by
        simp only [ψ_tilde, Z_R, star_sub, hconj]
      change L_minus q - ψ_tilde (L_plus q) = L_minus (reImCLM (Z_R q))
      rw [hst]
      have hLm : L_minus (reImCLM (Z_R q)) = (Z_R q).re - Complex.I * (Z_R q).im := by
        simp [L_minus, reImCLM]
      rw [hLm]; apply Complex.ext <;> simp
  have hLplus_reIm : ∀ w : ℂ, L_plus (reImCLM w) = w := fun w ↦ by
    simp [L_plus, reImCLM, mul_comm Complex.I, Complex.re_add_im]
  have htoConj_tendsto : Tendsto toConjR (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    have hc := (toConjR.continuous.continuousAt (x := (0, 0))).tendsto
    simpa [show toConjR (0, 0) = (0, 0) from map_zero toConjR] using hc
  have hpull : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      AnalyticAt ℂ ψ (L_minus (Φ_sep.symm p)) ∧ toPiR (Φ_sep.symm p) ∈ ball (0 : Fin 2 → ℝ) r_X ∧
        toConjR (Φ_sep.symm p) ∈ Θ_C.source := by
    have ht : Tendsto Φ_sep.symm (𝓝 (0, 0)) (𝓝 (0, 0)) := by
      simpa [hΦsymm0] using (hΦ_an_symm (0, 0) h0_Φtgt).continuousAt.tendsto
    have hψ_ev : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), AnalyticAt ℂ ψ (L_minus q) :=
      (by have hc := (L_minus.continuous.continuousAt (x := (0, 0))).tendsto
          simpa [show L_minus (0, 0) = 0 from map_zero L_minus] using hc :
        Tendsto L_minus (𝓝 (0, 0)) (𝓝 0)).eventually hψ_an.eventually_analyticAt
    have hX_ev : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), toPiR q ∈ ball (0 : Fin 2 → ℝ) r_X :=
      (by have hc := (toPiR.continuous.continuousAt (x := (0, 0))).tendsto
          simpa [show toPiR (0, 0) = 0 from map_zero toPiR] using hc :
        Tendsto toPiR (𝓝 (0, 0)) (𝓝 0)).eventually (ball_mem_nhds 0 hr_X)
    exact ht.eventually
      (hψ_ev.and (hX_ev.and (htoConj_tendsto.eventually (Θ_C.open_source.mem_nhds h0_Θsrc))))
  filter_upwards [Φ_sep.open_target.mem_nhds h0_Φtgt, hpull, htoConj_tendsto.eventually hQ_eq]
    with p hp_tgt ⟨hψ_q, hq_ball, hq_Θsrc⟩ hp_Q
  dsimp only; set q : ℝ × ℝ := Φ_sep.symm p
  have hΘ_symm_p : Θ_C.symm (toConjR p) = toConjR q := by
    have hΘ_apply : Θ_C (toConjR q) = toConjR p := by
      rw [hΘ_coe, hΨ_real q, ← hΦ_coe, Φ_sep.right_inv hp_tgt]
    rw [← hΘ_apply, Θ_C.left_inv hq_Θsrc]
  have hd_ZR : HasFDerivAt Z_R
      (L_plus - ((ContinuousLinearMap.id ℂ ℂ).smulRight (deriv ψ (L_minus q))
        |>.restrictScalars ℝ).comp L_minus) q := by
    have hdψ : HasFDerivAt ψ ((ContinuousLinearMap.id ℂ ℂ).smulRight (deriv ψ (L_minus q)))
        (L_minus q) := hψ_q.differentiableAt.hasDerivAt.hasFDerivAt
    exact (L_plus.hasFDerivAt.sub ((hdψ.restrictScalars ℝ).comp q L_minus.hasFDerivAt)).congr_fderiv
      (by simp)
  have hd_Lplus_Φ : HasFDerivAt (L_plus ∘ Φ_sep) (L_plus.comp (fderiv ℝ Φ_sep q)) q :=
    L_plus.hasFDerivAt.comp q
      (hΦ_coe ▸ (hΦ_an_src q (Φ_sep.map_target hp_tgt)).differentiableAt.hasFDerivAt)
  have heq_ZR : (L_plus ∘ Φ_sep) = Z_R := by ext u; simp [hΦ_coe, φ, hLplus_reIm]
  have hX₁_val := DFunLike.congr_fun ((heq_ZR ▸ hd_Lplus_Φ).unique hd_ZR) (X q)
  simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at hX₁_val
  have hfrom_q : fromConj (toConjR q) = fun i ↦ (toPiR q i : ℂ) := by
    have hLp_q : (toConjR q).1 = (q.1 : ℂ) + Complex.I * (q.2 : ℂ) := by simp [toConjR, L_plus]
    have hLm_q : (toConjR q).2 = (q.1 : ℂ) - Complex.I * (q.2 : ℂ) := by simp [toConjR, L_minus]
    ext i; fin_cases i
    · change (2 : ℂ)⁻¹ * ((toConjR q).1 + (toConjR q).2) = (toPiR q 0 : ℂ)
      rw [hLp_q, hLm_q]; simp only [toPiR, ContinuousLinearMap.pi_apply, ↓reduceIte,
        ContinuousLinearMap.coe_fst']; ring
    · have h1 : fromConj (toConjR q) ((fun i ↦ i) ⟨1, by decide⟩) =
          (-Complex.I / 2) * ((toConjR q).1 - (toConjR q).2) := by
        simp [fromConj, h2I_inv]
      rw [h1, hLp_q, hLm_q]
      have h2 : toPiR q ((fun i ↦ i) ⟨1, by decide⟩) = q.2 := by simp [toPiR]
      rw [h2]
      calc (-Complex.I / 2) * (((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) -
              ((q.1 : ℂ) - Complex.I * (q.2 : ℂ)))
          = -(Complex.I * Complex.I) * (q.2 : ℂ) := by ring
        _ = (q.2 : ℂ) := by simp
  have hXC_q : X_C (fromConj (toConjR q)) = fun k ↦ (X_pi (toPiR q) k : ℂ) := by
    rw [hfrom_q, hXC_real (toPiR q) hq_ball]
  have hFq : F (toConjR q) = L_plus (X q) := by
    have h0 : X_C (fromConj (toConjR q)) 0 = ((X q).1 : ℂ) := by
      rw [hXC_q]; simp [X_pi, toPiR, fromPiR]
    have h1 : X_C (fromConj (toConjR q)) 1 = ((X q).2 : ℂ) := by
      rw [hXC_q]; simp [X_pi, toPiR, fromPiR]
    simp [F, h0, h1, L_plus]
  have hFtq : F_tilde (toConjR q) = L_minus (X q) := by
    have h0 : X_C (fromConj (toConjR q)) 0 = ((X q).1 : ℂ) := by
      rw [hXC_q]; simp [X_pi, toPiR, fromPiR]
    have h1 : X_C (fromConj (toConjR q)) 1 = ((X q).2 : ℂ) := by
      rw [hXC_q]; simp [X_pi, toPiR, fromPiR]
    simp [F_tilde, h0, h1, L_minus]
  let z : ℂ := (p.1 : ℂ) + Complex.I * (p.2 : ℂ)
  have htoConj_p : toConjR p = (z, star z) := by
    ext
    · rfl
    · simp only [toConjR, ContinuousLinearMap.prod_apply, L_minus, sub_apply,
        ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_apply, smul_eq_mul, z, star_add, star_mul']
      simp [sub_eq_add_neg]
  have hLHS : ((fderiv ℝ Φ_sep q (X q)).1 : ℂ) + Complex.I * ((fderiv ℝ Φ_sep q (X q)).2 : ℂ) =
      L_plus (fderiv ℝ Φ_sep q (X q)) := by simp [L_plus]
  rw [hLHS, hX₁_val, mul_comm (L_minus (X q)), ← hFq, ← hFtq]
  have hF₁_p : F (toConjR q) - deriv ψ (L_minus q) * F_tilde (toConjR q) = F₁ (toConjR p) := by
    dsimp only [F₁]; rw [hΘ_symm_p]; rfl
  rw [hF₁_p, hp_Q, htoConj_p]; dsimp only [G]
  have hQ_rw : Q (z, star z) =
      (-Complex.I * (ω : ℂ)) * (1 + (Q (z, star z) / (-Complex.I * (ω : ℂ)) - 1)) := by
    rw [add_sub_cancel, mul_div_cancel₀ _ hnIω_ne]
  calc z * Q (z, star z)
      = z * ((-Complex.I * (ω : ℂ)) * (1 + (Q (z, star z) / (-Complex.I * (ω : ℂ)) - 1))) := by
          rw [← hQ_rw]
    _ = -Complex.I * (ω : ℂ) * z * (1 + (Q (z, star z) / (-Complex.I * (ω : ℂ)) - 1)) := by ring

end SeparatrixStraightening

/-! ### Concrete positive and sharpness witnesses -/

section Witnesses

/-- **Positive witness at $\lambda = -2$**: for the constant right-hand side $H \equiv 1$, the
holomorphic Briot–Bouquet theorem produces a holomorphic solution $\chi$ of
$z \chi'(z) + 2 \chi(z) = z$ near $0$ with $\chi(0) = 0$ and $\chi'(0) = 1 / 3$. -/
theorem exists_analyticAt_briotBouquet_neg_two_const_one :
    ∃ χ : ℂ → ℂ, AnalyticAt ℂ χ 0 ∧ χ 0 = 0 ∧ deriv χ 0 = (1 / 3 : ℂ) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), z * deriv χ z + 2 * χ z = z := by
  obtain ⟨χ, hχ, hχ0, heq⟩ :=
    exists_analyticAt_briotBouquet_neg_two (analyticAt_const (v := (1 : ℂ)))
  obtain ⟨_, hd0⟩ := deriv_zero_of_briotBouquet_neg_two analyticAt_const hχ heq
  refine ⟨χ, hχ, hχ0, by simpa using hd0, ?_⟩
  filter_upwards [heq] with z hz; simpa using hz

/-- **Resonant sharpness witness at $\lambda = +1$**: the resonant Briot–Bouquet equation
$z \chi'(z) - \chi(z) = z$ admits no solution $\chi \colon \mathbb{C} \to \mathbb{C}$ analytic at
$0$, showing that the non-positive-integer eigenvalue condition in the Briot–Bouquet theorem cannot
be dropped. -/
theorem not_exists_analyticAt_briotBouquet_pos_one :
    ¬ ∃ χ : ℂ → ℂ, AnalyticAt ℂ χ 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), z * deriv χ z - χ z = z := by
  rintro ⟨χ, hχ, heq⟩
  have hd_lhs : HasDerivAt (fun z : ℂ ↦ z * deriv χ z - χ z) 0 0 :=
    (((hasDerivAt_id' (0 : ℂ)).mul hχ.deriv.differentiableAt.hasDerivAt).sub
      hχ.differentiableAt.hasDerivAt).congr_deriv (by ring)
  have heq' : (fun z : ℂ ↦ z) =ᶠ[𝓝 0] fun z : ℂ ↦ z * deriv χ z - χ z := EventuallyEq.symm heq
  exact zero_ne_one ((hd_lhs.congr_of_eventuallyEq heq').unique (hasDerivAt_id' (0 : ℂ)))

end Witnesses

end Dynamics
