module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Module

/-!
# Oscillatory Normal-Form Liouville–Green Asymptotics on Half-Lines

This module develops the oscillatory normal-form half-line Liouville–Green
(Wentzel–Kramers–Brillouin) theory for linear second-order ordinary differential equations
`W'' + κ² W = η W` over `[RCLike 𝕜]` on `[ξ₀, ∞)` (`κ > 0`, `η` continuous and Lebesgue
integrable on `[ξ₀, ∞)`), establishing variation-of-parameters amplitudes, smooth
Lyapunov–Grönwall boundedness, explicit `L¹`-tail asymptotic formulas in trigonometric,
complex-exponential, and real phase-amplitude forms, zero-amplitude unique continuation on
`[ξ₀, ∞)`, and Banach fixed-point realization of prescribed asymptotic amplitudes.

## Main declarations

* `ODE.lgOscAmpCos`, `ODE.lgOscAmpSin`: cosine and sine variation-of-parameters amplitudes for
  `W'' + κ² W = η W`, together with reconstruction and Parseval identities
  `ODE.cos_smul_lgOscAmpCos_add_sin_smul_lgOscAmpSin`,
  `ODE.neg_sin_smul_lgOscAmpCos_add_cos_smul_lgOscAmpSin`, and
  `ODE.norm_sq_lgOscAmpCos_add_lgOscAmpSin`.
* `ODE.hasDerivAt_lgOscAmpCos`, `ODE.hasDerivAt_lgOscAmpSin`,
  `ODE.lgOscAmp_norm_sq_le_exp_intervalIntegral`, `ODE.lgOscAmp_norm_sq_le_exp`,
  `ODE.integrableOn_deriv_lgOscAmpCos`, `ODE.integrableOn_deriv_lgOscAmpSin`: amplitude
  differentiation, finite-interval and uniform Lyapunov–Grönwall bounds, and Lebesgue
  integrability of amplitude derivatives on `[ξ₀, ∞)`.
* `ODE.exists_lgOsc_asymptotic`, `ODE.exists_lgOsc_complex_exp_asymptotic`,
  `ODE.exists_lgOsc_real_phase_asymptotic`: oscillatory normal-form Liouville–Green theorems with
  explicit `L¹`-tail error bounds in `[RCLike 𝕜]`, complex-exponential, and real phase-amplitude
  forms.
* `ODE.eq_zero_of_lgOsc_tendsto_zero_amplitudes`, `ODE.eq_zero_of_lgOsc_tendsto_zero`: vanishing
  theorems on `[ξ₀, ∞)` for solutions with zero asymptotic amplitudes or tending to `0` at `+∞`.
* `ODE.lgOscVolterraOp`, `ODE.contractingWith_lgOscVolterraOp`, `ODE.exists_lgOsc_realization`:
  oscillatory Volterra integral operator on `Ici ξ₁ →ᵇ 𝕜`, Banach contraction bound, and `C²`
  realization of arbitrary prescribed asymptotic amplitudes `(c₁, c₂) ∈ 𝕜²`.

## References

* Joshua Holroyd, Nalini Joshi, *On the Perturbed Second Painlevé Equation*, arXiv:2209.01523
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff NNReal Topology

namespace ODE

section PrivateHelpers

private lemma tail_integral_eq_sub_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {a x : ℝ} (hf : IntegrableOn f (Ioi a)) (hx : a ≤ x) :
    ∫ s in Ioi x, f s = (∫ s in Ioi a, f s) - ∫ s in a..x, f s := by
  have hdisj : Disjoint (Ioc a x) (Ioi x) :=
    disjoint_left.mpr fun _ hs₁ hs₂ ↦ not_lt_of_ge hs₁.2 hs₂
  have hsplit : ∫ s in Ioi a, f s = (∫ s in Ioc a x, f s) + ∫ s in Ioi x, f s := by
    rw [← Ioc_union_Ioi_eq_Ioi hx, setIntegral_union hdisj measurableSet_Ioi
      (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi hx))]
  rw [intervalIntegral.integral_of_le hx, hsplit, add_sub_cancel_left]

private lemma tendsto_tail_integral_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a : ℝ} (hf : IntegrableOn f (Ioi a)) :
    Tendsto (fun x ↦ ∫ s in Ioi x, f s) atTop (𝓝 0) := by
  have hsub : Tendsto (fun x ↦ (∫ s in Ioi a, f s) - ∫ s in a..x, f s) atTop (𝓝 0) := by
    simpa [sub_self] using (tendsto_const_nhds (x := ∫ s in Ioi a, f s)).sub
      (intervalIntegral_tendsto_integral_Ioi a hf tendsto_id)
  exact hsub.congr' (by filter_upwards [eventually_ge_atTop a] with x hx
                        exact (tail_integral_eq_sub_intervalIntegral hf hx).symm)

private lemma exists_tail_norm_integral_le {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {a ε : ℝ} (hf : IntegrableOn f (Ici a)) (hε : 0 < ε) :
    ∃ x₁ ≥ a, ∫ s in Ioi x₁, ‖f s‖ ≤ ε := by
  have hf_norm : IntegrableOn (fun s ↦ ‖f s‖) (Ioi a) :=
    (Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hf).norm
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp (tendsto_tail_integral_zero hf_norm) ε hε
  refine ⟨max a R, le_max_left a R, ?_⟩
  have hlt := hR (max a R) (le_max_right a R)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _)] at hlt
  exact hlt.le

private lemma norm_setIntegral_Ioi_le_of_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {g : ℝ → ℝ} {x : ℝ}
    (hg : IntegrableOn g (Ioi x)) (hle : ∀ s > x, ‖f s‖ ≤ g s) :
    ‖∫ s in Ioi x, f s‖ ≤ ∫ s in Ioi x, g s := by
  refine norm_integral_le_of_norm_le hg ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs; exact hle s hs

private lemma contDiff_two_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' f'' : ℝ → E} (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hf''_cont : Continuous f'') : ContDiff ℝ 2 f := by
  have hdf : deriv f = f' := funext fun x ↦ (hf x).deriv
  have hdf' : deriv f' = f'' := funext fun x ↦ (hf' x).deriv
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv, hdf]
  exact ⟨fun x ↦ (hf x).differentiableAt, by simp,
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hf' x).differentiableAt, hdf' ▸ hf''_cont⟩⟩

private lemma hasDerivAt_norm_sq_rclike {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {f' : 𝕜} {ξ : ℝ}
    (hf : HasDerivAt f f' ξ) :
    HasDerivAt (fun t ↦ ‖f t‖ ^ 2)
      (2 * (RCLike.re (f ξ) * RCLike.re f' + RCLike.im (f ξ) * RCLike.im f')) ξ := by
  have hre : HasDerivAt (fun t ↦ RCLike.re (f t)) (RCLike.re f') ξ :=
    (RCLike.reCLM : 𝕜 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt ξ hf
  have him : HasDerivAt (fun t ↦ RCLike.im (f t)) (RCLike.im f') ξ :=
    (RCLike.imCLM : 𝕜 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt ξ hf
  have hfn : (fun t ↦ ‖f t‖ ^ 2) =
      fun t ↦ RCLike.re (f t) * RCLike.re (f t) + RCLike.im (f t) * RCLike.im (f t) :=
    funext fun _ ↦ RCLike.norm_sq_eq_def
  rw [hfn]; exact ((hre.mul hre).add (him.mul him)).congr_deriv (by ring)

private lemma abs_re_im_inner_le_norm_mul {𝕜 : Type*} [RCLike 𝕜] (z w : 𝕜) :
    |RCLike.re z * RCLike.re w + RCLike.im z * RCLike.im w| ≤ ‖z‖ * ‖w‖ := by
  have heq : RCLike.re z * RCLike.re w + RCLike.im z * RCLike.im w =
      RCLike.re (starRingEnd 𝕜 z * w) := by
    simp [RCLike.mul_re, RCLike.conj_re, RCLike.conj_im]
  rw [heq]; exact (RCLike.abs_re_le_norm _).trans_eq (by rw [norm_mul, RCLike.norm_conj])

private lemma two_sided_lyapunov_bound {E₀ dE φ : ℝ → ℝ} {ξ₀ : ℝ}
    (hE_nn : ∀ ξ ≥ ξ₀, 0 ≤ E₀ ξ) (hφ_cont : ContinuousOn φ (Ici ξ₀))
    (hE_deriv : ∀ ξ ≥ ξ₀, HasDerivAt E₀ (dE ξ) ξ)
    (hdE_le : ∀ ε > 0, ∀ ξ ≥ ξ₀, |dE ξ| ≤ φ ξ * (E₀ ξ + ε)) :
    (∀ ξ ≥ ξ₀, E₀ ξ ≤ E₀ ξ₀ * Real.exp (∫ s in ξ₀..ξ, φ s)) ∧
      (∀ ξ₁ ≥ ξ₀, E₀ ξ₁ = 0 → ∀ ξ ∈ Icc ξ₀ ξ₁, E₀ ξ = 0) := by
  let φe : ℝ → ℝ := fun s ↦ φ (max s ξ₀)
  have hφe_cont : Continuous φe :=
    hφ_cont.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s ξ₀
  let Φ : ℝ → ℝ := fun ξ ↦ ∫ s in ξ₀..ξ, φe s
  have hΦ_eq : ∀ ξ ≥ ξ₀, Φ ξ = ∫ s in ξ₀..ξ, φ s := fun ξ hξ ↦
    intervalIntegral.integral_congr fun s hs ↦ by
      dsimp only [φe]; rw [uIcc_of_le hξ] at hs; rw [max_eq_left hs.1]
  have hΦ_deriv : ∀ ξ ≥ ξ₀, HasDerivWithinAt Φ (φ ξ) (Ici ξ₀) ξ := fun ξ hξ ↦ by
    have hd : HasDerivAt Φ (φe ξ) ξ :=
      intervalIntegral.integral_hasDerivAt_right (hφe_cont.intervalIntegrable ξ₀ ξ)
        hφe_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hφe_cont.continuousAt
    rw [show φ ξ = φe ξ by dsimp only [φe]; rw [max_eq_left hξ]]
    exact hd.hasDerivWithinAt
  have hΦ0 : Φ ξ₀ = 0 := intervalIntegral.integral_same
  constructor
  · intro ξ hξ
    rw [← hΦ_eq ξ hξ]
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    let ε : ℝ := η / Real.exp (Φ ξ)
    have hε : 0 < ε := div_pos hη (Real.exp_pos _)
    let g : ℝ → ℝ := fun t ↦ (E₀ t + ε) * Real.exp (-Φ t)
    have hg_d : ∀ t ∈ Ici ξ₀,
        HasDerivWithinAt g ((dE t - φ t * (E₀ t + ε)) * Real.exp (-Φ t)) (Ici ξ₀) t :=
      fun t ht ↦ (((hE_deriv t ht).add_const ε).hasDerivWithinAt.mul
        (hΦ_deriv t ht).neg.exp).congr_deriv (by simp only [Pi.neg_apply]; ring)
    have hle := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici ξ₀)
      (fun t ht ↦ (hg_d t ht).continuousWithinAt)
      (fun t ht ↦ (hg_d t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ mul_nonpos_of_nonpos_of_nonneg
        (by linarith [(abs_le.mp (hdE_le ε hε t (interior_subset ht))).2]) (Real.exp_pos _).le)
      self_mem_Ici hξ hξ
    dsimp only [g] at hle; rw [hΦ0, neg_zero, Real.exp_zero, mul_one] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (Φ ξ)).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, add_mul,
      div_mul_cancel₀ η (Real.exp_pos (Φ ξ)).ne'] at hmul
    linarith
  · intro ξ₁ hξ₁ hE₁ ξ hξ_mem
    refine le_antisymm (le_of_forall_pos_le_add fun η hη ↦ ?_) (hE_nn ξ hξ_mem.1)
    rw [zero_add]
    let ε : ℝ := η * Real.exp (Φ ξ - Φ ξ₁)
    have hε : 0 < ε := mul_pos hη (Real.exp_pos _)
    let g : ℝ → ℝ := fun t ↦ (E₀ t + ε) * Real.exp (Φ t)
    have hg_d : ∀ t ∈ Ici ξ₀,
        HasDerivWithinAt g ((dE t + φ t * (E₀ t + ε)) * Real.exp (Φ t)) (Ici ξ₀) t :=
      fun t ht ↦ (((hE_deriv t ht).add_const ε).hasDerivWithinAt.mul
        (hΦ_deriv t ht).exp).congr_deriv (by ring)
    have hle := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici ξ₀)
      (fun t ht ↦ (hg_d t ht).continuousWithinAt)
      (fun t ht ↦ (hg_d t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ mul_nonneg
        (by linarith [(abs_le.mp (hdE_le ε hε t (interior_subset ht))).1]) (Real.exp_pos _).le)
      hξ_mem.1 hξ₁ hξ_mem.2
    dsimp only [g] at hle; rw [hE₁, zero_add] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-Φ ξ)).le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
    have hrhs : ε * Real.exp (Φ ξ₁) * Real.exp (-Φ ξ) = η := by
      dsimp only [ε]; rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add,
        show Φ ξ - Φ ξ₁ + (Φ ξ₁ + -Φ ξ) = 0 by ring, Real.exp_zero, mul_one]
    linarith

private lemma tail_prim_cont_and_deriv {𝕜 : Type*} [RCLike 𝕜] {ξ₁ : ℝ} (k : ℝ → ℝ)
    (hk_cont : Continuous k) (hk_bdd : ∃ B ≥ 0, ∀ s ≥ ξ₁, |k s| ≤ B)
    {η : ℝ → 𝕜} (hη_cont : ContinuousOn η (Ici ξ₁)) (hη_int : IntegrableOn η (Ici ξ₁))
    (u : Ici ξ₁ →ᵇ 𝕜) :
    let F : ℝ → 𝕜 := fun s ↦
      k s • (η (max s ξ₁) * u ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩)
    IntegrableOn F (Ioi ξ₁) ∧ Continuous F ∧
      (∀ ξ : ℝ, HasDerivAt (fun x ↦ (∫ s in Ioi ξ₁, F s) - ∫ s in ξ₁..x, F s) (-F ξ) ξ) := by
  intro F
  have hF_cont : Continuous F :=
    hk_cont.smul ((hη_cont.comp_continuous (continuous_id.max continuous_const)
      fun s ↦ mem_Ici.mpr (le_max_right s ξ₁)).mul
      (u.continuous.comp (Continuous.subtype_mk (continuous_id.max continuous_const)
        fun s ↦ mem_Ici.mpr (le_max_right s ξ₁))))
  obtain ⟨B, _, hB⟩ := hk_bdd
  have hη_norm : IntegrableOn (fun s ↦ ‖η s‖) (Ioi ξ₁) :=
    (Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hη_int).norm
  have hF_int : IntegrableOn F (Ioi ξ₁) := by
    refine (hη_norm.const_mul (B * ‖u‖)).mono'
      (hF_cont.continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    dsimp only [F]
    rw [congrArg η (max_eq_left hs.out.le), norm_smul, norm_mul, Real.norm_eq_abs]
    calc |k s| * (‖η s‖ * ‖u ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩‖)
        ≤ B * (‖η s‖ * ‖u‖) := by gcongr; exacts [hB s hs.out.le, u.norm_coe_le_norm _]
      _ = B * ‖u‖ * ‖η s‖ := by ring
  refine ⟨hF_int, hF_cont, fun ξ ↦ ?_⟩
  simpa using (intervalIntegral.integral_hasDerivAt_right (hF_cont.intervalIntegrable ξ₁ ξ)
    hF_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hF_cont.continuousAt).const_sub _

private lemma separableTailVolterra_cont_and_bound {𝕜 : Type*} [RCLike 𝕜] {ξ₁ B₀ B : ℝ}
    {f₀ : ℝ → 𝕜} (hf₀_cont : Continuous f₀) (hf₀_bdd : ∀ x ≥ ξ₁, ‖f₀ x‖ ≤ B₀)
    {K : ℝ → ℝ → ℝ} {φ₁ ψ₁ φ₂ ψ₂ : ℝ → ℝ}
    (hφ₁ : Continuous φ₁) (hψ₁ : Continuous ψ₁) (hψ₁_bdd : ∃ M₁ ≥ 0, ∀ s ≥ ξ₁, |ψ₁ s| ≤ M₁)
    (hφ₂ : Continuous φ₂) (hψ₂ : Continuous ψ₂) (hψ₂_bdd : ∃ M₂ ≥ 0, ∀ s ≥ ξ₁, |ψ₂ s| ≤ M₂)
    (hK_eq : ∀ x ≥ ξ₁, ∀ s > x, K x s = φ₁ x * ψ₁ s + φ₂ x * ψ₂ s)
    (hB_nn : 0 ≤ B) (hK_bdd : ∀ x ≥ ξ₁, ∀ s > x, |K x s| ≤ B)
    {η : ℝ → 𝕜} (hη_cont : ContinuousOn η (Ici ξ₁)) (hη_int : IntegrableOn η (Ici ξ₁))
    (u : Ici ξ₁ →ᵇ 𝕜) :
    Continuous (fun x : Ici ξ₁ ↦ f₀ x.val +
      ∫ s in Ioi x.val, K x.val s • (η s * u ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩)) ∧
    ∀ x : Ici ξ₁,
      ‖f₀ x.val + ∫ s in Ioi x.val,
        K x.val s • (η s * u ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩)‖ ≤
        B₀ + B * ‖u‖ * ∫ s in Ioi ξ₁, ‖η s‖ := by
  have h1 := tail_prim_cont_and_deriv ψ₁ hψ₁ hψ₁_bdd hη_cont hη_int u
  have h2 := tail_prim_cont_and_deriv ψ₂ hψ₂ hψ₂_bdd hη_cont hη_int u
  let F₁ : ℝ → 𝕜 := fun s ↦ ψ₁ s • (η (max s ξ₁) * u ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩)
  let F₂ : ℝ → 𝕜 := fun s ↦ ψ₂ s • (η (max s ξ₁) * u ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩)
  constructor
  · have hfn : (fun x : Ici ξ₁ ↦ f₀ x.val +
        ∫ s in Ioi x.val, K x.val s • (η s * u ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩)) =
      fun x : Ici ξ₁ ↦ f₀ x.val +
        (φ₁ x.val • ((∫ s in Ioi ξ₁, F₁ s) - ∫ s in ξ₁..x.val, F₁ s) +
          φ₂ x.val • ((∫ s in Ioi ξ₁, F₂ s) - ∫ s in ξ₁..x.val, F₂ s)) := by
      funext x
      have hi1 : IntegrableOn (fun s ↦ φ₁ x.val • F₁ s) (Ioi x.val) :=
        (h1.1.mono_set (Ioi_subset_Ioi x.property)).smul (φ₁ x.val)
      have hi2 : IntegrableOn (fun s ↦ φ₂ x.val • F₂ s) (Ioi x.val) :=
        (h2.1.mono_set (Ioi_subset_Ioi x.property)).smul (φ₂ x.val)
      rw [← tail_integral_eq_sub_intervalIntegral h1.1 x.property,
        ← tail_integral_eq_sub_intervalIntegral h2.1 x.property, ← integral_smul, ← integral_smul,
        ← integral_add hi1 hi2]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      dsimp only [F₁, F₂]
      rw [congrArg η (max_eq_left (x.property.trans hs.out.le)), hK_eq x.val x.property s hs]
      module
    rw [hfn]
    have hc1 : Continuous fun x : ℝ ↦ (∫ s in Ioi ξ₁, F₁ s) - ∫ s in ξ₁..x, F₁ s :=
      continuous_iff_continuousAt.mpr fun x ↦ (h1.2.2 x).continuousAt
    have hc2 : Continuous fun x : ℝ ↦ (∫ s in Ioi ξ₁, F₂ s) - ∫ s in ξ₁..x, F₂ s :=
      continuous_iff_continuousAt.mpr fun x ↦ (h2.2.2 x).continuousAt
    exact (hf₀_cont.comp continuous_subtypeVal).add
      (((hφ₁.comp continuous_subtypeVal).smul (hc1.comp continuous_subtypeVal)).add
        ((hφ₂.comp continuous_subtypeVal).smul (hc2.comp continuous_subtypeVal)))
  · intro x
    have hη_norm : IntegrableOn (fun s ↦ ‖η s‖) (Ioi ξ₁) :=
      (Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hη_int).norm
    have hstep : ‖∫ s in Ioi x.val,
          K x.val s • (η s * u ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩)‖ ≤
        ∫ s in Ioi x.val, (B * ‖u‖) * ‖η s‖ :=
      norm_setIntegral_Ioi_le_of_norm_le
        ((hη_norm.mono_set (Ioi_subset_Ioi x.property)).const_mul (B * ‖u‖)) fun s hs ↦ by
          rw [norm_smul, norm_mul, Real.norm_eq_abs]
          calc |K x.val s| * (‖η s‖ * ‖u ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩‖)
              ≤ B * (‖η s‖ * ‖u‖) := by
                gcongr; exacts [hK_bdd x.val x.property s hs, u.norm_coe_le_norm _]
            _ = (B * ‖u‖) * ‖η s‖ := by ring
    refine (norm_add_le _ _).trans (add_le_add (hf₀_bdd x.val x.property) (hstep.trans ?_))
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hη_norm (.of_forall fun _ ↦ norm_nonneg _)
        (Ioi_subset_Ioi x.property).eventuallySubset) (mul_nonneg hB_nn (norm_nonneg u))

private lemma contractingWith_tailVolterra {𝕜 : Type*} [RCLike 𝕜] {ξ₁ B : ℝ} {q : ℝ≥0}
    (hq : q < 1) (hB_nn : 0 ≤ B) {f₀ : ℝ → 𝕜} {K : ℝ → ℝ → ℝ}
    (hK_cont : ∀ x ≥ ξ₁, ContinuousOn (K x) (Ioi x))
    (hK_bdd : ∀ x ≥ ξ₁, ∀ s > x, |K x s| ≤ B)
    {η : ℝ → 𝕜} (hη_cont : ContinuousOn η (Ici ξ₁)) (hη_int : IntegrableOn η (Ici ξ₁))
    (hsmall : B * ∫ s in Ioi ξ₁, ‖η s‖ ≤ q)
    (T : (Ici ξ₁ →ᵇ 𝕜) → (Ici ξ₁ →ᵇ 𝕜))
    (hT : ∀ u (x : Ici ξ₁), T u x = f₀ x.val +
      ∫ s in Ioi x.val, K x.val s • (η s * u ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩)) :
    ContractingWith q T := by
  refine ⟨hq, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [BoundedContinuousFunction.dist_le (by positivity)]
  intro x
  rw [dist_eq_norm, hT u x, hT v x]
  have hη_norm : IntegrableOn (fun s ↦ ‖η s‖) (Ioi ξ₁) :=
    (Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hη_int).norm
  have hint : ∀ w : Ici ξ₁ →ᵇ 𝕜, IntegrableOn
      (fun s ↦ K x.val s • (η s * w ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩)) (Ioi x.val) :=
    fun w ↦ by
      have hc : ContinuousOn
          (fun s ↦ K x.val s • (η s * w ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩)) (Ioi x.val) :=
        (hK_cont x.val x.property).smul ((hη_cont.mono (Ioi_subset_Ici x.property)).mul
          (w.continuous.comp (Continuous.subtype_mk (continuous_id.max continuous_const)
            fun s ↦ mem_Ici.mpr (le_max_right s ξ₁))).continuousOn)
      refine ((hη_norm.mono_set (Ioi_subset_Ioi x.property)).const_mul (B * ‖w‖)).mono'
        (hc.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [norm_smul, norm_mul, Real.norm_eq_abs]
      calc |K x.val s| * (‖η s‖ * ‖w ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩‖)
          ≤ B * (‖η s‖ * ‖w‖) := by
            gcongr; exacts [hK_bdd x.val x.property s hs.out, w.norm_coe_le_norm _]
        _ = (B * ‖w‖) * ‖η s‖ := by ring
  rw [add_sub_add_left_eq_sub, ← integral_sub (hint u) (hint v)]
  have hstep : ‖∫ s in Ioi x.val,
        (K x.val s • (η s * u ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩) -
          K x.val s • (η s * v ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩))‖ ≤
      ∫ s in Ioi x.val, (B * dist u v) * ‖η s‖ :=
    norm_setIntegral_Ioi_le_of_norm_le
      ((hη_norm.mono_set (Ioi_subset_Ioi x.property)).const_mul (B * dist u v)) fun s hs ↦ by
        rw [← smul_sub, ← mul_sub, norm_smul, norm_mul, Real.norm_eq_abs]
        have hd : ‖u ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩ -
              v ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩‖ ≤ dist u v := by
          simpa [dist_eq_norm] using
            (u - v).norm_coe_le_norm ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩
        calc |K x.val s| * (‖η s‖ *
              ‖u ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩ -
                v ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩‖)
            ≤ B * (‖η s‖ * dist u v) := by gcongr; exact hK_bdd x.val x.property s hs
          _ = (B * dist u v) * ‖η s‖ := by ring
  refine hstep.trans ?_
  rw [integral_const_mul]
  calc (B * dist u v) * ∫ s in Ioi x.val, ‖η s‖
      ≤ (B * dist u v) * ∫ s in Ioi ξ₁, ‖η s‖ :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hη_norm (.of_forall fun _ ↦ norm_nonneg _)
            (Ioi_subset_Ioi x.property).eventuallySubset) (mul_nonneg hB_nn dist_nonneg)
    _ = (B * ∫ s in Ioi ξ₁, ‖η s‖) * dist u v := by ring
    _ ≤ (q : ℝ) * dist u v := by gcongr

end PrivateHelpers

/-! ### 1. Oscillatory Normal-Form Liouville–Green Theory -/

section OscillatoryTheory

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Variation-of-parameters cosine amplitude
`a₁(ξ) = cos(κ * ξ) • W(ξ) - (κ⁻¹ * sin(κ * ξ)) • W'(ξ)` for `W'' + κ² W = η W`. -/
noncomputable def lgOscAmpCos (κ : ℝ) (W W' : ℝ → 𝕜) (ξ : ℝ) : 𝕜 :=
  Real.cos (κ * ξ) • W ξ - (κ⁻¹ * Real.sin (κ * ξ)) • W' ξ

/-- Defining equation for `ODE.lgOscAmpCos`. -/
theorem lgOscAmpCos_def (κ : ℝ) (W W' : ℝ → 𝕜) (ξ : ℝ) :
    lgOscAmpCos κ W W' ξ = Real.cos (κ * ξ) • W ξ - (κ⁻¹ * Real.sin (κ * ξ)) • W' ξ := by
  rfl

@[simp, grind =]
theorem lgOscAmpCos_apply (κ : ℝ) (W W' : ℝ → 𝕜) (ξ : ℝ) :
    lgOscAmpCos κ W W' ξ = Real.cos (κ * ξ) • W ξ - (κ⁻¹ * Real.sin (κ * ξ)) • W' ξ := by
  rfl

/-- Variation-of-parameters sine amplitude
`a₂(ξ) = sin(κ * ξ) • W(ξ) + (κ⁻¹ * cos(κ * ξ)) • W'(ξ)` for `W'' + κ² W = η W`. -/
noncomputable def lgOscAmpSin (κ : ℝ) (W W' : ℝ → 𝕜) (ξ : ℝ) : 𝕜 :=
  Real.sin (κ * ξ) • W ξ + (κ⁻¹ * Real.cos (κ * ξ)) • W' ξ

/-- Defining equation for `ODE.lgOscAmpSin`. -/
theorem lgOscAmpSin_def (κ : ℝ) (W W' : ℝ → 𝕜) (ξ : ℝ) :
    lgOscAmpSin κ W W' ξ = Real.sin (κ * ξ) • W ξ + (κ⁻¹ * Real.cos (κ * ξ)) • W' ξ := by
  rfl

@[simp, grind =]
theorem lgOscAmpSin_apply (κ : ℝ) (W W' : ℝ → 𝕜) (ξ : ℝ) :
    lgOscAmpSin κ W W' ξ = Real.sin (κ * ξ) • W ξ + (κ⁻¹ * Real.cos (κ * ξ)) • W' ξ := by
  rfl

/-- Exact reconstruction of `W(ξ)` from `ODE.lgOscAmpCos` and `ODE.lgOscAmpSin`. -/
theorem cos_smul_lgOscAmpCos_add_sin_smul_lgOscAmpSin (κ : ℝ) (W W' : ℝ → 𝕜) (ξ : ℝ) :
    Real.cos (κ * ξ) • lgOscAmpCos κ W W' ξ + Real.sin (κ * ξ) • lgOscAmpSin κ W W' ξ = W ξ := by
  simp only [lgOscAmpCos_apply, lgOscAmpSin_apply]
  match_scalars
  · linear_combination Real.cos_sq_add_sin_sq (κ * ξ)
  · ring

/-- Exact reconstruction of `W'(ξ)` from `ODE.lgOscAmpCos` and `ODE.lgOscAmpSin` when `κ ≠ 0`. -/
theorem neg_sin_smul_lgOscAmpCos_add_cos_smul_lgOscAmpSin {κ : ℝ} (hκ : κ ≠ 0)
    (W W' : ℝ → 𝕜) (ξ : ℝ) :
    (-κ * Real.sin (κ * ξ)) • lgOscAmpCos κ W W' ξ +
      (κ * Real.cos (κ * ξ)) • lgOscAmpSin κ W W' ξ = W' ξ := by
  simp only [lgOscAmpCos_apply, lgOscAmpSin_apply]
  match_scalars
  · ring
  · field_simp [hκ]; linear_combination Real.sin_sq_add_cos_sq (κ * ξ)

/-- Parseval identity for the variation-of-parameters amplitudes:
`‖a₁(ξ)‖² + ‖a₂(ξ)‖² = ‖W(ξ)‖² + κ⁻² * ‖W'(ξ)‖²`. -/
theorem norm_sq_lgOscAmpCos_add_lgOscAmpSin (κ : ℝ) (W W' : ℝ → 𝕜) (ξ : ℝ) :
    ‖lgOscAmpCos κ W W' ξ‖ ^ 2 + ‖lgOscAmpSin κ W W' ξ‖ ^ 2 =
      ‖W ξ‖ ^ 2 + κ⁻¹ ^ 2 * ‖W' ξ‖ ^ 2 := by
  simp only [RCLike.norm_sq_eq_def, lgOscAmpCos_apply, lgOscAmpSin_apply, map_sub, map_add,
    RCLike.smul_re, RCLike.smul_im]
  linear_combination
    (RCLike.re (W ξ) ^ 2 + RCLike.im (W ξ) ^ 2 +
      κ⁻¹ ^ 2 * (RCLike.re (W' ξ) ^ 2 + RCLike.im (W' ξ) ^ 2)) *
      Real.cos_sq_add_sin_sq (κ * ξ)

/-- Variation-of-parameters derivative of `ODE.lgOscAmpCos` along `W'' + κ² W = η W`. -/
theorem hasDerivAt_lgOscAmpCos {κ : ℝ} (hκ : κ ≠ 0) {W W' η : ℝ → 𝕜} {ξ : ℝ}
    (hW : HasDerivAt W (W' ξ) ξ) (hW' : HasDerivAt W' (η ξ * W ξ - (κ ^ 2) • W ξ) ξ) :
    HasDerivAt (lgOscAmpCos κ W W') (-(κ⁻¹ * Real.sin (κ * ξ)) • (η ξ * W ξ)) ξ := by
  have hlin : HasDerivAt (fun t ↦ κ * t) κ ξ := by simpa using (hasDerivAt_id ξ).const_mul κ
  refine ((((Real.hasDerivAt_cos (κ * ξ)).comp ξ hlin).smul hW).sub
    ((((Real.hasDerivAt_sin (κ * ξ)).comp ξ hlin).const_mul κ⁻¹).smul hW')).congr_deriv ?_
  dsimp only [Function.comp_apply]; match_scalars <;> field_simp [hκ] <;> ring

/-- Variation-of-parameters derivative of `ODE.lgOscAmpSin` along `W'' + κ² W = η W`. -/
theorem hasDerivAt_lgOscAmpSin {κ : ℝ} (hκ : κ ≠ 0) {W W' η : ℝ → 𝕜} {ξ : ℝ}
    (hW : HasDerivAt W (W' ξ) ξ) (hW' : HasDerivAt W' (η ξ * W ξ - (κ ^ 2) • W ξ) ξ) :
    HasDerivAt (lgOscAmpSin κ W W') ((κ⁻¹ * Real.cos (κ * ξ)) • (η ξ * W ξ)) ξ := by
  have hlin : HasDerivAt (fun t ↦ κ * t) κ ξ := by simpa using (hasDerivAt_id ξ).const_mul κ
  refine ((((Real.hasDerivAt_sin (κ * ξ)).comp ξ hlin).smul hW).add
    ((((Real.hasDerivAt_cos (κ * ξ)).comp ξ hlin).const_mul κ⁻¹).smul hW')).congr_deriv ?_
  dsimp only [Function.comp_apply]; match_scalars <;> field_simp [hκ] <;> ring

private lemma osc_lyapunov_hypotheses {κ ξ₀ : ℝ} (hκ : 0 < κ) {W W' η : ℝ → 𝕜}
    (hη_cont : ContinuousOn η (Ici ξ₀))
    (hW : ∀ ξ ≥ ξ₀, HasDerivAt W (W' ξ) ξ)
    (hW' : ∀ ξ ≥ ξ₀, HasDerivAt W' (η ξ * W ξ - (κ ^ 2) • W ξ) ξ) :
    (∀ ξ ≥ ξ₀,
      ‖lgOscAmpCos κ W W' ξ‖ ^ 2 + ‖lgOscAmpSin κ W W' ξ‖ ^ 2 ≤
        (‖lgOscAmpCos κ W W' ξ₀‖ ^ 2 + ‖lgOscAmpSin κ W W' ξ₀‖ ^ 2) *
          Real.exp (∫ s in ξ₀..ξ, 2 * κ⁻¹ * ‖η s‖)) ∧
    (∀ ξ₁ ≥ ξ₀, ‖lgOscAmpCos κ W W' ξ₁‖ ^ 2 + ‖lgOscAmpSin κ W W' ξ₁‖ ^ 2 = 0 →
      ∀ ξ ∈ Icc ξ₀ ξ₁, ‖lgOscAmpCos κ W W' ξ‖ ^ 2 + ‖lgOscAmpSin κ W W' ξ‖ ^ 2 = 0) := by
  let a₁ := lgOscAmpCos κ W W'; let a₂ := lgOscAmpSin κ W W'
  let a₁' : ℝ → 𝕜 := fun ξ ↦ -(κ⁻¹ * Real.sin (κ * ξ)) • (η ξ * W ξ)
  let a₂' : ℝ → 𝕜 := fun ξ ↦ (κ⁻¹ * Real.cos (κ * ξ)) • (η ξ * W ξ)
  let E₀ : ℝ → ℝ := fun ξ ↦ ‖a₁ ξ‖ ^ 2 + ‖a₂ ξ‖ ^ 2
  let dE : ℝ → ℝ := fun ξ ↦
    2 * (RCLike.re (a₁ ξ) * RCLike.re (a₁' ξ) + RCLike.im (a₁ ξ) * RCLike.im (a₁' ξ)) +
    2 * (RCLike.re (a₂ ξ) * RCLike.re (a₂' ξ) + RCLike.im (a₂ ξ) * RCLike.im (a₂' ξ))
  refine two_sided_lyapunov_bound (fun _ _ ↦ by positivity) (continuousOn_const.mul hη_cont.norm)
    (fun ξ hξ ↦
      (hasDerivAt_norm_sq_rclike (hasDerivAt_lgOscAmpCos hκ.ne' (hW ξ hξ) (hW' ξ hξ))).add
        (hasDerivAt_norm_sq_rclike (hasDerivAt_lgOscAmpSin hκ.ne' (hW ξ hξ) (hW' ξ hξ))))
    fun ε hε ξ _ ↦ ?_
  have hb1 := abs_re_im_inner_le_norm_mul (a₁ ξ) (a₁' ξ)
  have hb2 := abs_re_im_inner_le_norm_mul (a₂ ξ) (a₂' ξ)
  have htri : |dE ξ| ≤ 2 * (‖a₁ ξ‖ * ‖a₁' ξ‖ + ‖a₂ ξ‖ * ‖a₂' ξ‖) := by
    have h := abs_add_le
      (2 * (RCLike.re (a₁ ξ) * RCLike.re (a₁' ξ) + RCLike.im (a₁ ξ) * RCLike.im (a₁' ξ)))
      (2 * (RCLike.re (a₂ ξ) * RCLike.re (a₂' ξ) + RCLike.im (a₂ ξ) * RCLike.im (a₂' ξ)))
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    dsimp only [dE]; linarith
  have ha' : ‖a₁' ξ‖ ^ 2 + ‖a₂' ξ‖ ^ 2 = κ⁻¹ ^ 2 * ‖η ξ‖ ^ 2 * ‖W ξ‖ ^ 2 := by
    simp only [a₁', a₂', norm_smul, norm_mul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
    linear_combination κ⁻¹ ^ 2 * ‖η ξ‖ ^ 2 * ‖W ξ‖ ^ 2 * Real.sin_sq_add_cos_sq (κ * ξ)
  have hW_le : ‖W ξ‖ ^ 2 ≤ E₀ ξ := by
    dsimp only [E₀, a₁, a₂]; rw [norm_sq_lgOscAmpCos_add_lgOscAmpSin]
    linarith [mul_nonneg (sq_nonneg κ⁻¹) (sq_nonneg ‖W' ξ‖)]
  have hsq : (‖a₁ ξ‖ * ‖a₁' ξ‖ + ‖a₂ ξ‖ * ‖a₂' ξ‖) ^ 2 ≤ (κ⁻¹ * ‖η ξ‖ * E₀ ξ) ^ 2 := by
    calc (‖a₁ ξ‖ * ‖a₁' ξ‖ + ‖a₂ ξ‖ * ‖a₂' ξ‖) ^ 2
        ≤ E₀ ξ * (‖a₁' ξ‖ ^ 2 + ‖a₂' ξ‖ ^ 2) := by
          dsimp only [E₀]; nlinarith [sq_nonneg (‖a₁ ξ‖ * ‖a₂' ξ‖ - ‖a₂ ξ‖ * ‖a₁' ξ‖)]
      _ = E₀ ξ * (κ⁻¹ ^ 2 * ‖η ξ‖ ^ 2 * ‖W ξ‖ ^ 2) := by rw [ha']
      _ ≤ E₀ ξ * (κ⁻¹ ^ 2 * ‖η ξ‖ ^ 2 * E₀ ξ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW_le (by positivity))
            (by dsimp only [E₀]; positivity)
      _ = (κ⁻¹ * ‖η ξ‖ * E₀ ξ) ^ 2 := by ring
  have hnn : 0 ≤ κ⁻¹ * ‖η ξ‖ * E₀ ξ := by dsimp only [E₀]; positivity
  have hlin_le : ‖a₁ ξ‖ * ‖a₁' ξ‖ + ‖a₂ ξ‖ * ‖a₂' ξ‖ ≤ κ⁻¹ * ‖η ξ‖ * E₀ ξ := by
    nlinarith [Real.sqrt_le_sqrt hsq, Real.sqrt_sq hnn,
      Real.sqrt_sq (by positivity : 0 ≤ ‖a₁ ξ‖ * ‖a₁' ξ‖ + ‖a₂ ξ‖ * ‖a₂' ξ‖)]
  nlinarith [htri, hlin_le, mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (inv_pos.mpr hκ)) hε,
    norm_nonneg (η ξ)]

/-- **Finite-interval Lyapunov–Grönwall bound** on the oscillatory variation-of-parameters
amplitudes: for `κ > 0` and continuous `η` on `[ξ₀, ∞)`, `‖a₁(ξ)‖² + ‖a₂(ξ)‖²` is bounded on
`[ξ₀, ∞)` by `(‖a₁(ξ₀)‖² + ‖a₂(ξ₀)‖²) * exp(∫ s in ξ₀..ξ, 2 * κ⁻¹ * ‖η s‖)`. -/
theorem lgOscAmp_norm_sq_le_exp_intervalIntegral {κ ξ₀ : ℝ} (hκ : 0 < κ) {W W' η : ℝ → 𝕜}
    (hη_cont : ContinuousOn η (Ici ξ₀))
    (hW : ∀ ξ ≥ ξ₀, HasDerivAt W (W' ξ) ξ)
    (hW' : ∀ ξ ≥ ξ₀, HasDerivAt W' (η ξ * W ξ - (κ ^ 2) • W ξ) ξ)
    {ξ : ℝ} (hξ : ξ₀ ≤ ξ) :
    ‖lgOscAmpCos κ W W' ξ‖ ^ 2 + ‖lgOscAmpSin κ W W' ξ‖ ^ 2 ≤
      (‖lgOscAmpCos κ W W' ξ₀‖ ^ 2 + ‖lgOscAmpSin κ W W' ξ₀‖ ^ 2) *
        Real.exp (∫ s in ξ₀..ξ, 2 * κ⁻¹ * ‖η s‖) :=
  (osc_lyapunov_hypotheses hκ hη_cont hW hW').1 ξ hξ

/-- **Lyapunov–Grönwall bound** on the oscillatory variation-of-parameters amplitudes: for `κ > 0`
and continuous integrable `η` on `[ξ₀, ∞)`, `‖a₁(ξ)‖² + ‖a₂(ξ)‖²` is uniformly bounded on
`[ξ₀, ∞)` by `(‖a₁(ξ₀)‖² + ‖a₂(ξ₀)‖²) * exp(2 * κ⁻¹ * ∫ s in Ioi ξ₀, ‖η s‖)`. -/
theorem lgOscAmp_norm_sq_le_exp {κ ξ₀ : ℝ} (hκ : 0 < κ) {W W' η : ℝ → 𝕜}
    (hη_cont : ContinuousOn η (Ici ξ₀)) (hη_int : IntegrableOn η (Ici ξ₀))
    (hW : ∀ ξ ≥ ξ₀, HasDerivAt W (W' ξ) ξ)
    (hW' : ∀ ξ ≥ ξ₀, HasDerivAt W' (η ξ * W ξ - (κ ^ 2) • W ξ) ξ)
    {ξ : ℝ} (hξ : ξ₀ ≤ ξ) :
    ‖lgOscAmpCos κ W W' ξ‖ ^ 2 + ‖lgOscAmpSin κ W W' ξ‖ ^ 2 ≤
      (‖lgOscAmpCos κ W W' ξ₀‖ ^ 2 + ‖lgOscAmpSin κ W W' ξ₀‖ ^ 2) *
        Real.exp (2 * κ⁻¹ * ∫ s in Ioi ξ₀, ‖η s‖) := by
  have h1 := lgOscAmp_norm_sq_le_exp_intervalIntegral hκ hη_cont hW hW' hξ
  have hint_norm : IntegrableOn (fun s ↦ ‖η s‖) (Ioi ξ₀) :=
    (Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hη_int).norm
  have hle_int : ∫ s in ξ₀..ξ, 2 * κ⁻¹ * ‖η s‖ ≤ 2 * κ⁻¹ * ∫ s in Ioi ξ₀, ‖η s‖ := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hξ]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hint_norm (.of_forall fun _ ↦ norm_nonneg _)
        Ioc_subset_Ioi_self.eventuallySubset) (by positivity)
  exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle_int) (by positivity))

private lemma norm_W_le_of_lgOsc {κ ξ₀ : ℝ} (hκ : 0 < κ) {W W' η : ℝ → 𝕜}
    (hη_cont : ContinuousOn η (Ici ξ₀)) (hη_int : IntegrableOn η (Ici ξ₀))
    (hW : ∀ ξ ≥ ξ₀, HasDerivAt W (W' ξ) ξ)
    (hW' : ∀ ξ ≥ ξ₀, HasDerivAt W' (η ξ * W ξ - (κ ^ 2) • W ξ) ξ)
    {ξ : ℝ} (hξ : ξ₀ ≤ ξ) :
    ‖W ξ‖ ≤ Real.sqrt (‖lgOscAmpCos κ W W' ξ₀‖ ^ 2 + ‖lgOscAmpSin κ W W' ξ₀‖ ^ 2) *
      Real.exp (κ⁻¹ * ∫ s in Ioi ξ₀, ‖η s‖) := by
  let R := Real.sqrt (‖lgOscAmpCos κ W W' ξ₀‖ ^ 2 + ‖lgOscAmpSin κ W W' ξ₀‖ ^ 2) *
    Real.exp (κ⁻¹ * ∫ s in Ioi ξ₀, ‖η s‖)
  have hR_nn : 0 ≤ R := by positivity
  have hW_sq : ‖W ξ‖ ^ 2 ≤ R ^ 2 := by
    calc ‖W ξ‖ ^ 2 ≤ ‖lgOscAmpCos κ W W' ξ‖ ^ 2 + ‖lgOscAmpSin κ W W' ξ‖ ^ 2 := by
            rw [norm_sq_lgOscAmpCos_add_lgOscAmpSin]
            linarith [mul_nonneg (sq_nonneg κ⁻¹) (sq_nonneg ‖W' ξ‖)]
      _ ≤ (‖lgOscAmpCos κ W W' ξ₀‖ ^ 2 + ‖lgOscAmpSin κ W W' ξ₀‖ ^ 2) *
            Real.exp (2 * κ⁻¹ * ∫ s in Ioi ξ₀, ‖η s‖) :=
          lgOscAmp_norm_sq_le_exp hκ hη_cont hη_int hW hW' hξ
      _ = R ^ 2 := by
          dsimp only [R]; rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul]
          congr 2; ring
  have hsq := Real.sqrt_le_sqrt hW_sq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hR_nn] at hsq

private lemma integrableOn_weighted_lgOsc {κ ξ₀ : ℝ} (hκ : 0 < κ) (φ : ℝ → ℝ)
    (hφ_cont : Continuous φ) (hφ_le : ∀ ξ, |φ ξ| ≤ κ⁻¹) {W W' η : ℝ → 𝕜}
    (hη_cont : ContinuousOn η (Ici ξ₀)) (hη_int : IntegrableOn η (Ici ξ₀))
    (hW : ∀ ξ ≥ ξ₀, HasDerivAt W (W' ξ) ξ)
    (hW' : ∀ ξ ≥ ξ₀, HasDerivAt W' (η ξ * W ξ - (κ ^ 2) • W ξ) ξ) :
    IntegrableOn (fun ξ ↦ φ ξ • (η ξ * W ξ)) (Ici ξ₀) := by
  let M := Real.sqrt (‖lgOscAmpCos κ W W' ξ₀‖ ^ 2 + ‖lgOscAmpSin κ W W' ξ₀‖ ^ 2) *
    Real.exp (κ⁻¹ * ∫ s in Ioi ξ₀, ‖η s‖)
  have hW_cont : ContinuousOn W (Ici ξ₀) := fun ξ hξ ↦ (hW ξ hξ).continuousAt.continuousWithinAt
  refine (hη_int.norm.const_mul (κ⁻¹ * M)).mono'
    ((hφ_cont.continuousOn.smul (hη_cont.mul hW_cont)).aestronglyMeasurable measurableSet_Ici) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with ξ hξ
  rw [norm_smul, norm_mul, Real.norm_eq_abs]
  calc |φ ξ| * (‖η ξ‖ * ‖W ξ‖)
      ≤ κ⁻¹ * (‖η ξ‖ * M) := by
        gcongr; exacts [hφ_le ξ, norm_W_le_of_lgOsc hκ hη_cont hη_int hW hW' hξ]
    _ = κ⁻¹ * M * ‖η ξ‖ := by ring

/-- Lebesgue integrability of `a₁'(ξ) = -(κ⁻¹ * sin(κ * ξ)) • (η(ξ) * W(ξ))` on `[ξ₀, ∞)`. -/
theorem integrableOn_deriv_lgOscAmpCos {κ ξ₀ : ℝ} (hκ : 0 < κ) {W W' η : ℝ → 𝕜}
    (hη_cont : ContinuousOn η (Ici ξ₀)) (hη_int : IntegrableOn η (Ici ξ₀))
    (hW : ∀ ξ ≥ ξ₀, HasDerivAt W (W' ξ) ξ)
    (hW' : ∀ ξ ≥ ξ₀, HasDerivAt W' (η ξ * W ξ - (κ ^ 2) • W ξ) ξ) :
    IntegrableOn (fun ξ ↦ -(κ⁻¹ * Real.sin (κ * ξ)) • (η ξ * W ξ)) (Ici ξ₀) :=
  integrableOn_weighted_lgOsc hκ (fun ξ ↦ -(κ⁻¹ * Real.sin (κ * ξ)))
    ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg)
    (fun ξ ↦ by rw [abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hκ)]
                exact mul_le_of_le_one_right (inv_pos.mpr hκ).le (Real.abs_sin_le_one _))
    hη_cont hη_int hW hW'

/-- Lebesgue integrability of `a₂'(ξ) = (κ⁻¹ * cos(κ * ξ)) • (η(ξ) * W(ξ))` on `[ξ₀, ∞)`. -/
theorem integrableOn_deriv_lgOscAmpSin {κ ξ₀ : ℝ} (hκ : 0 < κ) {W W' η : ℝ → 𝕜}
    (hη_cont : ContinuousOn η (Ici ξ₀)) (hη_int : IntegrableOn η (Ici ξ₀))
    (hW : ∀ ξ ≥ ξ₀, HasDerivAt W (W' ξ) ξ)
    (hW' : ∀ ξ ≥ ξ₀, HasDerivAt W' (η ξ * W ξ - (κ ^ 2) • W ξ) ξ) :
    IntegrableOn (fun ξ ↦ (κ⁻¹ * Real.cos (κ * ξ)) • (η ξ * W ξ)) (Ici ξ₀) :=
  integrableOn_weighted_lgOsc hκ (fun ξ ↦ κ⁻¹ * Real.cos (κ * ξ))
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    (fun ξ ↦ by rw [abs_mul, abs_of_pos (inv_pos.mpr hκ)]
                exact mul_le_of_le_one_right (inv_pos.mpr hκ).le (Real.abs_cos_le_one _))
    hη_cont hη_int hW hW'

/-- **Oscillatory Normal-Form Liouville–Green Theorem** (`[RCLike 𝕜]`): for any solution `W` of
`W''(ξ) + κ² W(ξ) = η(ξ) W(ξ)` on `[ξ₀, ∞)` (`κ > 0`, `η` continuous and integrable on `[ξ₀, ∞)`),
the amplitudes `ODE.lgOscAmpCos` and `ODE.lgOscAmpSin` converge to limits `(c₁, c₂) ∈ 𝕜²`, `W`
satisfies the Volterra tail equation on `[ξ₀, ∞)`, and both `W` and `W'` satisfy explicit
`L¹`-tail error bounds (hence `o(1)` convergence at `+∞`). -/
theorem exists_lgOsc_asymptotic {κ ξ₀ : ℝ} (hκ : 0 < κ) {W W' η : ℝ → 𝕜}
    (hη_cont : ContinuousOn η (Ici ξ₀)) (hη_int : IntegrableOn η (Ici ξ₀))
    (hW : ∀ ξ ≥ ξ₀, HasDerivAt W (W' ξ) ξ)
    (hW' : ∀ ξ ≥ ξ₀, HasDerivAt W' (η ξ * W ξ - (κ ^ 2) • W ξ) ξ) :
    ∃ c₁ c₂ : 𝕜, ∃ C ≥ 0,
      Tendsto (lgOscAmpCos κ W W') atTop (𝓝 c₁) ∧
      Tendsto (lgOscAmpSin κ W W') atTop (𝓝 c₂) ∧
      (∀ ξ ≥ ξ₀,
        W ξ = Real.cos (κ * ξ) • c₁ + Real.sin (κ * ξ) • c₂ -
          κ⁻¹ • ∫ s in Ioi ξ, Real.sin (κ * (ξ - s)) • (η s * W s)) ∧
      (∀ ξ ≥ ξ₀,
        ‖W ξ - (Real.cos (κ * ξ) • c₁ + Real.sin (κ * ξ) • c₂)‖ ≤
          C * ∫ s in Ioi ξ, ‖η s‖) ∧
      (∀ ξ ≥ ξ₀,
        ‖W' ξ - ((-κ * Real.sin (κ * ξ)) • c₁ + (κ * Real.cos (κ * ξ)) • c₂)‖ ≤
          (κ * C) * ∫ s in Ioi ξ, ‖η s‖) ∧
      Tendsto (fun ξ ↦ W ξ - (Real.cos (κ * ξ) • c₁ + Real.sin (κ * ξ) • c₂)) atTop (𝓝 0) ∧
      Tendsto (fun ξ ↦ W' ξ - ((-κ * Real.sin (κ * ξ)) • c₁ + (κ * Real.cos (κ * ξ)) • c₂))
        atTop (𝓝 0) := by
  let a₁ := lgOscAmpCos κ W W'; let a₂ := lgOscAmpSin κ W W'
  let a₁' : ℝ → 𝕜 := fun ξ ↦ -(κ⁻¹ * Real.sin (κ * ξ)) • (η ξ * W ξ)
  let a₂' : ℝ → 𝕜 := fun ξ ↦ (κ⁻¹ * Real.cos (κ * ξ)) • (η ξ * W ξ)
  let M := Real.sqrt (‖a₁ ξ₀‖ ^ 2 + ‖a₂ ξ₀‖ ^ 2) * Real.exp (κ⁻¹ * ∫ s in Ioi ξ₀, ‖η s‖)
  have ha₁'_int : IntegrableOn a₁' (Ioi ξ₀) :=
    Iff.mp integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_deriv_lgOscAmpCos hκ hη_cont hη_int hW hW')
  have ha₂'_int : IntegrableOn a₂' (Ioi ξ₀) :=
    Iff.mp integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_deriv_lgOscAmpSin hκ hη_cont hη_int hW hW')
  have hW_cont : ContinuousOn W (Ici ξ₀) := fun ξ hξ ↦ (hW ξ hξ).continuousAt.continuousWithinAt
  have hftc_lim : ∀ (a a' : ℝ → 𝕜), IntegrableOn a' (Ioi ξ₀) → ContinuousOn a' (Ici ξ₀) →
      (∀ s ≥ ξ₀, HasDerivAt a (a' s) s) →
      let c := a ξ₀ + ∫ s in Ioi ξ₀, a' s
      (∀ ξ ≥ ξ₀, a ξ - c = -∫ s in Ioi ξ, a' s) ∧ Tendsto a atTop (𝓝 c) :=
    fun a a' hint hcont hd ↦ by
      let c := a ξ₀ + ∫ s in Ioi ξ₀, a' s
      have hsub : ∀ ξ ≥ ξ₀, a ξ - c = -∫ s in Ioi ξ, a' s := fun ξ hξ ↦ by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs ↦ hd s ((uIcc_of_le hξ ▸ hs).1))
          ((hcont.mono (by rw [uIcc_of_le hξ]; exact Icc_subset_Ici_self)).intervalIntegrable)
        rw [tail_integral_eq_sub_intervalIntegral hint hξ, hftc]; dsimp only [c]; abel
      refine ⟨hsub, ?_⟩
      have h0 : Tendsto (fun ξ ↦ a ξ - c) atTop (𝓝 0) :=
        (by simpa using (tendsto_tail_integral_zero hint).neg :
          Tendsto (fun ξ ↦ -∫ s in Ioi ξ, a' s) atTop (𝓝 0)).congr'
          (by filter_upwards [eventually_ge_atTop ξ₀] with ξ hξ; exact (hsub ξ hξ).symm)
      simpa using h0.add_const c
  obtain ⟨ha₁_sub, ha₁_lim⟩ := hftc_lim a₁ a₁' ha₁'_int
    (((continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).neg.continuousOn).smul (hη_cont.mul hW_cont))
    (fun s hs ↦ hasDerivAt_lgOscAmpCos hκ.ne' (hW s hs) (hW' s hs))
  obtain ⟨ha₂_sub, ha₂_lim⟩ := hftc_lim a₂ a₂' ha₂'_int
    (((continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).continuousOn).smul (hη_cont.mul hW_cont))
    (fun s hs ↦ hasDerivAt_lgOscAmpSin hκ.ne' (hW s hs) (hW' s hs))
  let c₁ : 𝕜 := a₁ ξ₀ + ∫ s in Ioi ξ₀, a₁' s
  let c₂ : 𝕜 := a₂ ξ₀ + ∫ s in Ioi ξ₀, a₂' s
  have hη_norm_int : IntegrableOn (fun s ↦ ‖η s‖) (Ioi ξ₀) :=
    (Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hη_int).norm
  have hvolterra : ∀ ξ ≥ ξ₀, W ξ - (Real.cos (κ * ξ) • c₁ + Real.sin (κ * ξ) • c₂) =
      -κ⁻¹ • ∫ s in Ioi ξ, Real.sin (κ * (ξ - s)) • (η s * W s) := fun ξ hξ ↦ by
    have hdiff : W ξ - (Real.cos (κ * ξ) • c₁ + Real.sin (κ * ξ) • c₂) =
        Real.cos (κ * ξ) • (a₁ ξ - c₁) + Real.sin (κ * ξ) • (a₂ ξ - c₂) := by
      conv_lhs => rw [(cos_smul_lgOscAmpCos_add_sin_smul_lgOscAmpSin κ W W' ξ).symm]
      module
    have hi1 : IntegrableOn (fun s ↦ Real.cos (κ * ξ) • a₁' s) (Ioi ξ) :=
      (ha₁'_int.mono_set (Ioi_subset_Ioi hξ)).smul (Real.cos (κ * ξ))
    have hi2 : IntegrableOn (fun s ↦ Real.sin (κ * ξ) • a₂' s) (Ioi ξ) :=
      (ha₂'_int.mono_set (Ioi_subset_Ioi hξ)).smul (Real.sin (κ * ξ))
    rw [hdiff, ha₁_sub ξ hξ, ha₂_sub ξ hξ, smul_neg, smul_neg, ← integral_smul, ← integral_smul,
      ← neg_add, ← integral_add hi1 hi2, neg_smul, ← integral_smul]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    dsimp only [a₁', a₂']; rw [mul_sub, Real.sin_sub]; module
  have hvolterra_deriv : ∀ ξ ≥ ξ₀,
      W' ξ - ((-κ * Real.sin (κ * ξ)) • c₁ + (κ * Real.cos (κ * ξ)) • c₂) =
        -∫ s in Ioi ξ, Real.cos (κ * (ξ - s)) • (η s * W s) := fun ξ hξ ↦ by
    have hdiff : W' ξ - ((-κ * Real.sin (κ * ξ)) • c₁ + (κ * Real.cos (κ * ξ)) • c₂) =
        (-κ * Real.sin (κ * ξ)) • (a₁ ξ - c₁) + (κ * Real.cos (κ * ξ)) • (a₂ ξ - c₂) := by
      conv_lhs => rw [(neg_sin_smul_lgOscAmpCos_add_cos_smul_lgOscAmpSin hκ.ne' W W' ξ).symm]
      module
    have hi1 : IntegrableOn (fun s ↦ (-κ * Real.sin (κ * ξ)) • a₁' s) (Ioi ξ) :=
      (ha₁'_int.mono_set (Ioi_subset_Ioi hξ)).smul (-κ * Real.sin (κ * ξ))
    have hi2 : IntegrableOn (fun s ↦ (κ * Real.cos (κ * ξ)) • a₂' s) (Ioi ξ) :=
      (ha₂'_int.mono_set (Ioi_subset_Ioi hξ)).smul (κ * Real.cos (κ * ξ))
    rw [hdiff, ha₁_sub ξ hξ, ha₂_sub ξ hξ, smul_neg, smul_neg, ← integral_smul, ← integral_smul,
      ← neg_add, ← integral_add hi1 hi2]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    dsimp only [a₁', a₂']; rw [mul_sub, Real.cos_sub]; match_scalars; field_simp [hκ.ne']; ring
  have hbound_W : ∀ ξ ≥ ξ₀,
      ‖W ξ - (Real.cos (κ * ξ) • c₁ + Real.sin (κ * ξ) • c₂)‖ ≤
        (κ⁻¹ * M) * ∫ s in Ioi ξ, ‖η s‖ := fun ξ hξ ↦ by
    rw [hvolterra ξ hξ, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hκ),
      mul_assoc, ← integral_const_mul]
    exact mul_le_mul_of_nonneg_left (norm_setIntegral_Ioi_le_of_norm_le
      ((hη_norm_int.mono_set (Ioi_subset_Ioi hξ)).const_mul M) fun s hs ↦ by
        rw [norm_smul, norm_mul, Real.norm_eq_abs]
        calc |Real.sin (κ * (ξ - s))| * (‖η s‖ * ‖W s‖) ≤ 1 * (‖η s‖ * M) := by
                gcongr; exacts [Real.abs_sin_le_one _,
                  norm_W_le_of_lgOsc hκ hη_cont hη_int hW hW' (hξ.trans hs.le)]
          _ = M * ‖η s‖ := by ring) (inv_pos.mpr hκ).le
  have hbound_W' : ∀ ξ ≥ ξ₀,
      ‖W' ξ - ((-κ * Real.sin (κ * ξ)) • c₁ + (κ * Real.cos (κ * ξ)) • c₂)‖ ≤
        (κ * (κ⁻¹ * M)) * ∫ s in Ioi ξ, ‖η s‖ := fun ξ hξ ↦ by
    have hkm : κ * (κ⁻¹ * M) = M := by field_simp [hκ.ne']
    rw [hvolterra_deriv ξ hξ, norm_neg, hkm, ← integral_const_mul]
    exact norm_setIntegral_Ioi_le_of_norm_le
      ((hη_norm_int.mono_set (Ioi_subset_Ioi hξ)).const_mul M) fun s hs ↦ by
        rw [norm_smul, norm_mul, Real.norm_eq_abs]
        calc |Real.cos (κ * (ξ - s))| * (‖η s‖ * ‖W s‖) ≤ 1 * (‖η s‖ * M) := by
                gcongr; exacts [Real.abs_cos_le_one _,
                  norm_W_le_of_lgOsc hκ hη_cont hη_int hW hW' (hξ.trans hs.le)]
          _ = M * ‖η s‖ := by ring
  have htail_lim := tendsto_tail_integral_zero hη_norm_int
  exact ⟨c₁, c₂, κ⁻¹ * M, by positivity, ha₁_lim, ha₂_lim,
    fun ξ hξ ↦ by have hv := hvolterra ξ hξ; rw [← sub_eq_zero] at hv ⊢; rw [← hv]; module,
    hbound_W, hbound_W',
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      (by filter_upwards [eventually_ge_atTop ξ₀] with ξ hξ; exact hbound_W ξ hξ)
      (by simpa using htail_lim.const_mul (κ⁻¹ * M)),
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      (by filter_upwards [eventually_ge_atTop ξ₀] with ξ hξ; exact hbound_W' ξ hξ)
      (by simpa using htail_lim.const_mul (κ * (κ⁻¹ * M)))⟩

/-- **Complex exponential form** of the oscillatory normal-form Liouville–Green theorem: every
complex solution `W : ℝ → ℂ` of `W'' + κ² W = η W` on `[ξ₀, ∞)` (`κ > 0`, `η` continuous and
integrable) is asymptotic to `d₊ * exp(I * κ * ξ) + d₋ * exp(-I * κ * ξ)` with explicit `L¹`-tail
bounds on both `W` and `W'`. -/
theorem exists_lgOsc_complex_exp_asymptotic {κ ξ₀ : ℝ} (hκ : 0 < κ) {W W' η : ℝ → ℂ}
    (hη_cont : ContinuousOn η (Ici ξ₀)) (hη_int : IntegrableOn η (Ici ξ₀))
    (hW : ∀ ξ ≥ ξ₀, HasDerivAt W (W' ξ) ξ)
    (hW' : ∀ ξ ≥ ξ₀, HasDerivAt W' (η ξ * W ξ - (κ ^ 2 : ℂ) * W ξ) ξ) :
    ∃ dPos dNeg : ℂ, ∃ C ≥ 0,
      (∀ ξ ≥ ξ₀,
        ‖W ξ - (dPos * Complex.exp (Complex.I * κ * ξ) +
          dNeg * Complex.exp (-Complex.I * κ * ξ))‖ ≤ C * ∫ s in Ioi ξ, ‖η s‖) ∧
      (∀ ξ ≥ ξ₀,
        ‖W' ξ - (Complex.I * κ * dPos * Complex.exp (Complex.I * κ * ξ) -
          Complex.I * κ * dNeg * Complex.exp (-Complex.I * κ * ξ))‖ ≤
          (κ * C) * ∫ s in Ioi ξ, ‖η s‖) ∧
      Tendsto (fun ξ ↦ W ξ - (dPos * Complex.exp (Complex.I * κ * ξ) +
        dNeg * Complex.exp (-Complex.I * κ * ξ))) atTop (𝓝 0) ∧
      Tendsto (fun ξ ↦ W' ξ - (Complex.I * κ * dPos * Complex.exp (Complex.I * κ * ξ) -
        Complex.I * κ * dNeg * Complex.exp (-Complex.I * κ * ξ))) atTop (𝓝 0) := by
  obtain ⟨c₁, c₂, C, hC, _, _, _, hbW, hbW', hlimW, hlimW'⟩ :=
    exists_lgOsc_asymptotic hκ hη_cont hη_int hW fun ξ hξ ↦ by
      simpa [Complex.real_smul] using hW' ξ hξ
  let dPos : ℂ := (c₁ - Complex.I * c₂) / 2; let dNeg : ℂ := (c₁ + Complex.I * c₂) / 2
  have hexp_pos : ∀ θ : ℝ,
      Complex.exp (Complex.I * θ) = Complex.cos θ + Complex.sin θ * Complex.I :=
    fun θ ↦ by simpa [mul_comm Complex.I] using Complex.exp_mul_I (θ : ℂ)
  have hexp_neg : ∀ θ : ℝ, Complex.exp (-Complex.I * θ) =
      Complex.cos θ - Complex.sin θ * Complex.I := fun θ ↦ by
    have h := Complex.exp_mul_I (-(θ : ℂ))
    simp only [Complex.cos_neg, Complex.sin_neg, neg_mul] at h
    rw [show -Complex.I * (θ : ℂ) = -((θ : ℂ) * Complex.I) by ring, h]; ring
  have heuler : ∀ ξ : ℝ, Real.cos (κ * ξ) • c₁ + Real.sin (κ * ξ) • c₂ =
      dPos * Complex.exp (Complex.I * κ * ξ) +
        dNeg * Complex.exp (-Complex.I * κ * ξ) := fun ξ ↦ by
    rw [show Complex.I * (κ : ℂ) * (ξ : ℂ) = Complex.I * ↑(κ * ξ) by push_cast; ring,
      show -Complex.I * (κ : ℂ) * (ξ : ℂ) = -Complex.I * ↑(κ * ξ) by push_cast; ring,
      hexp_pos (κ * ξ), hexp_neg (κ * ξ)]
    simp only [Complex.real_smul, Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_mul,
      dPos, dNeg]
    ring_nf; simp [Complex.I_sq]
  have heuler' : ∀ ξ : ℝ, (-κ * Real.sin (κ * ξ)) • c₁ + (κ * Real.cos (κ * ξ)) • c₂ =
      Complex.I * κ * dPos * Complex.exp (Complex.I * κ * ξ) -
        Complex.I * κ * dNeg * Complex.exp (-Complex.I * κ * ξ) := fun ξ ↦ by
    rw [show Complex.I * (κ : ℂ) * dPos * Complex.exp (Complex.I * (κ : ℂ) * (ξ : ℂ)) =
        Complex.I * (κ : ℂ) * dPos * Complex.exp (Complex.I * ↑(κ * ξ)) by congr 2; push_cast; ring,
      show Complex.I * (κ : ℂ) * dNeg * Complex.exp (-Complex.I * (κ : ℂ) * (ξ : ℂ)) =
        Complex.I * (κ : ℂ) * dNeg * Complex.exp (-Complex.I * ↑(κ * ξ)) by
          congr 2; push_cast; ring,
      hexp_pos (κ * ξ), hexp_neg (κ * ξ)]
    simp only [Complex.real_smul, Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_mul,
      Complex.ofReal_neg, dPos, dNeg]
    ring_nf; simp [Complex.I_sq]
  exact ⟨dPos, dNeg, C, hC, fun ξ hξ ↦ by simpa only [heuler ξ] using hbW ξ hξ,
    fun ξ hξ ↦ by simpa only [heuler' ξ] using hbW' ξ hξ,
    by simpa only [heuler] using hlimW, by simpa only [heuler'] using hlimW'⟩

/-- **Real phase-amplitude form** of the oscillatory normal-form Liouville–Green theorem: every
real solution `W : ℝ → ℝ` of `W'' + κ² W = η W` on `[ξ₀, ∞)` (`κ > 0`, `η` continuous and
integrable) satisfies `W(ξ) = A * sin(κ * ξ - φ₀) + o(1)` and
`W'(ξ) = κ * A * cos(κ * ξ - φ₀) + o(1)` for some `A ≥ 0` and `φ₀ ∈ ℝ` with explicit `L¹`-tail
bounds. -/
theorem exists_lgOsc_real_phase_asymptotic {κ ξ₀ : ℝ} (hκ : 0 < κ) {W W' η : ℝ → ℝ}
    (hη_cont : ContinuousOn η (Ici ξ₀)) (hη_int : IntegrableOn η (Ici ξ₀))
    (hW : ∀ ξ ≥ ξ₀, HasDerivAt W (W' ξ) ξ)
    (hW' : ∀ ξ ≥ ξ₀, HasDerivAt W' (η ξ * W ξ - κ ^ 2 * W ξ) ξ) :
    ∃ A ≥ 0, ∃ φ₀ : ℝ, ∃ C ≥ 0,
      (∀ ξ ≥ ξ₀, |W ξ - A * Real.sin (κ * ξ - φ₀)| ≤ C * ∫ s in Ioi ξ, |η s|) ∧
      (∀ ξ ≥ ξ₀, |W' ξ - κ * A * Real.cos (κ * ξ - φ₀)| ≤ (κ * C) * ∫ s in Ioi ξ, |η s|) ∧
      Tendsto (fun ξ ↦ W ξ - A * Real.sin (κ * ξ - φ₀)) atTop (𝓝 0) ∧
      Tendsto (fun ξ ↦ W' ξ - κ * A * Real.cos (κ * ξ - φ₀)) atTop (𝓝 0) := by
  obtain ⟨c₁, c₂, C, hC, _, _, _, hbW, hbW', hlimW, hlimW'⟩ :=
    exists_lgOsc_asymptotic hκ hη_cont hη_int hW hW'
  let z : ℂ := ⟨c₂, -c₁⟩
  have hc₂ : c₂ = ‖z‖ * Real.cos z.arg := (Complex.norm_mul_cos_arg z).symm
  have hc₁ : c₁ = -(‖z‖ * Real.sin z.arg) := by linarith [Complex.norm_mul_sin_arg z]
  have htrig : ∀ ξ : ℝ,
      Real.cos (κ * ξ) • c₁ + Real.sin (κ * ξ) • c₂ = ‖z‖ * Real.sin (κ * ξ - z.arg) := fun ξ ↦ by
    rw [Real.sin_sub, smul_eq_mul, smul_eq_mul, hc₁, hc₂]; ring
  have htrig' : ∀ ξ : ℝ,
      (-κ * Real.sin (κ * ξ)) • c₁ + (κ * Real.cos (κ * ξ)) • c₂ =
        κ * ‖z‖ * Real.cos (κ * ξ - z.arg) := fun ξ ↦ by
    rw [Real.cos_sub, smul_eq_mul, smul_eq_mul, hc₁, hc₂]; ring
  exact ⟨‖z‖, norm_nonneg z, z.arg, C, hC,
    fun ξ hξ ↦ by simpa only [Real.norm_eq_abs, htrig ξ] using hbW ξ hξ,
    fun ξ hξ ↦ by simpa only [Real.norm_eq_abs, htrig' ξ] using hbW' ξ hξ,
    by simpa only [htrig] using hlimW, by simpa only [htrig'] using hlimW'⟩

/-- **Zero-amplitude vanishing theorem**: if both variation-of-parameters amplitudes of a solution
of `W'' + κ² W = η W` on `[ξ₀, ∞)` converge to `0` at `+∞`, then `W(ξ) = 0` and `W'(ξ) = 0` for
every `ξ ≥ ξ₀`. -/
theorem eq_zero_of_lgOsc_tendsto_zero_amplitudes {κ ξ₀ : ℝ} (hκ : 0 < κ) {W W' η : ℝ → 𝕜}
    (hη_cont : ContinuousOn η (Ici ξ₀)) (hη_int : IntegrableOn η (Ici ξ₀))
    (hW : ∀ ξ ≥ ξ₀, HasDerivAt W (W' ξ) ξ)
    (hW' : ∀ ξ ≥ ξ₀, HasDerivAt W' (η ξ * W ξ - (κ ^ 2) • W ξ) ξ)
    (ha₁ : Tendsto (lgOscAmpCos κ W W') atTop (𝓝 0))
    (ha₂ : Tendsto (lgOscAmpSin κ W W') atTop (𝓝 0)) :
    ∀ ξ ≥ ξ₀, W ξ = 0 ∧ W' ξ = 0 := by
  obtain ⟨c₁, c₂, _, _, hc₁, hc₂, hvol, _, _, _, _⟩ :=
    exists_lgOsc_asymptotic hκ hη_cont hη_int hW hW'
  have hc₁0 : c₁ = 0 := tendsto_nhds_unique hc₁ ha₁
  have hc₂0 : c₂ = 0 := tendsto_nhds_unique hc₂ ha₂
  subst hc₁0 hc₂0
  obtain ⟨ξ₁, hξ₁_ge, htail_le⟩ :=
    exists_tail_norm_integral_le hη_int (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hκ)
  have hκ_tail : κ⁻¹ * ∫ s in Ioi ξ₁, ‖η s‖ ≤ 1 / 2 := by
    calc κ⁻¹ * ∫ s in Ioi ξ₁, ‖η s‖ ≤ κ⁻¹ * (1 / 2 * κ) := by gcongr
      _ = 1 / 2 := by field_simp [hκ.ne']
  have hbdd : BddAbove ((fun s ↦ ‖W s‖) '' Ici ξ₁) :=
    ⟨_, by
      rintro _ ⟨s, hs, rfl⟩
      exact norm_W_le_of_lgOsc hκ hη_cont hη_int hW hW' (hξ₁_ge.trans hs)⟩
  let S : ℝ := sSup ((fun s ↦ ‖W s‖) '' Ici ξ₁)
  have hS_nn : 0 ≤ S := (norm_nonneg (W ξ₁)).trans (le_csSup hbdd ⟨ξ₁, self_mem_Ici, rfl⟩)
  have hη_norm_int : IntegrableOn (fun s ↦ ‖η s‖) (Ioi ξ₀) :=
    (Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hη_int).norm
  have hS_half : S ≤ (1 / 2 : ℝ) * S := by
    refine csSup_le ⟨‖W ξ₁‖, ξ₁, self_mem_Ici, rfl⟩ ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    dsimp only
    have hv := hvol ξ (hξ₁_ge.trans hξ)
    simp only [smul_zero, add_zero, zero_sub] at hv
    have hint_le : ‖∫ s in Ioi ξ, Real.sin (κ * (ξ - s)) • (η s * W s)‖ ≤
        S * ∫ s in Ioi ξ₁, ‖η s‖ := by
      have h1 : ‖∫ s in Ioi ξ, Real.sin (κ * (ξ - s)) • (η s * W s)‖ ≤
          ∫ s in Ioi ξ, S * ‖η s‖ :=
        norm_setIntegral_Ioi_le_of_norm_le
          ((hη_norm_int.mono_set (Ioi_subset_Ioi (hξ₁_ge.trans hξ))).const_mul S) fun s hs ↦ by
            rw [norm_smul, norm_mul, Real.norm_eq_abs]
            calc |Real.sin (κ * (ξ - s))| * (‖η s‖ * ‖W s‖)
                ≤ 1 * (‖η s‖ * S) := by
                  gcongr; exacts [Real.abs_sin_le_one _, le_csSup hbdd ⟨s, hξ.trans hs.le, rfl⟩]
              _ = S * ‖η s‖ := by ring
      exact h1.trans (by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (setIntegral_mono_set (hη_norm_int.mono_set (Ioi_subset_Ioi hξ₁_ge))
            (.of_forall fun _ ↦ norm_nonneg _) (Ioi_subset_Ioi hξ).eventuallySubset) hS_nn)
    rw [hv, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hκ)]
    calc κ⁻¹ * ‖∫ s in Ioi ξ, Real.sin (κ * (ξ - s)) • (η s * W s)‖
        ≤ κ⁻¹ * (S * ∫ s in Ioi ξ₁, ‖η s‖) := by gcongr
      _ = (κ⁻¹ * ∫ s in Ioi ξ₁, ‖η s‖) * S := by ring
      _ ≤ (1 / 2 : ℝ) * S := by gcongr
  have hW_tail0 : ∀ s ≥ ξ₁, W s = 0 := fun s hs ↦
    norm_le_zero_iff.mp ((by linarith : S = 0) ▸ le_csSup hbdd ⟨s, hs, rfl⟩)
  have hW'_tail0 : ∀ s > ξ₁, W' s = 0 := fun s hs ↦ by
    have hev : W =ᶠ[𝓝 s] 0 := by filter_upwards [Ioi_mem_nhds hs] with t ht; exact hW_tail0 t ht.le
    exact tendsto_nhds_unique (hW s (hξ₁_ge.trans hs.le)).tendsto_slope_zero
      (hev.hasDerivAt_iff.mpr (hasDerivAt_const s (0 : 𝕜))).tendsto_slope_zero
  have hW'_ξ₁ : W' ξ₁ = 0 := by
    have hseq_lim : Tendsto (fun n : ℕ ↦ ξ₁ + ((n : ℝ) + 1)⁻¹) atTop (𝓝 ξ₁) := by
      simpa using (tendsto_const_nhds (x := ξ₁)).add (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    have hseq : Tendsto (fun n : ℕ ↦ ξ₁ + ((n : ℝ) + 1)⁻¹) atTop (𝓝[Ici ξ₀] ξ₁) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hseq_lim, .of_forall fun n ↦ hξ₁_ge.trans (le_add_of_nonneg_right (by positivity))⟩
    exact tendsto_nhds_unique
      (((hW' ξ₁ hξ₁_ge).continuousAt.continuousWithinAt).tendsto.comp hseq)
      ((tendsto_const_nhds (x := (0 : 𝕜))).congr fun n ↦
        (hW'_tail0 _ (lt_add_of_pos_right ξ₁ (by positivity))).symm)
  have hE₁ : ‖lgOscAmpCos κ W W' ξ₁‖ ^ 2 + ‖lgOscAmpSin κ W W' ξ₁‖ ^ 2 = 0 := by
    rw [norm_sq_lgOscAmpCos_add_lgOscAmpSin, hW_tail0 ξ₁ le_rfl, hW'_ξ₁]; simp
  have hback := (osc_lyapunov_hypotheses hκ hη_cont hW hW').2 ξ₁ hξ₁_ge hE₁
  intro ξ hξ
  rcases le_or_gt ξ ξ₁ with hle | hgt
  · have hE0 := hback ξ ⟨hξ, hle⟩
    rw [norm_sq_lgOscAmpCos_add_lgOscAmpSin] at hE0
    have h1 : ‖W ξ‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖W ξ‖, mul_nonneg (sq_nonneg κ⁻¹) (sq_nonneg ‖W' ξ‖)]
    have h2 : κ⁻¹ ^ 2 * ‖W' ξ‖ ^ 2 = 0 := by linarith
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp h1), norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 (inv_ne_zero hκ.ne'))))⟩
  · exact ⟨hW_tail0 ξ hgt.le, hW'_tail0 ξ hgt⟩

/-- **Decaying oscillatory vanishing theorem**: any solution of `W'' + κ² W = η W` on `[ξ₀, ∞)`
(`κ > 0`, `η` continuous and integrable) satisfying `W(ξ) → 0` as `ξ → +∞` vanishes identically
together with its derivative on all of `[ξ₀, ∞)`. -/
theorem eq_zero_of_lgOsc_tendsto_zero {κ ξ₀ : ℝ} (hκ : 0 < κ) {W W' η : ℝ → 𝕜}
    (hη_cont : ContinuousOn η (Ici ξ₀)) (hη_int : IntegrableOn η (Ici ξ₀))
    (hW : ∀ ξ ≥ ξ₀, HasDerivAt W (W' ξ) ξ)
    (hW' : ∀ ξ ≥ ξ₀, HasDerivAt W' (η ξ * W ξ - (κ ^ 2) • W ξ) ξ)
    (hW0 : Tendsto W atTop (𝓝 0)) :
    ∀ ξ ≥ ξ₀, W ξ = 0 ∧ W' ξ = 0 := by
  obtain ⟨c₁, c₂, _, _, ha₁, ha₂, _, _, _, hrem, _⟩ :=
    exists_lgOsc_asymptotic hκ hη_cont hη_int hW hW'
  have htrig0 : Tendsto (fun ξ ↦ Real.cos (κ * ξ) • c₁ + Real.sin (κ * ξ) • c₂) atTop (𝓝 0) := by
    have hsub := hW0.sub hrem
    simpa [sub_sub_cancel] using hsub
  have hc₁0 : c₁ = 0 := by
    have hseq : Tendsto (fun n : ℕ ↦ (2 * Real.pi * (n : ℝ)) / κ) atTop atTop := by
      simpa [mul_div_right_comm] using
        tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < 2 * Real.pi / κ)
    have h1 := htrig0.comp hseq
    have heq : ((fun ξ ↦ Real.cos (κ * ξ) • c₁ + Real.sin (κ * ξ) • c₂) ∘
        fun n : ℕ ↦ (2 * Real.pi * (n : ℝ)) / κ) = fun _ ↦ c₁ := by
      funext n; simp only [Function.comp_apply, mul_div_cancel₀ _ hκ.ne']
      rw [show 2 * Real.pi * (n : ℝ) = 0 + (n : ℝ) * (2 * Real.pi) by ring,
        Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, Real.cos_zero, Real.sin_zero,
        one_smul, zero_smul, add_zero]
    exact tendsto_nhds_unique (tendsto_const_nhds (x := c₁)) (heq ▸ h1)
  have hc₂0 : c₂ = 0 := by
    have hseq : Tendsto (fun n : ℕ ↦ (2 * Real.pi * (n : ℝ) + Real.pi / 2) / κ) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < 2 * Real.pi)).atTop_add
        (tendsto_const_nhds (x := Real.pi / 2))).atTop_mul_const (inv_pos.mpr hκ)
    have h2 := htrig0.comp hseq
    have heq : ((fun ξ ↦ Real.cos (κ * ξ) • c₁ + Real.sin (κ * ξ) • c₂) ∘
        fun n : ℕ ↦ (2 * Real.pi * (n : ℝ) + Real.pi / 2) / κ) = fun _ ↦ c₂ := by
      funext n; simp only [Function.comp_apply, mul_div_cancel₀ _ hκ.ne']
      rw [show 2 * Real.pi * (n : ℝ) + Real.pi / 2 = Real.pi / 2 + (n : ℝ) * (2 * Real.pi) by ring,
        Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, Real.cos_pi_div_two,
        Real.sin_pi_div_two, zero_smul, one_smul, zero_add]
    exact tendsto_nhds_unique (tendsto_const_nhds (x := c₂)) (heq ▸ h2)
  exact eq_zero_of_lgOsc_tendsto_zero_amplitudes hκ hη_cont hη_int hW hW'
    (hc₁0 ▸ ha₁) (hc₂0 ▸ ha₂)

/-- Oscillatory Volterra integral operator on `Ici ξ₁ →ᵇ 𝕜` realizing prescribed asymptotic
amplitudes `(c₁, c₂) ∈ 𝕜²` for `W'' + κ² W = η W`. -/
noncomputable def lgOscVolterraOp (κ ξ₁ : ℝ) (η : ℝ → 𝕜) (hη_cont : ContinuousOn η (Ici ξ₁))
    (hη_int : IntegrableOn η (Ici ξ₁)) (c₁ c₂ : 𝕜) (u : Ici ξ₁ →ᵇ 𝕜) : Ici ξ₁ →ᵇ 𝕜 :=
  have hk_bdd : ∀ x ≥ ξ₁, ∀ s > x, |-(κ⁻¹ * Real.sin (κ * (x - s)))| ≤ |κ⁻¹| := fun x _ s _ ↦ by
    rw [abs_neg, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have h := separableTailVolterra_cont_and_bound
    (ξ₁ := ξ₁) (B₀ := ‖c₁‖ + ‖c₂‖) (B := |κ⁻¹|)
    (f₀ := fun x ↦ Real.cos (κ * x) • c₁ + Real.sin (κ * x) • c₂)
    (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).smul continuous_const).add
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).smul continuous_const))
    (fun x _ ↦ (norm_add_le _ _).trans (add_le_add
      (by rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _))
      (by rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _))))
    (K := fun x s ↦ -(κ⁻¹ * Real.sin (κ * (x - s))))
    (φ₁ := fun x ↦ -(κ⁻¹ * Real.sin (κ * x))) (ψ₁ := fun s ↦ Real.cos (κ * s))
    (φ₂ := fun x ↦ κ⁻¹ * Real.cos (κ * x)) (ψ₂ := fun s ↦ Real.sin (κ * s))
    ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg)
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    ⟨1, zero_le_one, fun _ _ ↦ Real.abs_cos_le_one _⟩
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    ⟨1, zero_le_one, fun _ _ ↦ Real.abs_sin_le_one _⟩
    (fun x _ s _ ↦ by rw [mul_sub, Real.sin_sub]; ring)
    (abs_nonneg κ⁻¹) hk_bdd hη_cont hη_int u
  BoundedContinuousFunction.ofNormedAddCommGroup _ h.1 _ h.2

/-- Pointwise defining formula for `ODE.lgOscVolterraOp`. -/
theorem lgOscVolterraOp_def (κ ξ₁ : ℝ) (η : ℝ → 𝕜) (hη_cont : ContinuousOn η (Ici ξ₁))
    (hη_int : IntegrableOn η (Ici ξ₁)) (c₁ c₂ : 𝕜) (u : Ici ξ₁ →ᵇ 𝕜) (x : Ici ξ₁) :
    lgOscVolterraOp κ ξ₁ η hη_cont hη_int c₁ c₂ u x =
      Real.cos (κ * x.val) • c₁ + Real.sin (κ * x.val) • c₂ +
        ∫ s in Ioi x.val, (-(κ⁻¹ * Real.sin (κ * (x.val - s)))) •
          (η s * u ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩) := by
  unfold lgOscVolterraOp
  simp

@[simp, grind =]
theorem lgOscVolterraOp_apply (κ ξ₁ : ℝ) (η : ℝ → 𝕜) (hη_cont : ContinuousOn η (Ici ξ₁))
    (hη_int : IntegrableOn η (Ici ξ₁)) (c₁ c₂ : 𝕜) (u : Ici ξ₁ →ᵇ 𝕜) (x : Ici ξ₁) :
    lgOscVolterraOp κ ξ₁ η hη_cont hη_int c₁ c₂ u x =
      Real.cos (κ * x.val) • c₁ + Real.sin (κ * x.val) • c₂ +
        ∫ s in Ioi x.val, (-(κ⁻¹ * Real.sin (κ * (x.val - s)))) •
          (η s * u ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩) :=
  lgOscVolterraOp_def κ ξ₁ η hη_cont hη_int c₁ c₂ u x

/-- When `κ > 0` and `κ⁻¹ * ∫ s in Ioi ξ₁, ‖η s‖ ≤ 1 / 2`, `ODE.lgOscVolterraOp` is a Banach
contraction on `Ici ξ₁ →ᵇ 𝕜` with Lipschitz constant `1 / 2`. -/
theorem contractingWith_lgOscVolterraOp {κ ξ₁ : ℝ} (hκ : 0 < κ) {η : ℝ → 𝕜}
    (hη_cont : ContinuousOn η (Ici ξ₁)) (hη_int : IntegrableOn η (Ici ξ₁))
    (hsmall : κ⁻¹ * ∫ s in Ioi ξ₁, ‖η s‖ ≤ 1 / 2) (c₁ c₂ : 𝕜) :
    ContractingWith (1 / 2 : ℝ≥0) (lgOscVolterraOp κ ξ₁ η hη_cont hη_int c₁ c₂) :=
  contractingWith_tailVolterra (B := κ⁻¹) (by norm_num) (inv_pos.mpr hκ).le
    (f₀ := fun x ↦ Real.cos (κ * x) • c₁ + Real.sin (κ * x) • c₂)
    (K := fun x s ↦ -(κ⁻¹ * Real.sin (κ * (x - s))))
    (fun x _ ↦ ((continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))).neg).continuousOn)
    (fun x _ s _ ↦ by
      rw [abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hκ)]
      exact mul_le_of_le_one_right (inv_pos.mpr hκ).le (Real.abs_sin_le_one _))
    hη_cont hη_int (by simpa using hsmall) _
    (lgOscVolterraOp_apply κ ξ₁ η hη_cont hη_int c₁ c₂)

/-- **Realization of prescribed asymptotic amplitudes**: for `κ > 0`, continuous integrable
`η : ℝ → 𝕜` on `[ξ₀, ∞)`, `ξ₁ ≥ ξ₀` with `κ⁻¹ * ∫ s in Ioi ξ₁, ‖η s‖ ≤ 1 / 2`, and any
`(c₁, c₂) ∈ 𝕜²`, there exists a `C²` function `W : ℝ → 𝕜` solving
`W''(ξ) + κ² W(ξ) = η(ξ) W(ξ)` on `[ξ₁, ∞)` whose variation-of-parameters amplitudes converge to
`c₁` and `c₂` as `ξ → +∞`. -/
theorem exists_lgOsc_realization {κ ξ₀ ξ₁ : ℝ} (hκ : 0 < κ) (hξ₁ : ξ₀ ≤ ξ₁) {η : ℝ → 𝕜}
    (hη_cont : ContinuousOn η (Ici ξ₀)) (hη_int : IntegrableOn η (Ici ξ₀))
    (hsmall : κ⁻¹ * ∫ s in Ioi ξ₁, ‖η s‖ ≤ 1 / 2) (c₁ c₂ : 𝕜) :
    ∃ W : ℝ → 𝕜, ContDiff ℝ 2 W ∧
      (∀ ξ ≥ ξ₁, deriv (deriv W) ξ + (κ ^ 2) • W ξ = η ξ * W ξ) ∧
      Tendsto (lgOscAmpCos κ W (deriv W)) atTop (𝓝 c₁) ∧
      Tendsto (lgOscAmpSin κ W (deriv W)) atTop (𝓝 c₂) ∧
      Tendsto (fun ξ ↦ W ξ - (Real.cos (κ * ξ) • c₁ + Real.sin (κ * ξ) • c₂)) atTop (𝓝 0) := by
  have hη_cont₁ : ContinuousOn η (Ici ξ₁) := hη_cont.mono (Ici_subset_Ici.mpr hξ₁)
  have hη_int₁ : IntegrableOn η (Ici ξ₁) := hη_int.mono_set (Ici_subset_Ici.mpr hξ₁)
  have hcontr := contractingWith_lgOscVolterraOp hκ hη_cont₁ hη_int₁ hsmall c₁ c₂
  let u : Ici ξ₁ →ᵇ 𝕜 := ContractingWith.fixedPoint _ hcontr
  have hu_fix : lgOscVolterraOp κ ξ₁ η hη_cont₁ hη_int₁ c₁ c₂ u = u := hcontr.fixedPoint_isFixedPt
  have hIc := tail_prim_cont_and_deriv (fun s ↦ Real.cos (κ * s))
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    ⟨1, zero_le_one, fun _ _ ↦ Real.abs_cos_le_one _⟩ hη_cont₁ hη_int₁ u
  have hIs := tail_prim_cont_and_deriv (fun s ↦ Real.sin (κ * s))
    (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    ⟨1, zero_le_one, fun _ _ ↦ Real.abs_sin_le_one _⟩ hη_cont₁ hη_int₁ u
  let ηu : ℝ → 𝕜 := fun s ↦ η (max s ξ₁) * u ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩
  have hηu_cont : Continuous ηu :=
    (hη_cont₁.comp_continuous (continuous_id.max continuous_const)
      fun s ↦ mem_Ici.mpr (le_max_right s ξ₁)).mul
      (u.continuous.comp (Continuous.subtype_mk (continuous_id.max continuous_const)
        fun s ↦ mem_Ici.mpr (le_max_right s ξ₁)))
  let Ic : ℝ → 𝕜 := fun ξ ↦
    (∫ s in Ioi ξ₁, Real.cos (κ * s) • ηu s) - ∫ s in ξ₁..ξ, Real.cos (κ * s) • ηu s
  let Is : ℝ → 𝕜 := fun ξ ↦
    (∫ s in Ioi ξ₁, Real.sin (κ * s) • ηu s) - ∫ s in ξ₁..ξ, Real.sin (κ * s) • ηu s
  let W : ℝ → 𝕜 := fun ξ ↦ Real.cos (κ * ξ) • c₁ + Real.sin (κ * ξ) • c₂ -
    κ⁻¹ • (Real.sin (κ * ξ) • Ic ξ - Real.cos (κ * ξ) • Is ξ)
  let W' : ℝ → 𝕜 := fun ξ ↦ (-κ * Real.sin (κ * ξ)) • c₁ + (κ * Real.cos (κ * ξ)) • c₂ -
    (Real.cos (κ * ξ) • Ic ξ + Real.sin (κ * ξ) • Is ξ)
  let W'' : ℝ → 𝕜 := fun ξ ↦ ηu ξ - (κ ^ 2) • W ξ
  have hW_d : ∀ ξ : ℝ, HasDerivAt W (W' ξ) ξ := fun ξ ↦ by
    have hlin : HasDerivAt (fun t ↦ κ * t) κ ξ := by simpa using (hasDerivAt_id ξ).const_mul κ
    have hcos := (Real.hasDerivAt_cos (κ * ξ)).comp ξ hlin
    have hsin := (Real.hasDerivAt_sin (κ * ξ)).comp ξ hlin
    refine (((hcos.smul_const c₁).add (hsin.smul_const c₂)).sub
      (((hsin.smul (hIc.2.2 ξ)).sub (hcos.smul (hIs.2.2 ξ))).const_smul κ⁻¹)).congr_deriv ?_
    dsimp only [W', Function.comp_apply]; match_scalars <;> field_simp [hκ.ne']; ring
  have hW'_d : ∀ ξ : ℝ, HasDerivAt W' (W'' ξ) ξ := fun ξ ↦ by
    have hlin : HasDerivAt (fun t ↦ κ * t) κ ξ := by simpa using (hasDerivAt_id ξ).const_mul κ
    have hcos := (Real.hasDerivAt_cos (κ * ξ)).comp ξ hlin
    have hsin := (Real.hasDerivAt_sin (κ * ξ)).comp ξ hlin
    refine ((((hsin.const_mul (-κ)).smul_const c₁).add ((hcos.const_mul κ).smul_const c₂)).sub
      ((hcos.smul (hIc.2.2 ξ)).add (hsin.smul (hIs.2.2 ξ)))).congr_deriv ?_
    dsimp only [W'', W, Function.comp_apply]
    match_scalars <;> field_simp [hκ.ne']; nlinarith [Real.sin_sq_add_cos_sq (κ * ξ)]
  have hW_c2 : ContDiff ℝ 2 W := contDiff_two_of_hasDerivAt hW_d hW'_d
    (hηu_cont.sub (continuous_const.smul
      (continuous_iff_continuousAt.mpr fun ξ ↦ (hW_d ξ).continuousAt)))
  have hW_eq_u : ∀ (ξ : ℝ) (hξ : ξ ≥ ξ₁), W ξ = u ⟨ξ, mem_Ici.mpr hξ⟩ := fun ξ hξ ↦ by
    rw [← congrArg (fun f : Ici ξ₁ →ᵇ 𝕜 ↦ f ⟨ξ, mem_Ici.mpr hξ⟩) hu_fix, lgOscVolterraOp_apply]
    dsimp only [W, Ic, Is, ηu]
    have hi1 : IntegrableOn
        (fun s ↦ (-κ⁻¹ * Real.sin (κ * ξ)) • (Real.cos (κ * s) •
          (η (max s ξ₁) * u ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩))) (Ioi ξ) :=
      (hIc.1.mono_set (Ioi_subset_Ioi hξ)).smul (-κ⁻¹ * Real.sin (κ * ξ))
    have hi2 : IntegrableOn
        (fun s ↦ (-κ⁻¹ * Real.cos (κ * ξ)) • (Real.sin (κ * s) •
          (η (max s ξ₁) * u ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩))) (Ioi ξ) :=
      (hIs.1.mono_set (Ioi_subset_Ioi hξ)).smul (-κ⁻¹ * Real.cos (κ * ξ))
    rw [sub_eq_add_neg, ← tail_integral_eq_sub_intervalIntegral hIc.1 hξ,
      ← tail_integral_eq_sub_intervalIntegral hIs.1 hξ, ← neg_smul, smul_sub,
      smul_smul, smul_smul, ← integral_smul, ← integral_smul, ← integral_sub hi1 hi2]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [congrArg η (max_eq_left (hξ.trans hs.out.le)), mul_sub, Real.sin_sub]; module
  have hderiv_W : deriv W = W' := funext fun ξ ↦ (hW_d ξ).deriv
  have hode : ∀ ξ ≥ ξ₁, deriv (deriv W) ξ + (κ ^ 2) • W ξ = η ξ * W ξ := fun ξ hξ ↦ by
    rw [hderiv_W, (hW'_d ξ).deriv]; dsimp only [W'', ηu]
    have hu_eq : u ⟨max ξ ξ₁, mem_Ici.mpr (le_max_right ξ ξ₁)⟩ = W ξ := by
      rw [hW_eq_u ξ hξ]; congr 1; ext; exact max_eq_left hξ
    rw [hu_eq, congrArg η (max_eq_left hξ), sub_add_cancel]
  have ha₁_eq : ∀ ξ : ℝ, lgOscAmpCos κ W W' ξ = c₁ + κ⁻¹ • Is ξ := fun ξ ↦ by
    rw [lgOscAmpCos_apply]; dsimp only [W, W']
    match_scalars <;> field_simp [hκ.ne'] <;> nlinarith [Real.sin_sq_add_cos_sq (κ * ξ)]
  have ha₂_eq : ∀ ξ : ℝ, lgOscAmpSin κ W W' ξ = c₂ - κ⁻¹ • Ic ξ := fun ξ ↦ by
    rw [lgOscAmpSin_apply]; dsimp only [W, W']
    match_scalars <;> field_simp [hκ.ne'] <;> nlinarith [Real.sin_sq_add_cos_sq (κ * ξ)]
  have hIc_lim : Tendsto Ic atTop (𝓝 0) :=
    (tendsto_tail_integral_zero hIc.1).congr'
      (by filter_upwards [eventually_ge_atTop ξ₁] with ξ hξ
          exact tail_integral_eq_sub_intervalIntegral hIc.1 hξ)
  have hIs_lim : Tendsto Is atTop (𝓝 0) :=
    (tendsto_tail_integral_zero hIs.1).congr'
      (by filter_upwards [eventually_ge_atTop ξ₁] with ξ hξ
          exact tail_integral_eq_sub_intervalIntegral hIs.1 hξ)
  have hrem_lim : Tendsto (fun ξ ↦ W ξ - (Real.cos (κ * ξ) • c₁ + Real.sin (κ * ξ) • c₂))
      atTop (𝓝 0) := by
    have hrew : (fun ξ ↦ W ξ - (Real.cos (κ * ξ) • c₁ + Real.sin (κ * ξ) • c₂)) =
        fun ξ ↦ -κ⁻¹ • (Real.sin (κ * ξ) • Ic ξ - Real.cos (κ * ξ) • Is ξ) := by
      funext ξ; dsimp only [W]; module
    rw [hrew]
    have hs_le : ∀ ξ, ‖Real.sin (κ * ξ) • Ic ξ‖ ≤ ‖Ic ξ‖ := fun ξ ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
    have hs : Tendsto (fun ξ ↦ Real.sin (κ * ξ) • Ic ξ) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ norm_nonneg _) hs_le (by simpa using hIc_lim.norm)
    have hc_le : ∀ ξ, ‖Real.cos (κ * ξ) • Is ξ‖ ≤ ‖Is ξ‖ := fun ξ ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
    have hc : Tendsto (fun ξ ↦ Real.cos (κ * ξ) • Is ξ) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ norm_nonneg _) hc_le (by simpa using hIs_lim.norm)
    simpa using (hs.sub hc).const_smul (-κ⁻¹)
  exact ⟨W, hW_c2, hode,
    by
      rw [hderiv_W, funext ha₁_eq]
      simpa using (tendsto_const_nhds (x := c₁)).add (hIs_lim.const_smul κ⁻¹),
    by
      rw [hderiv_W, funext ha₂_eq]
      simpa using (tendsto_const_nhds (x := c₂)).sub (hIc_lim.const_smul κ⁻¹),
    hrem_lim⟩

end OscillatoryTheory

end ODE
