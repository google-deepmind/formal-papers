/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.FilippovSignum

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Carathéodory–Marchaud Differential Inclusions, Lyapunov UUB, and Retraction Globalization

This module extends `PaperLib.Analysis.ODE.FilippovSignum` with quantitative Lyapunov
comparison, positive invariance, and global Filippov existence for Carathéodory-plus-Marchaud
differential inclusions:

1. **Affine exponential comparison and quadratic Lyapunov ultimate boundedness**
   (`ODE.le_affine_exp_of_isAbsolutelyContinuousOn_Icc_ae_deriv_le`,
   `ODE.le_max_of_isAbsolutelyContinuousOn_Icc_ae_deriv_le`,
   `ODE.le_affine_exp_of_isAbsolutelyContinuousOn_ae_deriv_le`,
   `ODE.le_max_of_isAbsolutelyContinuousOn_ae_deriv_le`,
   `ODE.quadraticLyapunov_uub_of_isAbsolutelyContinuousOn`): finite-horizon and global comparison
   estimates for absolutely continuous functions satisfying $f'(s) \le -\mu f(s) + c$ almost
   everywhere, together with exponential decay, uniform max bounds, eventual ball entry, and
   $\limsup$ ultimate bounds for sandwiched quadratic Lyapunov functions.
2. **Closed-ball positive invariance under exterior radial non-positivity**
   (`ODE.norm_le_of_isAbsolutelyContinuousOn_ae_inner_nonpos`,
   `ODE.norm_le_of_isNonautDiffInclusionSolFrom_inner_nonpos`): exit-time positive invariance of
   closed balls $\overline{B}(0, R)$ along absolutely continuous curves and global Hilbert-space
   differential inclusion solutions when $\langle x, v \rangle \le 0$ for $\|x\| \ge R$.
3. **Global Filippov existence for Carathéodory-plus-Marchaud inclusions and retraction
   globalization** (`ODE.exists_isNonautDiffInclusionSolOn_caratheodory_marchaud`,
   `ODE.exists_isNonautDiffInclusionSolFrom_caratheodory_marchaud`,
   `ODE.exists_isNonautDiffInclusionSolFrom_of_retract_trap`, `ODE.radialRetract`,
   `ODE.continuous_radialRetract`, `ODE.norm_radialRetract_le`,
   `ODE.radialRetract_eq_self_of_le`): finite-horizon and global existence for
   $\dot{\gamma}(t) \in f(t, \gamma(t)) + K(\gamma(t))$ via Euler–Carathéodory approximation,
   Arzelà–Ascoli compactness, and Lebesgue dominated convergence, plus globalization on trapped
   continuous retracts and radial closed-ball retractions.
4. **Non-vacuity and sharpness witnesses** (`ODE.exists_quadraticLyapunov_uub_witness`,
   `ODE.exists_caratheodory_marchaud_retract_witness`, `ODE.exists_affine_exp_sharpness_witness`,
   `ODE.exists_ball_invariance_sharpness_witness`): active quadratic Lyapunov ultimate
   boundedness and superlinearly damped time-varying signum inclusion witnesses, together with
   sharpness counterexamples for $\mu > 0$ and the boundary threshold $\|x\| \ge R$.

## Main declarations

- `ODE.le_affine_exp_of_isAbsolutelyContinuousOn_Icc_ae_deriv_le`,
  `ODE.le_max_of_isAbsolutelyContinuousOn_Icc_ae_deriv_le`,
  `ODE.le_affine_exp_of_isAbsolutelyContinuousOn_ae_deriv_le`,
  `ODE.le_max_of_isAbsolutelyContinuousOn_ae_deriv_le`: AC affine exponential and max comparison.
- `ODE.quadraticLyapunov_uub_of_isAbsolutelyContinuousOn`: quadratic Lyapunov exponential,
  uniform max, eventual, and `Filter.limsup` ultimate boundedness.
- `ODE.norm_le_of_isAbsolutelyContinuousOn_ae_inner_nonpos`,
  `ODE.norm_le_of_isNonautDiffInclusionSolFrom_inner_nonpos`: closed-ball positive invariance.
- `ODE.exists_isNonautDiffInclusionSolOn_caratheodory_marchaud`,
  `ODE.exists_isNonautDiffInclusionSolFrom_caratheodory_marchaud`: finite-horizon and global
  Filippov existence for bounded Carathéodory-plus-Marchaud inclusions.
- `ODE.exists_isNonautDiffInclusionSolFrom_of_retract_trap`: retraction-based globalization.
- `ODE.radialRetract`, `ODE.radialRetract_def`, `ODE.radialRetract_eq_self_of_le`,
  `ODE.norm_radialRetract_le`, `ODE.continuous_radialRetract`, `ODE.radialRetract_eq_smul_of_le`:
  radial retraction onto closed balls.
- `ODE.exists_quadraticLyapunov_uub_witness`, `ODE.exists_caratheodory_marchaud_retract_witness`,
  `ODE.exists_affine_exp_sharpness_witness`, `ODE.exists_ball_invariance_sharpness_witness`:
  non-vacuity and sharpness witnesses.

## References

* Trivikram Satharasi, Tochukwu E. Ogri, Muzaffar Qureshi, Kyle Volle, Rushikesh Kamalapurkar,
  *Adaptive Control with Sparse Identification of Nonlinear Dynamics*, arXiv:2604.06338 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped BoundedContinuousFunction NNReal Topology InnerProductSpace

namespace ODE

/-! ## 1. Affine Exponential Comparison and Quadratic Lyapunov Ultimate Boundedness -/

section AffineComparison

/-- **Finite-horizon AC affine exponential comparison.** If `0 < μ`, `t₀ ≤ T`, `f` is absolutely
continuous on `[t₀, T]`, and `deriv f s ≤ -μ * f s + c` almost everywhere on `[t₀, T]`, then
`f T ≤ f t₀ * Real.exp (-μ * (T - t₀)) + (c / μ) * (1 - Real.exp (-μ * (T - t₀)))`. -/
theorem le_affine_exp_of_isAbsolutelyContinuousOn_Icc_ae_deriv_le {f : ℝ → ℝ} {t₀ T μ c : ℝ}
    (hμ : 0 < μ) (ht₀T : t₀ ≤ T) (hf : IsAbsolutelyContinuousOn f t₀ T)
    (hderiv : ∀ᵐ s ∂(volume.restrict (Set.Icc t₀ T)), deriv f s ≤ -μ * f s + c) :
    f T ≤ f t₀ * Real.exp (-μ * (T - t₀)) + (c / μ) * (1 - Real.exp (-μ * (T - t₀))) := by
  obtain ⟨v, hv, hrep⟩ := hf
  let g : ℝ → ℝ := fun s ↦ f s - c / μ
  have hg : IsAbsolutelyContinuousOn g t₀ T :=
    ⟨v, hv, fun t ht ↦ by dsimp only [g]; rw [hrep t ht]; ring⟩
  have hg_deriv : ∀ᵐ s ∂(volume.restrict (Set.Icc t₀ T)), deriv g s ≤ -μ * g s := by
    filter_upwards [IsAbsolutelyContinuousOn.ae_hasDerivAt ht₀T hv hrep, hderiv] with s hds hle
    have hdg : HasDerivAt g (v s) s := by simpa only [g, sub_zero] using hds.sub_const (c / μ)
    rw [hdg.deriv, ← hds.deriv]
    have hmul : -μ * g s = -μ * f s + c := by dsimp only [g]; field_simp [hμ.ne']; ring
    linarith
  have hle := le_mul_exp_of_isAbsolutelyContinuousOn_Icc_ae_deriv_le ht₀T hg hg_deriv
  dsimp only [g] at hle
  have hid : (f t₀ - c / μ) * Real.exp (-μ * (T - t₀)) + c / μ =
      f t₀ * Real.exp (-μ * (T - t₀)) + (c / μ) * (1 - Real.exp (-μ * (T - t₀))) := by ring
  linarith

/-- **Finite-horizon AC affine maximum comparison.** Under the hypotheses of
`ODE.le_affine_exp_of_isAbsolutelyContinuousOn_Icc_ae_deriv_le`,
`f T ≤ max (f t₀) (c / μ)`. -/
theorem le_max_of_isAbsolutelyContinuousOn_Icc_ae_deriv_le {f : ℝ → ℝ} {t₀ T μ c : ℝ}
    (hμ : 0 < μ) (ht₀T : t₀ ≤ T) (hf : IsAbsolutelyContinuousOn f t₀ T)
    (hderiv : ∀ᵐ s ∂(volume.restrict (Set.Icc t₀ T)), deriv f s ≤ -μ * f s + c) :
    f T ≤ max (f t₀) (c / μ) := by
  have haff := le_affine_exp_of_isAbsolutelyContinuousOn_Icc_ae_deriv_le hμ ht₀T hf hderiv
  set e : ℝ := Real.exp (-μ * (T - t₀))
  have he0 : 0 ≤ e := Real.exp_nonneg _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr ht₀T])
  have h1 : f t₀ * e ≤ max (f t₀) (c / μ) * e := mul_le_mul_of_nonneg_right (le_max_left _ _) he0
  have h2 : (c / μ) * (1 - e) ≤ max (f t₀) (c / μ) * (1 - e) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr he1)
  have hid : max (f t₀) (c / μ) * e + max (f t₀) (c / μ) * (1 - e) = max (f t₀) (c / μ) := by ring
  linarith

/-- **Global AC affine exponential comparison.** If `0 < μ`, `f` is absolutely continuous on every
`[t₀, T]` (`T > t₀`), and `deriv f s ≤ -μ * f s + c` almost everywhere on `[t₀, T]`, then for all
`t ≥ t₀`, `f t ≤ f t₀ * Real.exp (-μ * (t - t₀)) + (c / μ) * (1 - Real.exp (-μ * (t - t₀)))`. -/
theorem le_affine_exp_of_isAbsolutelyContinuousOn_ae_deriv_le {f : ℝ → ℝ} {t₀ μ c : ℝ}
    (hμ : 0 < μ)
    (hf : ∀ T > t₀, IsAbsolutelyContinuousOn f t₀ T)
    (hderiv : ∀ T > t₀, ∀ᵐ s ∂(volume.restrict (Set.Icc t₀ T)), deriv f s ≤ -μ * f s + c) :
    ∀ t ≥ t₀,
      f t ≤ f t₀ * Real.exp (-μ * (t - t₀)) + (c / μ) * (1 - Real.exp (-μ * (t - t₀))) := by
  intro t ht
  rcases ht.eq_or_lt with rfl | hlt
  · simp
  · exact le_affine_exp_of_isAbsolutelyContinuousOn_Icc_ae_deriv_le hμ ht (hf t hlt) (hderiv t hlt)

/-- **Global AC affine maximum comparison.** Under the hypotheses of
`ODE.le_affine_exp_of_isAbsolutelyContinuousOn_ae_deriv_le`, `f t ≤ max (f t₀) (c / μ)` for all
`t ≥ t₀`. -/
theorem le_max_of_isAbsolutelyContinuousOn_ae_deriv_le {f : ℝ → ℝ} {t₀ μ c : ℝ}
    (hμ : 0 < μ)
    (hf : ∀ T > t₀, IsAbsolutelyContinuousOn f t₀ T)
    (hderiv : ∀ T > t₀, ∀ᵐ s ∂(volume.restrict (Set.Icc t₀ T)), deriv f s ≤ -μ * f s + c) :
    ∀ t ≥ t₀, f t ≤ max (f t₀) (c / μ) := by
  intro t ht
  rcases ht.eq_or_lt with rfl | hlt
  · exact le_max_left _ _
  · exact le_max_of_isAbsolutelyContinuousOn_Icc_ae_deriv_le hμ ht (hf t hlt) (hderiv t hlt)

/-- **Quadratic Lyapunov ultimate boundedness (UUB).** If `V` is locally AC on `[t₀, ∞)`,
sandwiched by `m₁ * ‖z t‖ ^ 2 ≤ V t ≤ m₂ * ‖z t‖ ^ 2` (`0 < m₁`, `0 < m₂`), and satisfies
`deriv V s ≤ -α * ‖z s‖ ^ 2 + ι` (`0 < α`, `0 ≤ ι`) a.e. on `[t₀, T]` for every `T > t₀`, then
`‖z t‖ ^ 2` satisfies the affine exponential decay bound, the uniform maximum bound
`(m₂ / m₁) * max (‖z t₀‖ ^ 2) (ι / α)`, eventual entry into every open ball of radius
`√((m₂ / m₁) * (ι / α)) + ε`, and `Filter.limsup (fun t ↦ ‖z t‖) atTop ≤ √((m₂ / m₁) * (ι / α))`.
-/
theorem quadraticLyapunov_uub_of_isAbsolutelyContinuousOn {E : Type*} [NormedAddCommGroup E]
    {z : ℝ → E} {V : ℝ → ℝ} {t₀ m₁ m₂ α ι : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hα : 0 < α) (hι : 0 ≤ ι)
    (hV_ac : ∀ T > t₀, IsAbsolutelyContinuousOn V t₀ T)
    (hV_sandwich : ∀ t ≥ t₀, m₁ * ‖z t‖ ^ 2 ≤ V t ∧ V t ≤ m₂ * ‖z t‖ ^ 2)
    (hV_deriv : ∀ T > t₀, ∀ᵐ s ∂(volume.restrict (Set.Icc t₀ T)),
      deriv V s ≤ -α * ‖z s‖ ^ 2 + ι) :
    (∀ t ≥ t₀,
      ‖z t‖ ^ 2 ≤ (m₂ / m₁) * ‖z t₀‖ ^ 2 * Real.exp (-(α / m₂) * (t - t₀)) +
        (m₂ / m₁) * (ι / α) * (1 - Real.exp (-(α / m₂) * (t - t₀)))) ∧
    (∀ t ≥ t₀, ‖z t‖ ^ 2 ≤ (m₂ / m₁) * max (‖z t₀‖ ^ 2) (ι / α)) ∧
    (∀ ε > 0, ∀ᶠ t in atTop, ‖z t‖ < Real.sqrt ((m₂ / m₁) * (ι / α)) + ε) ∧
    Filter.limsup (fun t ↦ ‖z t‖) atTop ≤ Real.sqrt ((m₂ / m₁) * (ι / α)) := by
  have hμ : 0 < α / m₂ := div_pos hα hm₂
  have hV_aff : ∀ T > t₀, ∀ᵐ s ∂(volume.restrict (Set.Icc t₀ T)),
      deriv V s ≤ -(α / m₂) * V s + ι := by
    intro T hT
    filter_upwards [hV_deriv T hT, ae_restrict_mem measurableSet_Icc] with s hs_deriv hs_mem
    have hs_up : V s ≤ m₂ * ‖z s‖ ^ 2 := (hV_sandwich s hs_mem.1).2
    have hneg : -α * ‖z s‖ ^ 2 ≤ -(α / m₂) * V s := by
      rw [neg_mul, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ hm₂]
      nlinarith
    linarith
  have hV_exp := le_affine_exp_of_isAbsolutelyContinuousOn_ae_deriv_le hμ hV_ac hV_aff
  let B : ℝ → ℝ := fun t ↦ (m₂ / m₁) * ‖z t₀‖ ^ 2 * Real.exp (-(α / m₂) * (t - t₀)) +
    (m₂ / m₁) * (ι / α) * (1 - Real.exp (-(α / m₂) * (t - t₀)))
  have hexp : ∀ t ≥ t₀, ‖z t‖ ^ 2 ≤ B t := by
    intro t ht
    set e : ℝ := Real.exp (-(α / m₂) * (t - t₀))
    have he0 : 0 ≤ e := Real.exp_nonneg _
    have hVt : V t ≤ V t₀ * e + ι / (α / m₂) * (1 - e) := hV_exp t ht
    have hlow : m₁ * ‖z t‖ ^ 2 ≤ V t := (hV_sandwich t ht).1
    have hinit : V t₀ ≤ m₂ * ‖z t₀‖ ^ 2 := (hV_sandwich t₀ le_rfl).2
    have h1 : V t₀ * e ≤ m₂ * ‖z t₀‖ ^ 2 * e := mul_le_mul_of_nonneg_right hinit he0
    have hdiv_eq : ι / (α / m₂) = m₂ * (ι / α) := by field_simp [hα.ne', hm₂.ne']
    have h2 : ι / (α / m₂) * (1 - e) = m₂ * (ι / α) * (1 - e) := by rw [hdiv_eq]
    have hV_le : V t ≤ m₂ * ‖z t₀‖ ^ 2 * e + m₂ * (ι / α) * (1 - e) := by linarith
    have hdiv_le : V t / m₁ ≤ B t := by
      have hsub : V t / m₁ ≤ (m₂ * ‖z t₀‖ ^ 2 * e + m₂ * (ι / α) * (1 - e)) / m₁ :=
        div_le_div_of_nonneg_right hV_le hm₁.le
      have hid : (m₂ * ‖z t₀‖ ^ 2 * e + m₂ * (ι / α) * (1 - e)) / m₁ = B t := by
        dsimp only [B, e]; ring
      linarith
    exact ((le_div_iff₀' hm₁).mpr hlow).trans hdiv_le
  have hmax : ∀ t ≥ t₀, ‖z t‖ ^ 2 ≤ (m₂ / m₁) * max (‖z t₀‖ ^ 2) (ι / α) := by
    intro t ht
    set e : ℝ := Real.exp (-(α / m₂) * (t - t₀))
    have he0 : 0 ≤ e := Real.exp_nonneg _
    have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr ht])
    have h1 : ‖z t₀‖ ^ 2 * e ≤ max (‖z t₀‖ ^ 2) (ι / α) * e :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) he0
    have h2 : (ι / α) * (1 - e) ≤ max (‖z t₀‖ ^ 2) (ι / α) * (1 - e) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr he1)
    have hid1 : B t = (m₂ / m₁) * (‖z t₀‖ ^ 2 * e + (ι / α) * (1 - e)) := by
      dsimp only [B, e]; ring
    have hid2 : (m₂ / m₁) * (max (‖z t₀‖ ^ 2) (ι / α) * e + max (‖z t₀‖ ^ 2) (ι / α) * (1 - e)) =
        (m₂ / m₁) * max (‖z t₀‖ ^ 2) (ι / α) := by ring
    have hm21 : 0 ≤ m₂ / m₁ := div_nonneg hm₂.le hm₁.le
    exact (hexp t ht).trans
      (by rw [hid1, ← hid2]; exact mul_le_mul_of_nonneg_left (by linarith) hm21)
  have hult : ∀ ε > 0, ∀ᶠ t in atTop, ‖z t‖ < Real.sqrt ((m₂ / m₁) * (ι / α)) + ε := by
    intro ε hε
    set R : ℝ := Real.sqrt ((m₂ / m₁) * (ι / α))
    have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
    have hR_sq : R ^ 2 = (m₂ / m₁) * (ι / α) :=
      Real.sq_sqrt (mul_nonneg (div_nonneg hm₂.le hm₁.le) (div_nonneg hι hα.le))
    have he_lim : Tendsto (fun t : ℝ ↦ Real.exp (-(α / m₂) * (t - t₀))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_atTop_add_const_right atTop (-t₀) tendsto_id).const_mul_atTop_of_neg
          (neg_lt_zero.mpr hμ))
    have hB_lim : Tendsto B atTop (𝓝 ((m₂ / m₁) * (ι / α))) := by
      have hlim := ((tendsto_const_nhds (x := (m₂ / m₁) * ‖z t₀‖ ^ 2)).mul he_lim).add
        ((tendsto_const_nhds (x := (m₂ / m₁) * (ι / α))).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub he_lim))
      simpa only [B, mul_zero, sub_zero, mul_one, zero_add] using hlim
    have hsq_lt : (m₂ / m₁) * (ι / α) < (R + ε) ^ 2 := by rw [← hR_sq]; nlinarith
    filter_upwards [eventually_ge_atTop t₀, hB_lim.eventually (gt_mem_nhds hsq_lt)] with t ht hBt
    have hzt_sq : ‖z t‖ ^ 2 < (R + ε) ^ 2 := (hexp t ht).trans_lt hBt
    by_contra! hge
    have hge_sq : (R + ε) ^ 2 ≤ ‖z t‖ ^ 2 := by nlinarith
    linarith
  refine ⟨hexp, hmax, hult, ?_⟩
  set R : ℝ := Real.sqrt ((m₂ / m₁) * (ι / α))
  let S : Set ℝ := {a : ℝ | ∀ᶠ t in atTop, ‖z t‖ ≤ a}
  have hS_ne : S.Nonempty := ⟨Real.sqrt ((m₂ / m₁) * max (‖z t₀‖ ^ 2) (ι / α)),
    (eventually_ge_atTop t₀).mono fun t ht ↦ Real.le_sqrt_of_sq_le (hmax t ht)⟩
  have hS_bdd : BddBelow S := ⟨0, fun a ha ↦ by
    obtain ⟨t, _, hta⟩ := ((eventually_ge_atTop t₀).and ha).exists
    exact (norm_nonneg (z t)).trans hta⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hmem : R + ε ∈ S := (hult ε hε).mono fun _ ht ↦ ht.le
  exact csInf_le hS_bdd hmem

end AffineComparison

/-! ## 2. Closed-Ball Positive Invariance under Exterior Radial Non-Positivity -/

section BallInvariance

/-- **Finite-horizon AC closed-ball positive invariance.** On a real Hilbert space `H`, if `γ` is
absolutely continuous on `[t₀, T]` (`t₀ ≤ T`), `‖γ t₀‖ ≤ R` (`0 ≤ R`), and
`⟪γ s, deriv γ s⟫ ≤ 0` almost everywhere on `[t₀, T]` whenever `R ≤ ‖γ s‖` and `γ` is differentiable
at `s`, then `‖γ t‖ ≤ R` for all `t ∈ [t₀, T]`. -/
theorem norm_le_of_isAbsolutelyContinuousOn_ae_inner_nonpos {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {γ : ℝ → H} {t₀ T R : ℝ} (ht₀T : t₀ ≤ T) (hγ : IsAbsolutelyContinuousOn γ t₀ T)
    (hR : 0 ≤ R) (hγ₀ : ‖γ t₀‖ ≤ R)
    (hinner : ∀ᵐ s ∂(volume.restrict (Set.Icc t₀ T)),
      R ≤ ‖γ s‖ → HasDerivAt γ (deriv γ s) s → inner ℝ (γ s) (deriv γ s) ≤ 0) :
    ∀ t ∈ Set.Icc t₀ T, ‖γ t‖ ≤ R := by
  intro t₁ ht₁
  by_contra! hgt
  obtain ⟨v, hv, hrep⟩ := hγ
  have hγ_cont : ContinuousOn γ (Set.Icc t₀ T) :=
    IsAbsolutelyContinuousOn.continuousOn ht₀T ⟨v, hv, hrep⟩
  let S : Set ℝ := Set.Icc t₀ t₁ ∩ (fun s ↦ ‖γ s‖) ⁻¹' Set.Iic R
  have hS_ne : S.Nonempty := ⟨t₀, ⟨le_rfl, ht₁.1⟩, hγ₀⟩
  have hS_bdd : BddAbove S := ⟨t₁, fun _ hs ↦ hs.1.2⟩
  have hS_closed : IsClosed S :=
    (hγ_cont.mono (Set.Icc_subset_Icc_right ht₁.2)).norm.preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  set τ : ℝ := sSup S
  have hτ_mem : τ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hτ_ne : τ ≠ t₁ := fun heq ↦ by linarith [show ‖γ τ‖ ≤ R from hτ_mem.2, heq ▸ hgt]
  have hτt₁ : τ < t₁ := hτ_mem.1.2.lt_of_ne hτ_ne
  have hsub_τt₁ : Set.Icc τ t₁ ⊆ Set.Icc t₀ T :=
    Set.Icc_subset_Icc hτ_mem.1.1 ht₁.2
  have hcont_τt₁ : ContinuousOn γ (Set.Icc τ t₁) := hγ_cont.mono hsub_τt₁
  have hge_R : ∀ s ∈ Set.Icc τ t₁, R ≤ ‖γ s‖ := by
    let F : Set ℝ := Set.Icc τ t₁ ∩ (fun s ↦ ‖γ s‖) ⁻¹' Set.Ici R
    have hF_closed : IsClosed F :=
      hcont_τt₁.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hIoo_sub : Set.Ioo τ t₁ ⊆ F := fun s hs ↦ by
      refine ⟨Set.Ioo_subset_Icc_self hs, ?_⟩
      change R ≤ ‖γ s‖
      by_contra! hlt
      exact absurd (le_csSup hS_bdd ⟨⟨hτ_mem.1.1.trans hs.1.le, hs.2.le⟩, hlt.le⟩)
        (not_le_of_gt hs.1)
    have hIcc_sub : Set.Icc τ t₁ ⊆ F := by
      rw [← closure_Ioo hτt₁.ne]
      exact closure_minimal hIoo_sub hF_closed
    exact fun s hs ↦ (hIcc_sub hs).2
  have hv_τt₁ : IntervalIntegrable v volume τ t₁ :=
    hv.mono_set (by rw [uIcc_of_le hτt₁.le, uIcc_of_le ht₀T]; exact hsub_τt₁)
  have hrep_τt₁ : ∀ t ∈ Set.Icc τ t₁, γ t = γ τ + ∫ s in τ..t, v s := fun t ht ↦ by
    have h1 : IntervalIntegrable v volume t₀ τ := hv.mono_set (by
      rw [uIcc_of_le hτ_mem.1.1, uIcc_of_le ht₀T]
      exact Set.Icc_subset_Icc_right (hτ_mem.1.2.trans ht₁.2))
    have h2 : IntervalIntegrable v volume τ t := hv.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le ht₀T]
      exact Set.Icc_subset_Icc hτ_mem.1.1 (ht.2.trans ht₁.2))
    rw [hrep t (hsub_τt₁ ht), hrep τ ⟨hτ_mem.1.1, hτ_mem.1.2.trans ht₁.2⟩, add_assoc,
      intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hsq_eq := (norm_sq_sub_eq_intervalIntegral hτt₁.le hv_τt₁ hrep_τt₁).2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_τt₁
  have hv_int_τt₁ : IntegrableOn v (Set.Icc τ t₁) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hτt₁.le).mp hv_τt₁
  have hmeas_inner : AEStronglyMeasurable (fun s ↦ inner ℝ (γ s) (v s))
      (volume.restrict (Set.Icc τ t₁)) :=
    (continuous_fst.inner continuous_snd).comp_aestronglyMeasurable
      ((hcont_τt₁.aestronglyMeasurable measurableSet_Icc).prodMk hv_int_τt₁.aestronglyMeasurable)
  have hint_inner : IntervalIntegrable (fun s ↦ inner ℝ (γ s) (v s)) volume τ t₁ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hτt₁.le]
    refine (hv_int_τt₁.norm.const_mul (max M 0)).mono' hmeas_inner ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm (γ s) (v s)).trans
      (mul_le_mul_of_nonneg_right ((hM s hs).trans (le_max_left M 0)) (norm_nonneg (v s)))
  have hae_nonpos : ∀ᵐ s ∂(volume.restrict (Set.Icc τ t₁)), inner ℝ (γ s) (v s) ≤ 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_τt₁
      (IsAbsolutelyContinuousOn.ae_hasDerivAt ht₀T hv hrep),
      ae_restrict_of_ae_restrict_of_subset hsub_τt₁ hinner,
      ae_restrict_mem measurableSet_Icc] with s hds hle hs_mem
    rw [← hds.deriv]
    exact hle (hge_R s hs_mem) (hds.deriv ▸ hds)
  have hint_le : ∫ s in τ..t₁, inner ℝ (γ s) (v s) ≤ 0 := by
    rw [← intervalIntegral.integral_zero (a := τ) (b := t₁)]
    exact intervalIntegral.integral_mono_ae_restrict hτt₁.le hint_inner
      intervalIntegrable_const hae_nonpos
  have hnorm_sq_le : ‖γ t₁‖ ^ 2 ≤ ‖γ τ‖ ^ 2 := by linarith
  have hτ_sq : ‖γ τ‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (γ τ), show ‖γ τ‖ ≤ R from hτ_mem.2]
  have ht₁_sq : R ^ 2 < ‖γ t₁‖ ^ 2 := by nlinarith
  linarith

/-- **Global closed-ball positive invariance for non-autonomous differential inclusions.**
On a real Hilbert space `H`, if `γ` is a global forward solution from `t₀` of
$\dot{\gamma}(t) \in F(t, \gamma(t))$, `‖γ t₀‖ ≤ R` (`0 ≤ R`), and `⟪x, v⟫ ≤ 0` whenever
`t ≥ t₀`, `R ≤ ‖x‖`, and `v ∈ F t x`, then `‖γ t‖ ≤ R` for all `t ≥ t₀`. -/
theorem norm_le_of_isNonautDiffInclusionSolFrom_inner_nonpos {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : ℝ → H → Set H} {t₀ R : ℝ} {γ : ℝ → H}
    (hR : 0 ≤ R) (hsol : IsNonautDiffInclusionSolFrom F t₀ γ) (hγ₀ : ‖γ t₀‖ ≤ R)
    (hinner : ∀ t ≥ t₀, ∀ x, R ≤ ‖x‖ → ∀ v ∈ F t x, inner ℝ x v ≤ 0) :
    ∀ t ≥ t₀, ‖γ t‖ ≤ R := by
  intro t ht
  rcases ht.eq_or_lt with rfl | hlt
  · exact hγ₀
  · have hae : ∀ᵐ s ∂(volume.restrict (Set.Icc t₀ t)),
        R ≤ ‖γ s‖ → HasDerivAt γ (deriv γ s) s → inner ℝ (γ s) (deriv γ s) ≤ 0 := by
      filter_upwards [(hsol.2 t hlt).ae_hasDerivAt_mem hlt.le,
        ae_restrict_mem measurableSet_Icc] with s ⟨_, hmem⟩ hs_mem hnorm _
      exact hinner s hs_mem.1 (γ s) hnorm (deriv γ s) hmem
    exact norm_le_of_isAbsolutelyContinuousOn_ae_inner_nonpos hlt.le
      (hsol.2 t hlt).isAbsolutelyContinuousOn hR hγ₀ hae t (right_mem_Icc.mpr hlt.le)

end BallInvariance

/-! ## 3. Carathéodory–Marchaud Filippov Existence and Retraction Globalization -/

section CaratheodoryMarchaudExistence

private noncomputable def eulerIdx (a b : ℝ) (n : ℕ) (s : ℝ) : ℕ :=
  min n ⌊((n : ℝ) + 1) * (s - a) / (b - a)⌋₊

private lemma measurable_eulerIdx (a b : ℝ) (n : ℕ) : Measurable (eulerIdx a b n) :=
  measurable_const.min
    (((measurable_const.mul (measurable_id.sub measurable_const)).div_const (b - a)).nat_floor)

private lemma eulerIdx_le (a b : ℝ) (n : ℕ) (s : ℝ) : eulerIdx a b n s ≤ n := min_le_left _ _

private lemma eulerIdx_eq_of_mem_Ico {a b : ℝ} (hab : a < b) (n k : ℕ) (hk : k ≤ n) {s : ℝ}
    (hs1 : a + (k : ℝ) * ((b - a) / ((n : ℝ) + 1)) ≤ s)
    (hs2 : s < a + ((k + 1 : ℕ) : ℝ) * ((b - a) / ((n : ℝ) + 1))) :
    eulerIdx a b n s = k := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set u : ℝ := ((n : ℝ) + 1) * (s - a) / (b - a)
  have hu1 : (k : ℝ) ≤ u := by
    rw [le_div_iff₀ hba]
    have hcancel : ((n : ℝ) + 1) * ((k : ℝ) * ((b - a) / ((n : ℝ) + 1))) = (k : ℝ) * (b - a) := by
      field_simp [hn1.ne']
    nlinarith [mul_le_mul_of_nonneg_left (sub_nonneg.mpr hs1) hn1.le]
  have hu2 : u < (k : ℝ) + 1 := by
    rw [div_lt_iff₀ hba]
    have hsub : s - a < ((k : ℝ) + 1) * ((b - a) / ((n : ℝ) + 1)) := by push_cast at hs2; linarith
    have hcancel : ((n : ℝ) + 1) * (((k : ℝ) + 1) * ((b - a) / ((n : ℝ) + 1))) =
        ((k : ℝ) + 1) * (b - a) := by field_simp [hn1.ne']
    linarith [mul_lt_mul_of_pos_left hsub hn1]
  have hfl : ⌊u⌋₊ = k := (Nat.floor_eq_iff (Nat.cast_nonneg k |>.trans hu1)).mpr ⟨hu1, hu2⟩
  simp only [eulerIdx, u] at hfl ⊢; rw [hfl, min_eq_right hk]

private lemma dist_eulerGrid_le {a b : ℝ} (hab : a < b) (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc a b) :
    dist s (a + (eulerIdx a b n s : ℝ) * ((b - a) / ((n : ℝ) + 1))) ≤
      (b - a) / ((n : ℝ) + 1) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set h : ℝ := (b - a) / ((n : ℝ) + 1)
  have hh : 0 < h := div_pos hba hn1
  set u : ℝ := ((n : ℝ) + 1) * (s - a) / (b - a)
  have hu0 : 0 ≤ u := div_nonneg (mul_nonneg hn1.le (sub_nonneg.mpr hs.1)) hba.le
  have hu_le : u ≤ (n : ℝ) + 1 := by rw [div_le_iff₀ hba]; nlinarith [hs.2]
  have hidx_le : (eulerIdx a b n s : ℝ) ≤ u :=
    le_trans (by exact_mod_cast min_le_right n ⌊u⌋₊) (Nat.floor_le hu0)
  have hu_sub : u - (eulerIdx a b n s : ℝ) ≤ 1 := by
    dsimp only [eulerIdx]
    by_cases hfl : ⌊u⌋₊ ≤ n
    · rw [min_eq_right hfl]; linarith [Nat.lt_floor_add_one u]
    · rw [min_eq_left (le_of_not_ge hfl)]; linarith
  have hs_eq : s - a = u * h := by dsimp only [u, h]; field_simp [hba.ne', hn1.ne']
  rw [Real.dist_eq, show s - (a + (eulerIdx a b n s : ℝ) * h) = (u - eulerIdx a b n s) * h by
    linarith, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hidx_le) hh.le)]
  exact (mul_le_mul_of_nonneg_right hu_sub hh.le).trans (by rw [one_mul])

private lemma eulerGrid_mem_Icc {a b : ℝ} (hab : a < b) {n k : ℕ} (hk : k ≤ n + 1) :
    a + (k : ℝ) * ((b - a) / ((n : ℝ) + 1)) ∈ Set.Icc a b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hh : 0 < (b - a) / ((n : ℝ) + 1) := div_pos hba (by positivity)
  have hmul : (k : ℝ) * ((b - a) / ((n : ℝ) + 1)) ≤ b - a := by
    calc (k : ℝ) * ((b - a) / ((n : ℝ) + 1))
        ≤ ((n : ℝ) + 1) * ((b - a) / ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh.le
      _ = b - a := by field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
  exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg k) hh.le], by linarith⟩

private lemma exists_subseq_tendstoUniformlyOn_Icc_of_lipschitz
    {E : Type*} [NormedAddCommGroup E] {a b : ℝ} {M : ℝ≥0} {K : Set E}
    (hK : IsCompact K) {γn : ℕ → ℝ → E}
    (hmem : ∀ n, ∀ t ∈ Set.Icc a b, γn n t ∈ K)
    (hlip : ∀ n, LipschitzOnWith M (γn n) (Set.Icc a b)) :
    ∃ (φ : ℕ → ℕ) (γ : ℝ → E), StrictMono φ ∧ LipschitzOnWith M γ (Set.Icc a b) ∧
      TendstoUniformlyOn (fun k ↦ γn (φ k)) γ atTop (Set.Icc a b) := by
  classical
  let f : ℕ → (Set.Icc a b) →ᵇ E := fun n ↦ BoundedContinuousFunction.mkOfCompact
    ⟨fun t ↦ γn n t.val,
        (hlip n).continuousOn.comp_continuous continuous_subtypeVal fun t ↦ t.property⟩
  have heq : Equicontinuous (fun (p : Set.range f) (t : Set.Icc a b) ↦ p.val t) := by
    intro t; rw [Metric.equicontinuousAt_iff]; intro ε hε
    refine ⟨ε / ((M : ℝ) + 1), by positivity, fun s hst ⟨_, n, rfl⟩ ↦ ?_⟩
    have h1 := (lipschitzOnWith_iff_dist_le_mul.mp (hlip n)) t.val t.property s.val s.property
    have hpos : 0 < (M : ℝ) + 1 := by positivity
    rw [dist_comm] at hst
    exact h1.trans_lt <| (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg).trans_lt <|
      (mul_lt_mul_of_pos_left hst hpos).trans_eq (by field_simp [hpos.ne'])
  have hcomp : IsCompact (closure (Set.range f)) :=
    BoundedContinuousFunction.arzela_ascoli K hK (Set.range f)
      (by rintro _ t ⟨n, rfl⟩; exact hmem n t.val t.property) heq
  obtain ⟨f_lim, _, φ, hφ, hlim⟩ := hcomp.tendsto_subseq fun n ↦ subset_closure ⟨n, rfl⟩
  let γ : ℝ → E := fun t ↦ if ht : t ∈ Set.Icc a b then f_lim ⟨t, ht⟩ else 0
  have hunif : TendstoUniformlyOn (fun k ↦ γn (φ k)) γ atTop (Set.Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
    refine eventually_atTop.mpr ⟨N, fun k hk t ht ↦ ?_⟩
    have hdist : dist (f (φ k) ⟨t, ht⟩) (f_lim ⟨t, ht⟩) < ε :=
      (BoundedContinuousFunction.dist_coe_le_dist ⟨t, ht⟩).trans_lt (hN k hk)
    rw [dist_comm] at hdist
    simpa only [γ, dite_eq_left ht, f, BoundedContinuousFunction.mkOfCompact_apply,
      ContinuousMap.coe_mk] using hdist
  have hγ_lip : LipschitzOnWith M γ (Set.Icc a b) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro s hs t ht
    exact le_of_tendsto ((hunif.tendsto_at hs).dist (hunif.tendsto_at ht))
      (Eventually.of_forall fun k ↦ (lipschitzOnWith_iff_dist_le_mul.mp (hlip (φ k))) s hs t ht)
  exact ⟨φ, γ, hφ, hγ_lip, hunif⟩

private lemma exists_right_step_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : ℝ → E} {t b c ε : ℝ} {w : E}
    (htb : t < b) (hc : 0 < c) (hε : 0 < ε) (hd : HasDerivAt ψ w t) :
    ∃ h : ℝ, 0 < h ∧ h < b - t ∧ h < c ∧ dist (h⁻¹ • (ψ (t + h) - ψ t)) w < ε := by
  have h1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Set.Ioo 0 (b - t) := Ioo_mem_nhdsGT (sub_pos.mpr htb)
  have h2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Set.Ioo 0 c := Ioo_mem_nhdsGT hc
  have h3 : ∀ᶠ h in 𝓝[>] (0 : ℝ), dist (h⁻¹ • (ψ (t + h) - ψ t)) w < ε :=
    (HasDerivAt.tendsto_slope_zero_right hd).eventually (Metric.ball_mem_nhds w hε)
      |>.mono fun _ hh ↦ Metric.mem_ball.mp hh
  obtain ⟨h, hh1, hh2, hh3⟩ := (h1.and (h2.and h3)).exists
  exact ⟨h, hh1.1, hh1.2, hh2.2, hh3⟩

private lemma residual_mem_marchaud_of_caratheodory_limit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : ℝ → E → E) {K : E → Set E} (hK : IsMarchaudMap K)
    {a b M Mf : ℝ} (hab : a < b) (hM0 : 0 ≤ M) {Mnn : ℝ≥0} (hMnn : (Mnn : ℝ) = M)
    (hf_cont : ∀ t : ℝ, Continuous (f t))
    (hf_bdd : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), ∀ x : E, ‖f t x‖ ≤ Mf)
    {γ : ℝ → E} {γn z_pw w_pw : ℕ → ℝ → E} {hstep : ℕ → ℝ} {φ : ℕ → ℕ}
    (hfγ_int : IntervalIntegrable (fun s ↦ f s (γ s)) volume a b)
    (hfz_meas : ∀ n, AEStronglyMeasurable (fun s ↦ f s (z_pw n s)) (volume.restrict (Set.Icc a b)))
    (hw_int : ∀ n, IntervalIntegrable (w_pw n) volume a b)
    (hγn_diff : ∀ n s₁ s₂, s₁ ∈ Set.Icc a b → s₂ ∈ Set.Icc a b → s₁ ≤ s₂ →
      γn n s₂ - γn n s₁ = (∫ s in s₁..s₂, f s (z_pw n s)) + ∫ s in s₁..s₂, w_pw n s)
    (hw_mem : ∀ n s, w_pw n s ∈ K (z_pw n s))
    (hgrid : ∀ n, ∀ s ∈ Set.Icc a b, dist (z_pw n s) (γn n s) ≤ M * hstep n)
    (hstep_lim : Tendsto (fun k ↦ hstep (φ k)) atTop (𝓝 0))
    (hunif : TendstoUniformlyOn (fun k ↦ γn (φ k)) γ atTop (Set.Icc a b))
    (hγ_lip : LipschitzOnWith Mnn γ (Set.Icc a b))
    {t : ℝ} {vt x₀ : E} (htmem : t ∈ Set.Icc a b) (htb : t ≠ b)
    (hdψ : HasDerivAt (fun u ↦ γ u - x₀ - ∫ s in a..u, f s (γ s)) (vt - f t (γ t)) t) :
    vt - f t (γ t) ∈ K (γ t) := by
  let ψ : ℝ → E := fun u ↦ γ u - x₀ - ∫ s in a..u, f s (γ s)
  rw [(hK.isClosed_apply (γ t)).mem_iff_infDist_zero (hK.nonempty (γ t))]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) Metric.infDist_nonneg
  rw [zero_add]
  obtain ⟨δ, hδ, hK_uhc⟩ := hK.exists_delta_subset_thickening (γ t) (half_pos hε)
  obtain ⟨h, hh_pos, hhb, hhδ, hh_slope⟩ := exists_right_step_of_hasDerivAt
    (htmem.2.lt_of_ne htb) (show 0 < (δ / 3) / (M + 1) by positivity) (half_pos hε) hdψ
  have hth_mem : t + h ∈ Set.Icc a b := ⟨by linarith [htmem.1], by linarith⟩
  have hsub_th : Set.uIcc t (t + h) ⊆ Set.uIcc a b := by
    rw [uIcc_of_le (by linarith : t ≤ t + h), uIcc_of_le hab.le]
    exact Set.Icc_subset_Icc htmem.1 hth_mem.2
  have hsub_at : Set.uIcc a t ⊆ Set.uIcc a b := by
    rw [uIcc_of_le htmem.1, uIcc_of_le hab.le]; exact Set.Icc_subset_Icc_right htmem.2
  have hψ_diff : ψ (t + h) - ψ t = (γ (t + h) - γ t) - ∫ s in t..(t + h), f s (γ s) := by
    have hf_adj := intervalIntegral.integral_add_adjacent_intervals
      (hfγ_int.mono_set hsub_at) (hfγ_int.mono_set hsub_th)
    dsimp only [ψ]; rw [← hf_adj]; abel
  have hw_avg_eq : ∀ k, h⁻¹ • (∫ s in t..(t + h), w_pw (φ k) s) =
      h⁻¹ • ((γn (φ k) (t + h) - γn (φ k) t) - ∫ s in t..(t + h), f s (z_pw (φ k) s)) :=
    fun k ↦ by congr 1; rw [hγn_diff (φ k) t (t + h) htmem hth_mem (by linarith)]; abel
  have hMh_lim : Tendsto (fun k ↦ M * hstep (φ k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hstep_lim.const_mul M
  have hfz_lim : Tendsto (fun k ↦ ∫ s in t..(t + h), f s (z_pw (φ k) s)) atTop
      (𝓝 (∫ s in t..(t + h), f s (γ s))) := by
    have hsub_Ioc : Set.Ioc t (t + h) ⊆ Set.Icc a b :=
      Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc htmem.1 hth_mem.2)
    have heq_int : (fun k ↦ ∫ s in t..(t + h), f s (z_pw (φ k) s)) =
        fun k ↦ ∫ s in Set.Ioc t (t + h), f s (z_pw (φ k) s) :=
      funext fun k ↦ intervalIntegral.integral_of_le (by linarith : t ≤ t + h)
    rw [heq_int, intervalIntegral.integral_of_le (by linarith : t ≤ t + h)]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ Mf)
      (fun k ↦ (hfz_meas (φ k)).mono_measure (Measure.restrict_mono hsub_Ioc le_rfl))
      (integrableOn_const (C := Mf) (hs := measure_Ioc_lt_top.ne)) (fun k ↦ ?_) ?_
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Ioc hf_bdd] with s hs
      exact hs (z_pw (φ k) s)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsI : s ∈ Set.Icc a b := hsub_Ioc hs
      have hz_lim : Tendsto (fun k ↦ z_pw (φ k) s) atTop (𝓝 (γ s)) := by
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
          (by simpa only [add_zero] using hMh_lim.add (tendsto_iff_dist_tendsto_zero.mp
            (hunif.tendsto_at hsI)))
        exact (dist_triangle (z_pw (φ k) s) (γn (φ k) s) (γ s)).trans
          (add_le_add (hgrid (φ k) s hsI) le_rfl)
      exact (hf_cont s).continuousAt.tendsto.comp hz_lim
  have hw_lim : Tendsto (fun k ↦ h⁻¹ • (∫ s in t..(t + h), w_pw (φ k) s)) atTop
      (𝓝 (h⁻¹ • (ψ (t + h) - ψ t))) := by
    simp_rw [hw_avg_eq, hψ_diff]
    exact ((((hunif.tendsto_at hth_mem).sub (hunif.tendsto_at htmem)).sub hfz_lim).const_smul h⁻¹)
  have hmem_clos : h⁻¹ • (ψ (t + h) - ψ t) ∈ closure (Metric.thickening (ε / 2) (K (γ t))) := by
    refine isClosed_closure.mem_of_tendsto hw_lim ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (δ / 3) (by positivity),
      hMh_lim.eventually (gt_mem_nhds (by positivity : 0 < δ / 3))] with k hk_u hk_h
    have hvol_ne0 : volume (Set.Ioc t (t + h)) ≠ 0 := by
      rw [Real.volume_Ioc, add_sub_cancel_left]; exact (ENNReal.ofReal_pos.mpr hh_pos).ne'
    have hvol_top : volume (Set.Ioc t (t + h)) ≠ ⊤ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    have hw_thick : ∀ᵐ s ∂(volume.restrict (Set.Ioc t (t + h))),
        w_pw (φ k) s ∈ Metric.thickening (ε / 2) (K (γ t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hsmem
      have hsI : s ∈ Set.Icc a b := ⟨htmem.1.trans hsmem.1.le, hsmem.2.trans hth_mem.2⟩
      have hst : dist s t ≤ h := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsmem.1.le)]; linarith [hsmem.2]
      have hdist_γ : dist (γ s) (γ t) < δ / 3 := by
        have h1 := (lipschitzOnWith_iff_dist_le_mul.mp hγ_lip) s hsI t htmem
        rw [hMnn] at h1
        have hpos : 0 < M + 1 := by positivity
        have h2 : M * h < δ / 3 :=
          (mul_le_mul_of_nonneg_right (by linarith) hh_pos.le).trans_lt <|
            (mul_lt_mul_of_pos_left hhδ hpos).trans_eq (by field_simp [hpos.ne'])
        exact h1.trans_lt ((mul_le_mul_of_nonneg_left hst hM0).trans_lt h2)
      have hdist_u : dist (γn (φ k) s) (γ s) < δ / 3 := by rw [dist_comm]; exact hk_u s hsI
      have hdist_tot : dist (z_pw (φ k) s) (γ t) < δ := by
        linarith [dist_triangle (z_pw (φ k) s) (γn (φ k) s) (γ t),
          dist_triangle (γn (φ k) s) (γ s) (γ t), hgrid (φ k) s hsI]
      exact hK_uhc _ hdist_tot (hw_mem (φ k) s)
    have havg := ((hK.convex (γ t)).thickening (ε / 2)).set_average_mem_closure
      hvol_ne0 hvol_top hw_thick ((hw_int (φ k)).mono_set hsub_th).1
    have havg_eq : ⨍ s in Set.Ioc t (t + h), w_pw (φ k) s ∂volume =
        h⁻¹ • ∫ s in t..(t + h), w_pw (φ k) s := by
      rw [setAverage_eq, Real.volume_real_Ioc_of_le (by linarith : t ≤ t + h),
        add_sub_cancel_left, intervalIntegral.integral_of_le (by linarith : t ≤ t + h)]
    rwa [← havg_eq]
  have hinf1 : Metric.infDist (h⁻¹ • (ψ (t + h) - ψ t)) (K (γ t)) ≤ ε / 2 := by
    rw [Metric.infDist]
    exact ENNReal.toReal_le_of_le_ofReal (half_pos hε).le <| Metric.mem_cthickening_iff.mp <|
      closure_minimal (Metric.thickening_subset_cthickening _ _) Metric.isClosed_cthickening
        hmem_clos
  have hinf2 : Metric.infDist (vt - f t (γ t)) (K (γ t)) ≤
      Metric.infDist (h⁻¹ • (ψ (t + h) - ψ t)) (K (γ t)) +
        dist (vt - f t (γ t)) (h⁻¹ • (ψ (t + h) - ψ t)) :=
    Metric.infDist_le_infDist_add_dist
  rw [dist_comm] at hinf2
  linarith

/-- **Finite-horizon Filippov existence for bounded Carathéodory-plus-Marchaud inclusions.**
On any finite-dimensional real normed space `E`, given `a < b`, a Carathéodory vector field
`f : ℝ → E → E` essentially bounded by `Mf ≥ 0` on `[a, b]`, a uniformly bounded Marchaud map
`K : E → Set E`, and an initial state `x₀ : E`, there exists a solution `γ` on `[a, b]` with
`γ a = x₀` of $\dot{\gamma}(t) \in f(t, \gamma(t)) + K(\gamma(t))$. -/
theorem exists_isNonautDiffInclusionSolOn_caratheodory_marchaud
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E → E} {K : E → Set E} (hK : IsMarchaudMap K)
    {R : ℝ} (hR : 0 ≤ R) (hK_bdd : ∀ x : E, ∀ w ∈ K x, ‖w‖ ≤ R)
    {a b : ℝ} (hab : a < b)
    (hf_meas : ∀ x : E, AEStronglyMeasurable (fun t ↦ f t x) (volume.restrict (Set.Icc a b)))
    (hf_cont : ∀ t : ℝ, Continuous (f t))
    {Mf : ℝ} (hMf : 0 ≤ Mf)
    (hf_bdd : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), ∀ x : E, ‖f t x‖ ≤ Mf)
    (x₀ : E) :
    ∃ γ : ℝ → E, γ a = x₀ ∧
      IsNonautDiffInclusionSolOn (fun t x ↦ {y | ∃ w ∈ K x, y = f t x + w}) a b γ := by
  classical
  have hba : 0 < b - a := sub_pos.mpr hab
  let sel : E → E := fun x ↦ (hK.nonempty x).choose
  have hsel_mem : ∀ x, sel x ∈ K x := fun x ↦ (hK.nonempty x).choose_spec
  have hsel_norm : ∀ x, ‖sel x‖ ≤ R := fun x ↦ hK_bdd x (sel x) (hsel_mem x)
  let hstep (n : ℕ) : ℝ := (b - a) / ((n : ℝ) + 1)
  have hh_pos (n : ℕ) : 0 < hstep n := div_pos hba (by positivity)
  let tGrid (n k : ℕ) : ℝ := a + (k : ℝ) * hstep n
  let z (n : ℕ) : ℕ → E := Nat.rec x₀ fun k zk ↦
    zk + (∫ s in (tGrid n k)..(tGrid n (k + 1)), f s zk) + hstep n • sel zk
  let M : ℝ := Mf + R
  have hM0 : 0 ≤ M := by positivity
  let Mnn : ℝ≥0 := ⟨M, hM0⟩
  let z_pw (n : ℕ) (s : ℝ) : E := z n (eulerIdx a b n s)
  let w_pw (n : ℕ) (s : ℝ) : E := sel (z_pw n s)
  let vn (n : ℕ) (s : ℝ) : E := f s (z_pw n s) + w_pw n s
  have hfz_meas (n : ℕ) : AEStronglyMeasurable (fun s ↦ f s (z_pw n s))
      (volume.restrict (Set.Icc a b)) := by
    have hsum : (fun s ↦ f s (z_pw n s)) = fun s ↦ ∑ k ∈ Finset.range (n + 1),
        (eulerIdx a b n ⁻¹' {k}).indicator (fun t ↦ f t (z n k)) s := by
      ext s
      have hk_mem : eulerIdx a b n s ∈ Finset.range (n + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (eulerIdx_le a b n s))
      symm
      refine (Finset.sum_eq_single_of_mem (eulerIdx a b n s) hk_mem fun k _ hk_ne ↦
        Set.indicator_of_notMem (f := fun t ↦ f t (z n k)) fun hmem ↦
          hk_ne ((Set.mem_preimage.trans Set.mem_singleton_iff).mp hmem).symm).trans ?_
      exact Set.indicator_of_mem (f := fun t ↦ f t (z n (eulerIdx a b n s)))
        (rfl : s ∈ eulerIdx a b n ⁻¹' {eulerIdx a b n s})
    rw [hsum]
    exact Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      (hf_meas (z n k)).indicator ((measurable_eulerIdx a b n) (MeasurableSet.singleton k))
  have hfz_int (n : ℕ) : IntervalIntegrable (fun s ↦ f s (z_pw n s)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr <|
      (integrableOn_const (C := Mf) (hs := measure_Icc_lt_top.ne)).mono'
        (hfz_meas n) (hf_bdd.mono fun s hs ↦ hs (z_pw n s))
  have hw_int (n : ℕ) : IntervalIntegrable (w_pw n) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr <|
      (integrableOn_const (C := R) (hs := measure_Icc_lt_top.ne)).mono'
        (((StronglyMeasurable.of_discrete (f := fun k ↦ sel (z n k))).comp_measurable
          (measurable_eulerIdx a b n)).aestronglyMeasurable)
        (Eventually.of_forall fun s ↦ hsel_norm _)
  have hvn_int (n : ℕ) : IntervalIntegrable (vn n) volume a b := (hfz_int n).add (hw_int n)
  let γn (n : ℕ) (t : ℝ) : E := x₀ + ∫ s in a..t, vn n s
  have hγn_lip (n : ℕ) : LipschitzOnWith Mnn (γn n) (Set.Icc a b) :=
    IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le (hvn_int n) (fun _ _ ↦ by simp [γn]) (by
      filter_upwards [hf_bdd] with s hs
      calc ‖vn n s‖ ≤ ‖f s (z_pw n s)‖ + ‖w_pw n s‖ := norm_add_le _ _
        _ ≤ M := by dsimp only [M]; linarith [hs (z_pw n s), hsel_norm (z_pw n s)])
  have hγn_grid : ∀ n k, k ≤ n + 1 → γn n (tGrid n k) = z n k := fun n k hk ↦ by
    induction k with
    | zero => simp [γn, tGrid, z]
    | succ k ih =>
      have hkn : k ≤ n := Nat.le_of_succ_le_succ hk
      have hk1 : tGrid n k ≤ tGrid n (k + 1) := by
        dsimp only [tGrid]; push_cast; nlinarith [hh_pos n]
      have ha_k : a ≤ tGrid n k := (eulerGrid_mem_Icc hab (hkn.trans (Nat.le_succ n))).1
      have hb_k1 : tGrid n (k + 1) ≤ b := (eulerGrid_mem_Icc hab hk).2
      have hsub1 : Set.uIcc a (tGrid n k) ⊆ Set.uIcc a b := by
        rw [uIcc_of_le ha_k, uIcc_of_le hab.le]
        exact Set.Icc_subset_Icc_right (eulerGrid_mem_Icc hab (hkn.trans (Nat.le_succ n))).2
      have hsub2 : Set.uIcc (tGrid n k) (tGrid n (k + 1)) ⊆ Set.uIcc a b := by
        rw [uIcc_of_le hk1, uIcc_of_le hab.le]; exact Set.Icc_subset_Icc ha_k hb_k1
      have hsub2_Icc : Set.Icc (tGrid n k) (tGrid n (k + 1)) ⊆ Set.Icc a b :=
        Set.Icc_subset_Icc ha_k hb_k1
      have hfzk_int : IntervalIntegrable (fun s ↦ f s (z n k))
          volume (tGrid n k) (tGrid n (k + 1)) := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hk1]
        exact (integrableOn_const (C := Mf) (hs := measure_Icc_lt_top.ne)).mono'
          ((hf_meas (z n k)).mono_measure (Measure.restrict_mono hsub2_Icc le_rfl))
          ((ae_restrict_of_ae_restrict_of_subset hsub2_Icc hf_bdd).mono fun s hs ↦ hs (z n k))
      have hcongr : ∫ s in (tGrid n k)..(tGrid n (k + 1)), vn n s =
          ∫ s in (tGrid n k)..(tGrid n (k + 1)), (f s (z n k) + sel (z n k)) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [show ∀ᵐ s : ℝ, s ≠ tGrid n (k + 1) by simp [ae_iff, measure_singleton]]
          with s hsne hsmem
        rw [uIoc_of_le hk1] at hsmem
        have hidx := eulerIdx_eq_of_mem_Ico hab n k hkn hsmem.1.le (lt_of_le_of_ne hsmem.2 hsne)
        simp only [vn, z_pw, w_pw, hidx]
      have hcell_eq : ∫ s in (tGrid n k)..(tGrid n (k + 1)), vn n s =
          (∫ s in (tGrid n k)..(tGrid n (k + 1)), f s (z n k)) + hstep n • sel (z n k) := by
        rw [hcongr, intervalIntegral.integral_add hfzk_int intervalIntegrable_const,
          intervalIntegral.integral_const,
          show tGrid n (k + 1) - tGrid n k = hstep n by dsimp only [tGrid]; push_cast; ring]
      have ih' := ih (hkn.trans (Nat.le_succ n))
      dsimp only [γn] at ih' ⊢
      rw [← intervalIntegral.integral_add_adjacent_intervals ((hvn_int n).mono_set hsub1)
        ((hvn_int n).mono_set hsub2), ← add_assoc, ih', hcell_eq, ← add_assoc]
  have hmem_ball : ∀ n, ∀ t ∈ Set.Icc a b, γn n t ∈ closedBall x₀ (M * (b - a)) := fun n t ht ↦ by
    have hdist := (lipschitzOnWith_iff_dist_le_mul.mp (hγn_lip n)) t ht a (left_mem_Icc.mpr hab.le)
    rw [show γn n a = x₀ by simp [γn]] at hdist
    refine mem_closedBall.mpr (hdist.trans (mul_le_mul_of_nonneg_left ?_ hM0))
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]
  obtain ⟨φ, γ, hφ_mono, hγ_lip, hunif⟩ :=
    exists_subseq_tendstoUniformlyOn_Icc_of_lipschitz (isCompact_closedBall x₀ (M * (b - a)))
      hmem_ball hγn_lip
  have hγ_a : γ a = x₀ := tendsto_nhds_unique (hunif.tendsto_at (left_mem_Icc.mpr hab.le))
    (by simpa only [show ∀ k, γn (φ k) a = x₀ from fun _ ↦ by simp [γn]] using tendsto_const_nhds)
  obtain ⟨v, hv_int, hrep, hae_v⟩ := lipschitzOnWith_isAbsolutelyContinuousOn hab.le hγ_lip
  refine ⟨γ, hγ_a, v, hv_int, hrep, ?_⟩
  have hstep_lim : Tendsto (fun k ↦ hstep (φ k)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop))
    simpa only [hstep, div_eq_mul_inv, mul_zero] using hinv.const_mul (b - a)
  have hγn_diff : ∀ n s₁ s₂, s₁ ∈ Set.Icc a b → s₂ ∈ Set.Icc a b → s₁ ≤ s₂ →
      γn n s₂ - γn n s₁ = (∫ s in s₁..s₂, f s (z_pw n s)) + ∫ s in s₁..s₂, w_pw n s :=
    fun n s₁ s₂ hs₁ hs₂ h12 ↦ by
      have hsub1 : Set.uIcc a s₁ ⊆ Set.uIcc a b := by
        rw [uIcc_of_le hs₁.1, uIcc_of_le hab.le]; exact Set.Icc_subset_Icc_right hs₁.2
      have hsub2 : Set.uIcc s₁ s₂ ⊆ Set.uIcc a b := by
        rw [uIcc_of_le h12, uIcc_of_le hab.le]; exact Set.Icc_subset_Icc hs₁.1 hs₂.2
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((hvn_int n).mono_set hsub1) ((hvn_int n).mono_set hsub2)
      have h1 := intervalIntegral.integral_add
        ((hfz_int n).mono_set hsub2) ((hw_int n).mono_set hsub2)
      dsimp only [γn, vn]; rw [← hadj, add_sub_add_left_eq_sub, add_sub_cancel_left, h1]
  have hgrid : ∀ n, ∀ s ∈ Set.Icc a b, dist (z_pw n s) (γn n s) ≤ M * hstep n := fun n s hs ↦ by
    have hk_le : eulerIdx a b n s ≤ n + 1 := (eulerIdx_le a b n s).trans (Nat.le_succ n)
    rw [show z_pw n s = γn n (tGrid n (eulerIdx a b n s)) from (hγn_grid n _ hk_le).symm, dist_comm]
    exact ((lipschitzOnWith_iff_dist_le_mul.mp (hγn_lip n)) s hs _
      (eulerGrid_mem_Icc hab hk_le)).trans
      (mul_le_mul_of_nonneg_left (dist_eulerGrid_le hab n hs) hM0)
  have hMh_lim : Tendsto (fun k ↦ M * hstep (φ k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hstep_lim.const_mul M
  have hfγ_meas : AEStronglyMeasurable (fun s ↦ f s (γ s)) (volume.restrict (Set.Icc a b)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ hfz_meas (φ k)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hsI
    have hz_lim : Tendsto (fun k ↦ z_pw (φ k) s) atTop (𝓝 (γ s)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
        (by simpa only [add_zero] using hMh_lim.add (tendsto_iff_dist_tendsto_zero.mp
          (hunif.tendsto_at hsI)))
      exact (dist_triangle (z_pw (φ k) s) (γn (φ k) s) (γ s)).trans
        (add_le_add (hgrid (φ k) s hsI) le_rfl)
    exact (hf_cont s).continuousAt.tendsto.comp hz_lim
  have hfγ_int : IntervalIntegrable (fun s ↦ f s (γ s)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr <|
      (integrableOn_const (C := Mf) (hs := measure_Icc_lt_top.ne)).mono'
        hfγ_meas (hf_bdd.mono fun s hs ↦ hs (γ s))
  have hae_neb : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), t ≠ b := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ b by simp [ae_iff, measure_singleton]] with t htb _
    exact htb
  have hae_f : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
      HasDerivAt (fun u ↦ ∫ s in a..u, f s (γ s)) (f t (γ t)) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hfγ_int.ae_hasDerivAt_integral] with t ht htmem
    exact ht (uIcc_of_le hab.le ▸ htmem) a left_mem_uIcc
  filter_upwards [hae_v, hae_f, ae_restrict_mem measurableSet_Icc, hae_neb] with
    t ⟨hdt, _⟩ hdf htmem htb
  exact ⟨v t - f t (γ t), residual_mem_marchaud_of_caratheodory_limit f hK hab hM0 rfl hf_cont
    hf_bdd hfγ_int hfz_meas hw_int hγn_diff (fun _ _ ↦ hsel_mem _) hgrid hstep_lim
    hunif hγ_lip htmem htb ((hdt.sub_const x₀).sub hdf), by abel⟩

private lemma exists_isNonautDiffInclusionSolFrom_of_unit_step
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E → Set E) (t₀ : ℝ) (x₀ : E)
    (hex_unit : ∀ (k : ℕ) (y : E), ∃ σ : ℝ → E,
      σ (t₀ + k) = y ∧ IsNonautDiffInclusionSolOn F (t₀ + k) (t₀ + (k + 1 : ℕ)) σ) :
    ∃ γ : ℝ → E, γ t₀ = x₀ ∧ IsNonautDiffInclusionSolFrom F t₀ γ := by
  classical
  let step : ℕ → (E × (ℝ → E)) := Nat.rec (x₀, (hex_unit 0 x₀).choose) fun k p ↦
    let yNext := p.2 (t₀ + (k + 1 : ℕ))
    (yNext, (hex_unit (k + 1) yNext).choose)
  let σ (k : ℕ) : ℝ → E := (step k).2
  have hσ_sol (k : ℕ) : IsNonautDiffInclusionSolOn F (t₀ + k) (t₀ + (k + 1 : ℕ)) (σ k) := by
    cases k with
    | zero => exact (hex_unit 0 x₀).choose_spec.2
    | succ k => exact (hex_unit (k + 1) _).choose_spec.2
  have hσ_init_zero : σ 0 t₀ = x₀ := by
    change (hex_unit 0 x₀).choose t₀ = x₀
    simpa only [Nat.cast_zero, add_zero] using (hex_unit 0 x₀).choose_spec.1
  have hσ_match (k : ℕ) : σ (k + 1) (t₀ + (k + 1 : ℕ)) = σ k (t₀ + (k + 1 : ℕ)) :=
    (hex_unit (k + 1) ((step k).2 (t₀ + (k + 1 : ℕ)))).choose_spec.1
  let γ : ℝ → E := fun t ↦ if t ≤ t₀ then x₀ else σ ⌊t - t₀⌋₊ t
  have hγ_t₀ : γ t₀ = x₀ := ite_eq_left le_rfl
  have hγ_nat : ∀ k : ℕ, γ (t₀ + (k + 1 : ℕ)) = σ (k + 1) (t₀ + (k + 1 : ℕ)) := fun k ↦ by
    have hgt : t₀ < t₀ + (k + 1 : ℕ) := by push_cast; linarith
    dsimp only [γ]; rw [ite_eq_right (not_le_of_gt hgt), add_sub_cancel_left, Nat.floor_natCast]
  have hγ_on_cell : ∀ (k : ℕ) {t : ℝ}, t ∈ Set.Icc (t₀ + k) (t₀ + (k + 1 : ℕ)) → γ t = σ k t := by
    intro k t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hlt1
    · cases k with
      | zero => simp [γ, hσ_init_zero]
      | succ k => exact hγ_nat k
    · have hgt : t₀ < t := lt_of_le_of_lt (by linarith) hlt1
      rcases eq_or_lt_of_le ht.2 with rfl | hlt2
      · rw [hγ_nat k, hσ_match k]
      · have hfl : ⌊t - t₀⌋₊ = k := (Nat.floor_eq_iff (sub_nonneg.mpr hgt.le)).mpr
          ⟨by linarith, by push_cast at hlt2; linarith⟩
        dsimp only [γ]; rw [ite_eq_right (not_le_of_gt hgt), hfl]
  have hγ_N : ∀ N : ℕ, 0 < N → IsNonautDiffInclusionSolOn F t₀ (t₀ + N) γ := by
    intro N hN
    induction N with
    | zero => exact absurd hN (lt_irrefl 0)
    | succ N ih =>
      cases N with
      | zero =>
        obtain ⟨v, hv, hrep, hae⟩ := hσ_sol 0
        simp only [Nat.cast_zero, add_zero, zero_add, Nat.cast_one] at hv hrep hae ⊢
        refine ⟨v, hv, fun t ht ↦ ?_, ?_⟩
        · rw [hγ_on_cell 0 (by simpa using ht), hγ_t₀, ← hσ_init_zero]; exact hrep t ht
        · filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
          rwa [hγ_on_cell 0 (by simpa using htmem)]
      | succ N =>
        have hprev := ih (Nat.succ_pos N)
        have hnext : IsNonautDiffInclusionSolOn F (t₀ + (N + 1 : ℕ)) (t₀ + (N + 2 : ℕ)) γ := by
          obtain ⟨v, hv, hrep, hae⟩ := hσ_sol (N + 1)
          refine ⟨v, hv, fun t ht ↦ ?_, ?_⟩
          · rw [hγ_on_cell (N + 1) ht,
              hγ_on_cell (N + 1) (left_mem_Icc.mpr (by push_cast; linarith))]
            exact hrep t ht
          · filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
            rwa [hγ_on_cell (N + 1) htmem]
        simpa only [ite_self] using hprev.concat (by linarith) (by push_cast; linarith) hnext rfl
  have hsol_all : ∀ T > t₀, IsNonautDiffInclusionSolOn F t₀ T γ := fun T hT ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (T - t₀)
    have hNpos : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hN; linarith
    exact (hγ_N N hNpos).mono le_rfl hT.le (by linarith)
  have hcont : ContinuousOn γ (Set.Ici t₀) := fun t ht ↦
    ((hsol_all (t + 1) (by linarith [mem_Ici.mp ht])).isAbsolutelyContinuousOn.continuousOn
      (by linarith [mem_Ici.mp ht]) t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
        ⟨Set.Iio (t + 1), isOpen_Iio, by change t < t + 1; linarith,
          fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩⟩)
  exact ⟨γ, hγ_t₀, hcont, hsol_all⟩

/-- **Global Filippov existence for bounded Carathéodory-plus-Marchaud inclusions.**
On any finite-dimensional real normed space `E`, given a Carathéodory vector field `f : ℝ → E → E`
essentially bounded on `[t₀, T]` for every `T > t₀`, a uniformly bounded Marchaud map
`K : E → Set E`, and an initial state `x₀ : E`, there exists a global forward solution `γ : ℝ → E`
with `γ t₀ = x₀` of $\dot{\gamma}(t) \in f(t, \gamma(t)) + K(\gamma(t))$ on `[t₀, ∞)`. -/
theorem exists_isNonautDiffInclusionSolFrom_caratheodory_marchaud
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E → E} {K : E → Set E} (hK : IsMarchaudMap K)
    {R : ℝ} (hR : 0 ≤ R) (hK_bdd : ∀ x : E, ∀ w ∈ K x, ‖w‖ ≤ R)
    {t₀ : ℝ}
    (hf_meas : ∀ T > t₀, ∀ x : E,
      AEStronglyMeasurable (fun t ↦ f t x) (volume.restrict (Set.Icc t₀ T)))
    (hf_cont : ∀ t : ℝ, Continuous (f t))
    (hf_bdd : ∀ T > t₀, ∃ Mf ≥ (0 : ℝ),
      ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)), ∀ x : E, ‖f t x‖ ≤ Mf)
    (x₀ : E) :
    ∃ γ : ℝ → E, γ t₀ = x₀ ∧
      IsNonautDiffInclusionSolFrom (fun t x ↦ {y | ∃ w ∈ K x, y = f t x + w}) t₀ γ := by
  refine exists_isNonautDiffInclusionSolFrom_of_unit_step
    (fun t x ↦ {y | ∃ w ∈ K x, y = f t x + w}) t₀ x₀ fun k y ↦ ?_
  have hT : t₀ < t₀ + (k + 1 : ℕ) := by push_cast; linarith
  have hsub : Set.Icc (t₀ + k) (t₀ + (k + 1 : ℕ)) ⊆ Set.Icc t₀ (t₀ + (k + 1 : ℕ)) :=
    Set.Icc_subset_Icc_left (by linarith)
  obtain ⟨Mf, hMf, hfb⟩ := hf_bdd (t₀ + (k + 1 : ℕ)) hT
  exact exists_isNonautDiffInclusionSolOn_caratheodory_marchaud hK hR hK_bdd
    (by push_cast; linarith)
    (fun x ↦ (hf_meas _ hT x).mono_measure (Measure.restrict_mono hsub le_rfl))
    hf_cont hMf (ae_restrict_of_ae_restrict_of_subset hsub hfb) y

/-- **Retraction globalization for Carathéodory-plus-Marchaud inclusions.**
If `π : E → E` is a continuous retraction onto `S : Set E` (`∀ x, π x ∈ S` and `∀ x ∈ S, π x = x`),
`f : ℝ → E → E` is Carathéodory and bounded on `S` on every `[t₀, T]`, `K : E → Set E` is bounded
Marchaud, and every global forward solution from `x₀` of the retracted inclusion
$\dot{\gamma}(t) \in f(t, \pi(\gamma(t))) + K(\gamma(t))$ remains in `S` on `[t₀, ∞)`, then there
exists a global forward solution `γ` with `γ t₀ = x₀` of the original inclusion
$\dot{\gamma}(t) \in f(t, \gamma(t)) + K(\gamma(t))$ on `[t₀, ∞)`. -/
theorem exists_isNonautDiffInclusionSolFrom_of_retract_trap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} {π : E → E} (hπ_cont : Continuous π)
    (hπ_mem : ∀ x : E, π x ∈ S) (hπ_id : ∀ x ∈ S, π x = x)
    {f : ℝ → E → E} {K : E → Set E} (hK : IsMarchaudMap K)
    {R : ℝ} (hR : 0 ≤ R) (hK_bdd : ∀ x : E, ∀ w ∈ K x, ‖w‖ ≤ R)
    {t₀ : ℝ}
    (hf_meas : ∀ T > t₀, ∀ x : E,
      AEStronglyMeasurable (fun t ↦ f t x) (volume.restrict (Set.Icc t₀ T)))
    (hf_cont : ∀ t : ℝ, Continuous (f t))
    (hf_bdd : ∀ T > t₀, ∃ Mf ≥ (0 : ℝ),
      ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)), ∀ x ∈ S, ‖f t x‖ ≤ Mf)
    (x₀ : E)
    (htrap : ∀ γ : ℝ → E, γ t₀ = x₀ →
      IsNonautDiffInclusionSolFrom (fun t x ↦ {y | ∃ w ∈ K x, y = f t (π x) + w}) t₀ γ →
      ∀ t ≥ t₀, γ t ∈ S) :
    ∃ γ : ℝ → E, γ t₀ = x₀ ∧
      IsNonautDiffInclusionSolFrom (fun t x ↦ {y | ∃ w ∈ K x, y = f t x + w}) t₀ γ := by
  obtain ⟨γ, hγ₀, hsol⟩ := exists_isNonautDiffInclusionSolFrom_caratheodory_marchaud
    (f := fun t x ↦ f t (π x)) hK hR hK_bdd
    (fun T hT x ↦ hf_meas T hT (π x))
    (fun t ↦ (hf_cont t).comp hπ_cont)
    (fun T hT ↦ by
      obtain ⟨Mf, hMf, hfb⟩ := hf_bdd T hT
      exact ⟨Mf, hMf, hfb.mono fun t ht x ↦ ht (π x) (hπ_mem x)⟩)
    x₀
  have hS : ∀ t ≥ t₀, γ t ∈ S := htrap γ hγ₀ hsol
  refine ⟨γ, hγ₀, hsol.1, fun T hT ↦ ?_⟩
  obtain ⟨v, hv, hrep, hae⟩ := hsol.2 T hT
  refine ⟨v, hv, hrep, ?_⟩
  filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ⟨w, hw, hvt⟩ htmem
  exact ⟨w, hw, by rwa [hπ_id (γ t) (hS t htmem.1)] at hvt⟩

/-- **Radial retraction onto the closed ball of radius `R`.** -/
noncomputable def radialRetract (R : ℝ) {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (x : H) : H :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

/-- Definitional unfolding of `ODE.radialRetract`. -/
theorem radialRetract_def (R : ℝ) {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (x : H) :
    radialRetract R x = if ‖x‖ ≤ R then x else (R / ‖x‖) • x := rfl

/-- `ODE.radialRetract R` fixes every vector with `‖x‖ ≤ R`. -/
@[simp, grind =]
theorem radialRetract_eq_self_of_le {R : ℝ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {x : H} (hx : ‖x‖ ≤ R) : radialRetract R x = x :=
  ite_eq_left hx

/-- Outside the open ball of radius `R > 0`, `ODE.radialRetract R x = (R / ‖x‖) • x`. -/
theorem radialRetract_eq_smul_of_le {R : ℝ} (hR : 0 < R) {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {x : H} (hx : R ≤ ‖x‖) : radialRetract R x = (R / ‖x‖) • x := by
  rcases hx.eq_or_lt with h_eq | h_lt
  · rw [radialRetract_eq_self_of_le h_eq.symm.le, ← h_eq, div_self hR.ne', one_smul]
  · exact ite_eq_right (not_le_of_gt h_lt)

/-- For `0 ≤ R`, every image `ODE.radialRetract R x` lies in the closed ball of radius `R`. -/
theorem norm_radialRetract_le {R : ℝ} (hR : 0 ≤ R) {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (x : H) : ‖radialRetract R x‖ ≤ R := by
  by_cases hx : ‖x‖ ≤ R
  · rwa [radialRetract_eq_self_of_le hx]
  · have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt hR (lt_of_not_ge hx)
    rw [radialRetract_def, ite_eq_right hx, norm_smul,
      Real.norm_of_nonneg (div_nonneg hR hx_pos.le), div_mul_cancel₀ R hx_pos.ne']

/-- For `0 ≤ R`, `ODE.radialRetract R` is continuous. -/
theorem continuous_radialRetract {R : ℝ} (hR : 0 ≤ R) {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] : Continuous (radialRetract R : H → H) := by
  rcases hR.eq_or_lt with rfl | hR_pos
  · have hzero : (radialRetract 0 : H → H) = fun _ ↦ 0 := by
      ext x
      by_cases hx : ‖x‖ ≤ 0
      · simp [norm_le_zero_iff.mp hx]
      · simp [radialRetract_def, hx]
    rw [hzero]
    exact continuous_const
  · let A : Set H := {x | ‖x‖ ≤ R}
    let B : Set H := {x | R ≤ ‖x‖}
    have hA : IsClosed A := isClosed_Iic.preimage continuous_norm
    have hB : IsClosed B := isClosed_Ici.preimage continuous_norm
    have hAB : A ∪ B = Set.univ := by ext x; simp [A, B, le_total]
    have hcontA : ContinuousOn (radialRetract R) A :=
      continuousOn_id.congr fun x hx ↦ radialRetract_eq_self_of_le hx
    have hcontB : ContinuousOn (radialRetract R) B :=
      ((continuousOn_const.div continuous_norm.continuousOn fun x hx ↦
        (hR_pos.trans_le hx).ne').smul continuousOn_id).congr
        fun x hx ↦ radialRetract_eq_smul_of_le hR_pos hx
    exact continuousOn_univ.mp (hAB ▸ ContinuousOn.union_of_isClosed hcontA hcontB hA hB)

end CaratheodoryMarchaudExistence

/-! ## 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Active witness for quadratic Lyapunov ultimate boundedness.** On `ℝ`, the non-constant curve
`z t = 1 + Real.exp (-t)` with `V t = ‖z t‖ ^ 2` satisfies local absolute continuity and
`deriv V s ≤ -1 * ‖z s‖ ^ 2 + 2` everywhere, yielding exponential decay and
`Filter.limsup (fun t ↦ ‖z t‖) atTop ≤ Real.sqrt 2`. -/
theorem exists_quadraticLyapunov_uub_witness :
    ∃ z : ℝ → ℝ,
      z = (fun t ↦ 1 + Real.exp (-t)) ∧
      (∀ T > (0 : ℝ), IsAbsolutelyContinuousOn (fun t ↦ ‖z t‖ ^ 2) 0 T) ∧
      (∀ T > (0 : ℝ), ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
        deriv (fun t ↦ ‖z t‖ ^ 2) s ≤ -(1 : ℝ) * ‖z s‖ ^ 2 + 2) ∧
      Filter.limsup (fun t ↦ ‖z t‖) atTop ≤ Real.sqrt 2 ∧
      ∀ t ≥ (0 : ℝ), ‖z t‖ ^ 2 ≤ 4 * Real.exp (-t) + 2 * (1 - Real.exp (-t)) := by
  let z : ℝ → ℝ := fun t ↦ 1 + Real.exp (-t)
  let V : ℝ → ℝ := fun t ↦ ‖z t‖ ^ 2
  have hV_deriv_all : ∀ s : ℝ, HasDerivAt V (-2 * Real.exp (-s) - 2 * Real.exp (-s) ^ 2) s := by
    intro s
    have hz : HasDerivAt z (-Real.exp (-s)) s :=
      ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_neg s).exp).congr_deriv (by ring)
    have hsq := hz.mul hz
    have hV_eq : V = fun t ↦ z t * z t := funext fun t ↦ by
      simp [V, Real.norm_eq_abs, sq]
    rw [hV_eq]
    exact hsq.congr_deriv (by dsimp only [z]; ring)
  have hV_ac : ∀ T > (0 : ℝ), IsAbsolutelyContinuousOn V 0 T := by
    intro T hT
    have hexp_neg : Continuous (fun s : ℝ ↦ Real.exp (-s)) :=
      Real.continuous_exp.comp continuous_neg
    have hcont : ContinuousOn (fun s ↦ -2 * Real.exp (-s) - 2 * Real.exp (-s) ^ 2)
        (Set.uIcc 0 T) :=
      ((continuous_const.mul hexp_neg).sub (continuous_const.mul (hexp_neg.pow 2))).continuousOn
    refine ⟨_, hcont.intervalIntegrable, fun t ht ↦ ?_⟩
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T :=
      Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT.le])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hV_deriv_all s) (hcont.mono hsub).intervalIntegrable
    linarith
  have hV_ineq : ∀ T > (0 : ℝ), ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
      deriv V s ≤ -(1 : ℝ) * ‖z s‖ ^ 2 + 2 := by
    intro T _
    refine Eventually.of_forall fun s ↦ ?_
    rw [(hV_deriv_all s).deriv]
    simp only [z, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (Real.exp (-s))]
  obtain ⟨hexp, _, _, hlim⟩ := quadraticLyapunov_uub_of_isAbsolutelyContinuousOn
    (z := z) (V := V) (t₀ := 0) zero_lt_one zero_lt_one zero_lt_one (by norm_num)
    hV_ac (fun t _ ↦ ⟨by simp [V], by simp [V]⟩) hV_ineq
  refine ⟨z, rfl, hV_ac, hV_ineq, by simpa using hlim, fun t ht ↦ ?_⟩
  have h0 : ‖z 0‖ ^ 2 = 4 := by norm_num [z]
  have hexp_t := hexp t ht
  rw [h0] at hexp_t
  simpa using hexp_t

/-- **Nontrivial witness for retraction globalization and closed-ball positive invariance.**
On `EuclideanSpace ℝ (Fin 2)`, the superlinearly damped time-varying signum inclusion
$\dot{\gamma}(t) \in -\|\gamma(t)\|^2 \gamma(t) + (\sin t, \cos t) - \mathrm{Sgn}(\gamma(t))$
admits a global forward solution from `0` with `γ 0 = (1, -1)` that remains inside the closed ball
of radius `2` for all `t ≥ 0`. -/
theorem exists_caratheodory_marchaud_retract_witness :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
      γ 0 = WithLp.toLp 2 ![1, -1] ∧
      (∀ t ≥ (0 : ℝ), ‖γ t‖ ≤ 2) ∧
      IsNonautDiffInclusionSolFrom
        (fun t x ↦ {y | ∃ w ∈ (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) ''
          euclideanSetValuedSgn x,
          y = -(‖x‖ ^ 2) • x + WithLp.toLp 2 ![Real.sin t, Real.cos t] + w}) 0 γ := by
  let H := EuclideanSpace ℝ (Fin 2)
  let A : H →L[ℝ] H := -ContinuousLinearMap.id ℝ H
  let K : H → Set H := fun x ↦ A '' euclideanSetValuedSgn x
  have hK : IsMarchaudMap K := isMarchaudMap_image_clm isMarchaudMap_euclideanSetValuedSgn A
  have hK_bdd : ∀ x : H, ∀ w ∈ K x, ‖w‖ ≤ Real.sqrt 2 := by
    rintro x _ ⟨η, hη, rfl⟩
    simpa [A] using norm_le_sqrt_card_of_mem_euclideanSetValuedSgn hη
  let g : ℝ → H := fun t ↦ WithLp.toLp 2 ![Real.sin t, Real.cos t]
  have hg_cont : Continuous g :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp <| continuous_pi fun i ↦ by
      fin_cases i
      · exact Real.continuous_sin
      · exact Real.continuous_cos
  have hg_norm : ∀ t : ℝ, ‖g t‖ ≤ 1 := fun t ↦ by
    rw [← Real.sqrt_one]
    refine Real.le_sqrt_of_sq_le ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq t]
  let f : ℝ → H → H := fun t x ↦ -(‖x‖ ^ 2) • x + g t
  have hf_cont : ∀ t : ℝ, Continuous (f t) := fun t ↦
    ((continuous_norm.pow 2).neg.smul continuous_id).add continuous_const
  have hf_meas : ∀ T > (0 : ℝ), ∀ x : H,
      AEStronglyMeasurable (fun t ↦ f t x) (volume.restrict (Set.Icc 0 T)) :=
    fun _ _ x ↦ (continuous_const.add hg_cont).aestronglyMeasurable
  let S : Set H := Metric.closedBall 0 2
  let π : H → H := radialRetract 2
  have hπ_mem : ∀ x : H, π x ∈ S := fun x ↦ by
    simpa [S, mem_closedBall, dist_zero_right] using norm_radialRetract_le (by norm_num) x
  have hπ_id : ∀ x ∈ S, π x = x := fun x hx ↦
    radialRetract_eq_self_of_le (by simpa [S, mem_closedBall, dist_zero_right] using hx)
  have hf_bdd : ∀ T > (0 : ℝ), ∃ Mf ≥ (0 : ℝ),
      ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ∀ x ∈ S, ‖f t x‖ ≤ Mf := fun _ _ ↦ by
    refine ⟨9, by norm_num, Eventually.of_forall fun t x hx ↦ ?_⟩
    have hx2 : ‖x‖ ≤ 2 := by simpa [S, mem_closedBall, dist_zero_right] using hx
    have hx_nn : 0 ≤ ‖x‖ := norm_nonneg x
    calc ‖-(‖x‖ ^ 2) • x + g t‖
        ≤ ‖-(‖x‖ ^ 2) • x‖ + ‖g t‖ := norm_add_le _ _
      _ = ‖x‖ ^ 2 * ‖x‖ + ‖g t‖ := by
          rw [norm_smul, norm_neg, Real.norm_of_nonneg (sq_nonneg _)]
      _ ≤ 2 ^ 2 * 2 + 1 := add_le_add (by nlinarith) (hg_norm t)
      _ = 9 := by norm_num
  let x₀ : H := WithLp.toLp 2 ![1, -1]
  have hx₀_norm : ‖x₀‖ ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num [x₀]
  have hinner_helper : ∀ (s : ℝ) (x : H) (r : ℝ), 0 ≤ r → 2 ≤ ‖x‖ →
      ∀ w ∈ K x, inner ℝ x (-r • x + g s + w) ≤ (-r * ‖x‖ + 1) * ‖x‖ := by
    intro s x r hr hx w hw
    rcases hw with ⟨η, hη, rfl⟩
    have hinner_drift : inner ℝ x (-r • x) = -r * ‖x‖ ^ 2 := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
    have hinner_g : inner ℝ x (g s) ≤ ‖x‖ := by
      calc inner ℝ x (g s) ≤ ‖x‖ * ‖g s‖ := real_inner_le_norm x (g s)
        _ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left (hg_norm s) (by linarith)
        _ = ‖x‖ := mul_one _
    have hinner_w : inner ℝ x (A η) ≤ 0 := by
      have hsum : 0 ≤ ∑ i : Fin 2, |x i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)
      have hid : inner ℝ x (A η) = -inner ℝ x η := by simp [A, inner_neg_right]
      rw [hid, inner_of_mem_euclideanSetValuedSgn hη]
      linarith
    rw [inner_add_right, inner_add_right, hinner_drift]
    nlinarith
  have htrap : ∀ γ : ℝ → H, γ 0 = x₀ →
      IsNonautDiffInclusionSolFrom (fun t x ↦ {y | ∃ w ∈ K x, y = f t (π x) + w}) 0 γ →
      ∀ t ≥ (0 : ℝ), γ t ∈ S := by
    intro γ hγ₀ hsol t ht
    have hnorm : ‖γ t‖ ≤ 2 := by
      refine norm_le_of_isNonautDiffInclusionSolFrom_inner_nonpos (by norm_num) hsol
        (hγ₀ ▸ hx₀_norm) (fun s _ x hx v hv ↦ ?_) t ht
      rcases hv with ⟨w, hw, rfl⟩
      have hπ_smul : π x = (2 / ‖x‖) • x := radialRetract_eq_smul_of_le (by norm_num) hx
      have hπ_norm : ‖π x‖ = 2 := by
        rw [hπ_smul, norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ 2 (by linarith)]
      have hdrift : -(‖π x‖ ^ 2) • π x = -(8 / ‖x‖) • x := by
        rw [hπ_norm, hπ_smul, smul_smul]; congr 1; ring
      have hbd := hinner_helper s x (8 / ‖x‖) (by positivity) hx w hw
      have hmul : -(8 / ‖x‖) * ‖x‖ = -8 := by
        have hx_ne : ‖x‖ ≠ 0 := by linarith
        field_simp [hx_ne]
      dsimp only [f]
      rw [hmul] at hbd
      rw [hdrift]
      exact hbd.trans (by nlinarith)
    simpa [S, mem_closedBall, dist_zero_right] using hnorm
  obtain ⟨γ, hγ₀, hsol⟩ := exists_isNonautDiffInclusionSolFrom_of_retract_trap
    (continuous_radialRetract (by norm_num)) hπ_mem hπ_id hK (Real.sqrt_nonneg 2) hK_bdd
    hf_meas hf_cont hf_bdd x₀ htrap
  have hball : ∀ t ≥ (0 : ℝ), ‖γ t‖ ≤ 2 := fun t ht ↦ by
    refine norm_le_of_isNonautDiffInclusionSolFrom_inner_nonpos (by norm_num) hsol
      (hγ₀ ▸ hx₀_norm) (fun s _ x hx v hv ↦ ?_) t ht
    rcases hv with ⟨w, hw, rfl⟩
    have hbd := hinner_helper s x (‖x‖ ^ 2) (sq_nonneg _) hx w hw
    have hcube : 8 ≤ ‖x‖ ^ 3 := by nlinarith
    exact hbd.trans (by nlinarith)
  exact ⟨γ, hγ₀, hball, hsol⟩

/-- **Sharpness of `0 < μ` in affine exponential / UUB comparison.** When `μ = 0` and `c = 1`,
`f t = t` is locally AC with `deriv f s = 1 ≤ -0 * f s + 1`, yet `f` is unbounded above on `[0, ∞)`.
-/
theorem exists_affine_exp_sharpness_witness :
    ∃ f : ℝ → ℝ,
      (∀ T > (0 : ℝ), IsAbsolutelyContinuousOn f 0 T) ∧
      (∀ T > (0 : ℝ), ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), deriv f s ≤ -(0 : ℝ) * f s + 1) ∧
      (∀ B : ℝ, ∃ t ≥ (0 : ℝ), B < f t) := by
  refine ⟨id, fun T _ ↦ ⟨fun _ ↦ 1, intervalIntegrable_const, fun t _ ↦ by simp⟩,
    fun T _ ↦ Eventually.of_forall fun s ↦ by simp, fun B ↦ ⟨max B 0 + 1, by positivity, ?_⟩⟩
  simp [lt_add_of_le_of_pos (le_max_left B 0) zero_lt_one]

/-- **Sharpness of the boundary threshold `R ≤ ‖γ s‖` in closed-ball positive invariance.**
If `⟪γ s, deriv γ s⟫ ≤ 0` is only imposed on the strict exterior `R + 1 ≤ ‖γ s‖` rather than down
to `R ≤ ‖γ s‖`, a curve starting on the boundary `‖γ 0‖ = R` can exit `closedBall 0 R`. -/
theorem exists_ball_invariance_sharpness_witness :
    ∃ (γ : ℝ → ℝ) (T R : ℝ),
      0 < T ∧ 0 ≤ R ∧ IsAbsolutelyContinuousOn γ 0 T ∧ ‖γ 0‖ ≤ R ∧
      (∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
        R + 1 ≤ ‖γ s‖ → HasDerivAt γ (deriv γ s) s → inner ℝ (γ s) (deriv γ s) ≤ 0) ∧
      ∃ t ∈ Set.Icc 0 T, R < ‖γ t‖ := by
  refine ⟨fun t ↦ 1 + t, 1 / 2, 1, by norm_num, zero_le_one,
    ⟨fun _ ↦ 1, intervalIntegrable_const, fun t _ ↦ by
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]; ring⟩,
    by simp, ?_, 1 / 2, ⟨by norm_num, le_rfl⟩, by norm_num⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Eventually.of_forall fun s hs hge ↦ ?_
  have habs : |1 + s| = 1 + s := abs_of_nonneg (by linarith [hs.1])
  rw [Real.norm_eq_abs, habs] at hge
  linarith [hs.2]

end Witnesses

end ODE
