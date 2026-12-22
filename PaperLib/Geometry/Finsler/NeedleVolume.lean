module

public import PaperLib.Geometry.Finsler.NeedleComparison

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# One-Dimensional Needle Volume Comparison and Metric-Measure Auxiliaries

Unconditional one-dimensional Wei–Wylie / Cheng–Feng Riccati volume comparison along Klartag–Ohta
geodesic needles under `Ric_∞ ≥ K` and bounded distortion `|τ| ≤ a`, together with metric-measure
auxiliary lemmas and the manifold-level reduction of the Cheng–Feng forward ball-volume comparison
theorem from Ohta's balanced Finsler needle decomposition.

## Main definitions

- `PaperLib.FinslerGeometry.modelSin`, `PaperLib.FinslerGeometry.modelCos`: hyperbolic comparison
  model functions `sn_κ(u)` and `cs_κ(u)` (`sn_0(u) = u`, `cs_0(u) = 1`).

## Main results

- **1D Wei–Wylie / Cheng–Feng Riccati volume comparison**:
  `FinslerNeedle.logDensityDeriv_le_modelCot`, `FinslerNeedle.density_div_modelSin_antitoneOn`,
  `gromov_integral_ratio_le`, `modelSin_integral_ratio_le`,
  `FinslerNeedle.forward_ray_volume_comparison`.
- **Metric-measure auxiliary lemmas**: `exists_ge_eventually_slope_le`,
  `exists_forwardBall_subset_backwardBall`.
- **Needle-to-manifold volume reduction**:
  `forwardBall_volume_comparison_of_needle_decomposition`.

## References

- G. Wei and W. Wylie, *Comparison geometry for the Bakry–Emery Ricci tensor*, J. Differential
  Geom. 83 (2009), 377–405, DOI `10.4310/jdg/1261495336`.
- S. Ohta, *Needle decompositions and isoperimetric inequalities in Finsler geometry*, J. Math.
  Soc. Japan 70 (2018), no. 2, 651–693, DOI `10.2969/jmsj/07027604`.
- S. Ohta, *Comparison Finsler Geometry*, Springer Monographs in Mathematics, Springer, 2021,
  Chapter 14, DOI `10.1007/978-3-030-80650-7`.
- X. Cheng and Y. Feng, *Laplacian comparison theorem and its applications on Finsler manifolds
  with weighted Ricci curvature bounded below*, J. Geom. Anal. 34 (2024), Article 127,
  DOI `10.1007/s12220-024-01577-x`.
-
.

Proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology
open FinslerGeometry

namespace PaperLib.FinslerGeometry

universe u

/-! ### 1. Hyperbolic Comparison Model Functions -/

section ModelFunctions

/-- Hyperbolic comparison sine function `sn_κ(u) = sinh(κ u) / κ` (`sn_0(u) = u`). -/
noncomputable def modelSin (κ u : ℝ) : ℝ :=
  if κ = 0 then u else Real.sinh (κ * u) / κ

/-- Definitional formula for `modelSin`. -/
theorem modelSin_def (κ u : ℝ) :
    modelSin κ u = if κ = 0 then u else Real.sinh (κ * u) / κ := by rfl

/-- Hyperbolic comparison cosine function `cs_κ(u) = cosh(κ u)`. -/
noncomputable def modelCos (κ u : ℝ) : ℝ :=
  Real.cosh (κ * u)

/-- Definitional formula for `modelCos`. -/
theorem modelCos_def (κ u : ℝ) :
    modelCos κ u = Real.cosh (κ * u) := by rfl

/-- `modelSin κ 0 = 0` for all `κ : ℝ`. -/
theorem modelSin_zero (κ : ℝ) : modelSin κ 0 = 0 := by
  by_cases hκ : κ = 0 <;> simp [modelSin, hκ]

/-- `modelCos κ u > 0` for all `κ, u : ℝ`. -/
theorem modelCos_pos (κ u : ℝ) : 0 < modelCos κ u :=
  Real.cosh_pos _

/-- `modelSin κ u > 0` for `κ ≥ 0` and `u > 0`. -/
theorem modelSin_pos {κ u : ℝ} (hκ : 0 ≤ κ) (hu : 0 < u) : 0 < modelSin κ u := by
  by_cases h0 : κ = 0
  · simpa [modelSin, h0] using hu
  · have hκ_pos : 0 < κ := lt_of_le_of_ne hκ (Ne.symm h0)
    rw [modelSin_def, ite_eq_right h0]
    exact div_pos (Real.sinh_pos_iff.mpr (mul_pos hκ_pos hu)) hκ_pos

/-- `modelSin κ u ≥ 0` for `κ ≥ 0` and `u ≥ 0`. -/
theorem modelSin_nonneg {κ u : ℝ} (hκ : 0 ≤ κ) (hu : 0 ≤ u) : 0 ≤ modelSin κ u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp [modelSin_zero]
  · exact (modelSin_pos hκ hpos).le

/-- Derivative of `modelSin κ` is `modelCos κ`. -/
theorem hasDerivAt_modelSin (κ u : ℝ) : HasDerivAt (modelSin κ) (modelCos κ u) u := by
  by_cases h0 : κ = 0
  · subst h0
    have hfun : modelSin 0 = id := by ext x; simp [modelSin]
    rw [hfun, modelCos_def, zero_mul, Real.cosh_zero]
    exact hasDerivAt_id u
  · have hfun : modelSin κ = fun x ↦ Real.sinh (κ * x) / κ := by
      ext x; simp [modelSin, h0]
    rw [hfun]
    have h1 : HasDerivAt (fun x ↦ κ * x) κ u := by
      simpa using (hasDerivAt_id u).const_mul κ
    have h2 : HasDerivAt (fun x ↦ Real.sinh (κ * x)) (Real.cosh (κ * u) * κ) u :=
      (Real.hasDerivAt_sinh (κ * u)).comp u h1
    refine (h2.div_const κ).congr_deriv ?_
    rw [modelCos_def, mul_div_cancel_right₀ _ h0]

/-- Derivative of `modelCos κ` is `κ ^ 2 * modelSin κ`. -/
theorem hasDerivAt_modelCos (κ u : ℝ) :
    HasDerivAt (modelCos κ) (κ ^ 2 * modelSin κ u) u := by
  have h1 : HasDerivAt (fun x ↦ κ * x) κ u := by
    simpa using (hasDerivAt_id u).const_mul κ
  have h2 : HasDerivAt (modelCos κ) (Real.sinh (κ * u) * κ) u :=
    (Real.hasDerivAt_cosh (κ * u)).comp u h1
  refine h2.congr_deriv ?_
  by_cases h0 : κ = 0
  · subst h0; simp [modelSin]
  · rw [modelSin_def, ite_eq_right h0]; field_simp [h0]

/-- Continuity of `modelSin κ`. -/
theorem continuous_modelSin (κ : ℝ) : Continuous (modelSin κ) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_modelSin κ u).continuousAt

/-- Continuity of `modelCos κ`. -/
theorem continuous_modelCos (κ : ℝ) : Continuous (modelCos κ) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_modelCos κ u).continuousAt

/-- Lower bound `u ≤ modelSin κ u` for `κ ≥ 0` and `u ≥ 0`. -/
theorem le_modelSin {κ u : ℝ} (_hκ : 0 ≤ κ) (hu : 0 ≤ u) : u ≤ modelSin κ u := by
  let g : ℝ → ℝ := fun x ↦ modelSin κ x - x
  have hderiv : ∀ x, HasDerivAt g (modelCos κ x - 1) x := fun x ↦
    (hasDerivAt_modelSin κ x).sub (hasDerivAt_id x)
  have hmono : Monotone g := monotone_of_deriv_nonneg (fun x ↦ (hderiv x).differentiableAt)
    fun x ↦ by
      rw [(hderiv x).deriv, sub_nonneg, modelCos_def]
      exact Real.one_le_cosh (κ * x)
  have h0 : g 0 ≤ g u := hmono hu
  simp only [g, modelSin_zero, sub_self] at h0
  linarith

/-- Upper bound `modelSin κ u ≤ u * exp (κ * u)` for `κ ≥ 0` and `u ≥ 0`. -/
theorem modelSin_le_mul_exp {κ u : ℝ} (hκ : 0 ≤ κ) (_hu : 0 ≤ u) :
    modelSin κ u ≤ u * Real.exp (κ * u) := by
  by_cases h0 : κ = 0
  · subst h0; simp [modelSin]
  · have hκ_pos : 0 < κ := lt_of_le_of_ne hκ (Ne.symm h0)
    rw [modelSin_def, ite_eq_right h0, div_le_iff₀ hκ_pos]
    set x := κ * u
    have h1 : -2 * x + 1 ≤ Real.exp (-2 * x) := Real.add_one_le_exp (-2 * x)
    have h2 : Real.exp x - Real.exp (-x) = Real.exp x * (1 - Real.exp (-2 * x)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2; ring
    have h3 : 1 - Real.exp (-2 * x) ≤ 2 * x := by linarith
    have h4 : Real.sinh x ≤ x * Real.exp x := by
      rw [Real.sinh_eq, h2]
      nlinarith [Real.exp_pos x]
    simpa only [x, mul_assoc, mul_comm, mul_left_comm] using h4

end ModelFunctions

/-! ### 2. One-Dimensional Wei–Wylie / Cheng–Feng Riccati Comparison -/

section NeedleRiccatiComparison

/-- Fubini swap on a compact interval `[a, b]`:
`∫ u in a..b, (∫ v in a..u, f v) * ψ' u = ∫ v in a..b, f v * (ψ b - ψ v)`. -/
private theorem integral_mul_integral_swap {a b : ℝ} (hab : a ≤ b)
    {f ψ ψ' : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    (hψ : ∀ u ∈ Set.Icc a b, HasDerivAt ψ (ψ' u) u)
    (hψ'_cont : ContinuousOn ψ' (Set.Icc a b)) :
    ∫ u in a..b, (∫ v in a..u, f v) * ψ' u = ∫ v in a..b, f v * (ψ b - ψ v) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc a b)
  have hf_int : Integrable f μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hf
  have hψ'_int : Integrable ψ' μ :=
    (hψ'_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hS_meas : MeasurableSet S :=
    (isClosed_le continuous_snd continuous_fst).measurableSet
  let F : ℝ × ℝ → ℝ := S.indicator fun p ↦ ψ' p.1 * f p.2
  have hF_int : Integrable (Function.uncurry fun u v ↦ F (u, v)) (μ.prod μ) :=
    (hψ'_int.mul_prod hf_int).indicator hS_meas
  have hswap := MeasureTheory.integral_integral_swap hF_int
  have hlhs : ∫ u, (∫ v, F (u, v) ∂μ) ∂μ = ∫ u in a..b, (∫ v in a..u, f v) * ψ' u := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hinner : ∫ v, F (u, v) ∂μ = ∫ v in Set.Ioc a u, ψ' u * f v := by
      have hind : (fun v ↦ F (u, v)) = (Set.Iic u).indicator (fun v ↦ ψ' u * f v) := by
        ext v; simp [F, S, Set.indicator]
      rw [hind, integral_indicator measurableSet_Iic,
        Measure.restrict_restrict measurableSet_Iic]
      have hcap : Set.Iic u ∩ Set.Ioc a b = Set.Ioc a u := by
        ext v; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hu.2⟩⟩
      rw [hcap]
    rw [hinner, integral_const_mul, mul_comm, intervalIntegral.integral_of_le hu.1.le]
  have hrhs : ∫ v, (∫ u, F (u, v) ∂μ) ∂μ = ∫ v in a..b, f v * (ψ b - ψ v) := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
    have hinner : ∫ u, F (u, v) ∂μ = ∫ u in Set.Ioc v b, ψ' u * f v := by
      have hind : (fun u ↦ F (u, v)) = (Set.Ici v).indicator (fun u ↦ ψ' u * f v) := by
        ext u; simp [F, S, Set.indicator]
      rw [hind, integral_indicator measurableSet_Ici,
        Measure.restrict_restrict measurableSet_Ici]
      have hcap : Set.Ici v ∩ Set.Ioc a b = Set.Icc v b := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
        exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hv.1.trans_le h1, h2⟩⟩
      rw [hcap, MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hftc : ∫ u in v..b, ψ' u = ψ b - ψ v := by
      have hsub : Set.uIcc v b ⊆ Set.Icc a b := by
        rw [Set.uIcc_of_le hv.2]
        exact Set.Icc_subset_Icc hv.1.le le_rfl
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu ↦ hψ u (hsub hu)) ((hψ'_cont.mono hsub).intervalIntegrable)
    rw [hinner, integral_mul_const, ← intervalIntegral.integral_of_le hv.2, hftc, mul_comm]
  exact hlhs.symm.trans (hswap.trans hrhs)

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [MeasurableSpace M] {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} {𝔪 : Measure M} {K : ℝ}

/-- **Wei–Wylie / Cheng–Feng 1D pointwise Riccati comparison** along a Finsler needle of dimension
`n ≥ 2` with `Ric_∞ ≥ K` and `|τ| ≤ a`: for `t₁ < t` in `N.domain`,
`(log h)'(t) ≤ (n - 1 + 4a) * cs_κ(t - t₁) / sn_κ(t - t₁)` with `κ = √(|K| / (n - 1))`. -/
theorem FinslerNeedle.logDensityDeriv_le_modelCot (hn : 2 ≤ n)
    (N : FinslerNeedle n F 𝔪 K) {a : ℝ} (_ha : 0 ≤ a)
    (hdist : ∀ t ∈ N.domain, |N.distortion t| ≤ a)
    {t₁ t : ℝ} (ht₁ : t₁ ∈ N.domain) (ht : t ∈ N.domain) (ht₁t : t₁ < t) :
    N.logDensityDeriv t ≤
      ((n : ℝ) - 1 + 4 * a) *
        (modelCos (Real.sqrt (|K| / ((n : ℝ) - 1))) (t - t₁) /
          modelSin (Real.sqrt (|K| / ((n : ℝ) - 1))) (t - t₁)) := by
  set d : ℝ := (n : ℝ) - 1
  have hd_ge : (1 : ℝ) ≤ d := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hd_pos : 0 < d := by linarith
  set κ : ℝ := Real.sqrt (|K| / d)
  have hκ_nn : 0 ≤ κ := Real.sqrt_nonneg _
  have hdκ_sq : d * κ ^ 2 = |K| := by
    rw [Real.sq_sqrt (div_nonneg (abs_nonneg K) hd_pos.le), mul_div_cancel₀ _ hd_pos.ne']
  have hnegK_le : -K ≤ d * κ ^ 2 := by rw [hdκ_sq]; exact neg_le_abs K
  have hIcc : Set.Icc t₁ t ⊆ N.domain := N.convex_domain.ordConnected.out ht₁ ht
  let ψ : ℝ → ℝ := fun u ↦ modelSin κ (u - t₁) ^ 2
  let ψ' : ℝ → ℝ := fun u ↦ 2 * modelSin κ (u - t₁) * modelCos κ (u - t₁)
  let ψ'' : ℝ → ℝ := fun u ↦
    2 * (modelCos κ (u - t₁) ^ 2 + κ ^ 2 * modelSin κ (u - t₁) ^ 2)
  have hψ_deriv : ∀ u : ℝ, HasDerivAt ψ (ψ' u) u := fun u ↦ by
    have h1 : HasDerivAt (fun x ↦ modelSin κ (x - t₁)) (modelCos κ (u - t₁)) u := by
      simpa [Function.comp_def] using
        (hasDerivAt_modelSin κ (u - t₁)).comp u ((hasDerivAt_id u).sub_const t₁)
    refine (h1.pow 2).congr_deriv ?_
    simp only [ψ']; ring
  have hψ'_deriv : ∀ u : ℝ, HasDerivAt ψ' (ψ'' u) u := fun u ↦ by
    have hs : HasDerivAt (fun x ↦ modelSin κ (x - t₁)) (modelCos κ (u - t₁)) u := by
      simpa [Function.comp_def] using
        (hasDerivAt_modelSin κ (u - t₁)).comp u ((hasDerivAt_id u).sub_const t₁)
    have hc : HasDerivAt (fun x ↦ modelCos κ (x - t₁)) (κ ^ 2 * modelSin κ (u - t₁)) u := by
      simpa [Function.comp_def] using
        (hasDerivAt_modelCos κ (u - t₁)).comp u ((hasDerivAt_id u).sub_const t₁)
    refine ((hs.const_mul 2).mul hc).congr_deriv ?_
    simp only [ψ'']; ring
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun u ↦ (hψ_deriv u).continuousAt
  have hψ'_cont : Continuous ψ' :=
    continuous_iff_continuousAt.mpr fun u ↦ (hψ'_deriv u).continuousAt
  have hψ''_cont : Continuous ψ'' := by
    refine continuous_const.mul (((continuous_modelCos κ).comp (continuous_id.sub continuous_const)
      |>.pow 2).add (continuous_const.mul ((continuous_modelSin κ).comp
        (continuous_id.sub continuous_const) |>.pow 2)))
  have hψ_t₁ : ψ t₁ = 0 := by simp [ψ, modelSin_zero]
  have hψ'_t₁ : ψ' t₁ = 0 := by simp [ψ', modelSin_zero]
  have hψ_nn : ∀ u ∈ Set.Icc t₁ t, 0 ≤ ψ u := fun u _ ↦ sq_nonneg _
  have hψ'_nn : ∀ u ∈ Set.Icc t₁ t, 0 ≤ ψ' u := fun u hu ↦
    mul_nonneg (mul_nonneg (by norm_num) (modelSin_nonneg hκ_nn (sub_nonneg.mpr hu.1)))
      (modelCos_pos κ (u - t₁)).le
  have hψ''_nn : ∀ u ∈ Set.Icc t₁ t, 0 ≤ ψ'' u := fun u _ ↦ by
    simp only [ψ'']; positivity
  -- Define the antitone Riccati functional `g(u)` on `[t₁, t]`
  let A : ℝ → ℝ := fun u ↦ ∫ v in t₁..u, N.logJacDeriv v ^ 2 / d
  let g : ℝ → ℝ := fun u ↦ N.logDensityDeriv u + A u + K * u
  have hg_ge : ∀ u ∈ Set.Icc t₁ t, g t ≤ g u := fun u hu ↦ by
    have hric := N.riccati_le (hIcc hu) ht hu.2
    have hsq_int₁ : IntervalIntegrable (fun v ↦ N.logJacDeriv v ^ 2 / d) volume t₁ u :=
      (N.intervalIntegrable_logJacDeriv_sq ht₁ (hIcc hu)).div_const d
    have hsq_int₂ : IntervalIntegrable (fun v ↦ N.logJacDeriv v ^ 2 / d) volume u t :=
      (N.intervalIntegrable_logJacDeriv_sq (hIcc hu) ht).div_const d
    have hA_split : A t - A u = ∫ v in u..t, N.logJacDeriv v ^ 2 / d := by
      simp only [A]
      linarith [intervalIntegral.integral_add_adjacent_intervals hsq_int₁ hsq_int₂]
    simp only [g, FinslerNeedle.logDensityDeriv_def]
    linarith
  have hsq_int : IntervalIntegrable (fun v ↦ N.logJacDeriv v ^ 2 / d) volume t₁ t :=
    (N.intervalIntegrable_logJacDeriv_sq ht₁ ht).div_const d
  have hA_cont : ContinuousOn A (Set.Icc t₁ t) := by
    have hsq_on : IntegrableOn (fun v ↦ N.logJacDeriv v ^ 2 / d) (Set.uIcc t₁ t) volume := by
      rw [Set.uIcc_of_le ht₁t.le]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁t.le).mp hsq_int
    have h := intervalIntegral.continuousOn_primitive_interval (a := t₁) (b := t) hsq_on
    rwa [Set.uIcc_of_le ht₁t.le] at h
  have hlogD_ii : IntervalIntegrable N.logDensityDeriv volume t₁ t := by
    have hfun : N.logDensityDeriv = fun u ↦ N.logJacDeriv u - N.distortionDeriv u := by
      ext u; exact FinslerNeedle.logDensityDeriv_def N u
    rw [hfun]
    exact (N.intervalIntegrable_logJacDeriv ht₁ ht).sub
      ((N.continuousOn_distortionDeriv.mono hIcc).intervalIntegrable_of_Icc ht₁t.le)
  have hlogD_int : IntervalIntegrable (fun u ↦ N.logDensityDeriv u * ψ' u) volume t₁ t :=
    hlogD_ii.mul_continuousOn hψ'_cont.continuousOn
  have hAψ'_int : IntervalIntegrable (fun u ↦ A u * ψ' u) volume t₁ t :=
    (hA_cont.mul hψ'_cont.continuousOn).intervalIntegrable_of_Icc ht₁t.le
  have hKψ'_int : IntervalIntegrable (fun u ↦ (K * u) * ψ' u) volume t₁ t :=
    ((continuous_const.mul continuous_id).mul hψ'_cont).intervalIntegrable t₁ t
  -- Integrate `g t * ψ' u ≤ g u * ψ' u` over `[t₁, t]`
  have hint_le : ∫ u in t₁..t, g t * ψ' u ≤ ∫ u in t₁..t, g u * ψ' u := by
    refine intervalIntegral.integral_mono_on ht₁t.le
      ((continuous_const.mul hψ'_cont).intervalIntegrable t₁ t)
      (((hlogD_int.add hAψ'_int).add hKψ'_int).congr fun u _ ↦ by simp only [g]; ring)
      fun u hu ↦ mul_le_mul_of_nonneg_right (hg_ge u hu) (hψ'_nn u hu)
  have hlhs_eq : ∫ u in t₁..t, g t * ψ' u = g t * ψ t := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hψ_deriv u)
        (hψ'_cont.intervalIntegrable t₁ t), hψ_t₁, sub_zero]
  have hrhs_split : ∫ u in t₁..t, g u * ψ' u =
      (∫ u in t₁..t, N.logDensityDeriv u * ψ' u) +
        (∫ u in t₁..t, A u * ψ' u) + (∫ u in t₁..t, (K * u) * ψ' u) := by
    have hfun : (fun u ↦ g u * ψ' u) =
        fun u ↦ (N.logDensityDeriv u * ψ' u + A u * ψ' u) + (K * u) * ψ' u := by
      ext u; simp only [g]; ring
    rw [hfun, intervalIntegral.integral_add (hlogD_int.add hAψ'_int) hKψ'_int,
      intervalIntegral.integral_add hlogD_int hAψ'_int]
  -- Swap the double integral `∫ A(u) ψ'(u)`
  have hA_swap : ∫ u in t₁..t, A u * ψ' u =
      A t * ψ t - ∫ u in t₁..t, (N.logJacDeriv u ^ 2 / d) * ψ u := by
    rw [integral_mul_integral_swap ht₁t.le hsq_int (fun u _ ↦ hψ_deriv u) hψ'_cont.continuousOn]
    have h1 : (fun v ↦ (N.logJacDeriv v ^ 2 / d) * (ψ t - ψ v)) =
        fun v ↦ (N.logJacDeriv v ^ 2 / d) * ψ t - (N.logJacDeriv v ^ 2 / d) * ψ v := by
      ext v; ring
    rw [h1, intervalIntegral.integral_sub (hsq_int.mul_const _)
      (hsq_int.mul_continuousOn hψ_cont.continuousOn), intervalIntegral.integral_mul_const]
  -- Integrate `(K * u) * ψ' u` by parts
  have hK_ibp : ∫ u in t₁..t, (K * u) * ψ' u = K * t * ψ t - ∫ u in t₁..t, K * ψ u := by
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun u ↦ K * u) (v := ψ) (u' := fun _ ↦ K) (v' := ψ')
      (fun u _ ↦ by simpa using (hasDerivAt_id u).const_mul K)
      (fun u _ ↦ hψ_deriv u)
      (continuous_const.intervalIntegrable t₁ t)
      (hψ'_cont.intervalIntegrable t₁ t)
    simpa only [hψ_t₁, mul_zero, sub_zero] using h1
  -- Split `∫ N.logDensityDeriv u * ψ' u = ∫ θ ψ' - ∫ τ' ψ'`
  have hθψ'_int : IntervalIntegrable (fun u ↦ N.logJacDeriv u * ψ' u) volume t₁ t :=
    (N.intervalIntegrable_logJacDeriv ht₁ ht).mul_continuousOn hψ'_cont.continuousOn
  have hτ'ψ'_int : IntervalIntegrable (fun u ↦ N.distortionDeriv u * ψ' u) volume t₁ t :=
    ((N.continuousOn_distortionDeriv.mono hIcc).mul
      hψ'_cont.continuousOn).intervalIntegrable_of_Icc ht₁t.le
  have hlogD_split : ∫ u in t₁..t, N.logDensityDeriv u * ψ' u =
      (∫ u in t₁..t, N.logJacDeriv u * ψ' u) - ∫ u in t₁..t, N.distortionDeriv u * ψ' u := by
    have h1 : (fun u ↦ N.logDensityDeriv u * ψ' u) =
        fun u ↦ N.logJacDeriv u * ψ' u - N.distortionDeriv u * ψ' u := by
      ext u; simp only [FinslerNeedle.logDensityDeriv_def]; ring
    rw [h1, intervalIntegral.integral_sub hθψ'_int hτ'ψ'_int]
  -- Bound `- ∫ τ' ψ' ≤ 2 a ψ' t` via integration by parts
  have hτ_bound : -∫ u in t₁..t, N.distortionDeriv u * ψ' u ≤ 2 * a * ψ' t := by
    have hτ'_int : IntervalIntegrable N.distortionDeriv volume t₁ t :=
      (N.continuousOn_distortionDeriv.mono hIcc).intervalIntegrable_of_Icc ht₁t.le
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := ψ') (v := N.distortion) (u' := ψ'') (v' := N.distortionDeriv)
      (fun u _ ↦ hψ'_deriv u)
      (fun u hu ↦ N.hasDerivAt_distortion (hIcc (by rwa [Set.uIcc_of_le ht₁t.le] at hu)))
      (hψ''_cont.intervalIntegrable t₁ t) hτ'_int
    have hcomm : ∫ u in t₁..t, N.distortionDeriv u * ψ' u =
        ∫ u in t₁..t, ψ' u * N.distortionDeriv u :=
      intervalIntegral.integral_congr fun u _ ↦ mul_comm _ _
    have hτψ''_le : ∫ u in t₁..t, ψ'' u * N.distortion u ≤ ∫ u in t₁..t, ψ'' u * a := by
      refine intervalIntegral.integral_mono_on ht₁t.le
        ((hψ''_cont.continuousOn.mul
          (N.continuousOn_distortion.mono hIcc)).intervalIntegrable_of_Icc ht₁t.le)
        ((hψ''_cont.mul continuous_const).intervalIntegrable t₁ t)
        fun u hu ↦ mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hdist u (hIcc hu)))
          (hψ''_nn u hu)
    have hψ''_int : ∫ u in t₁..t, ψ'' u * a = a * ψ' t := by
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hψ'_deriv u)
          (hψ''_cont.intervalIntegrable t₁ t), hψ'_t₁, sub_zero, mul_comm]
    have hneg_t : -N.distortion t ≤ a := (neg_le_abs _).trans (hdist t ht)
    have hterm_t : -(ψ' t * N.distortion t) ≤ a * ψ' t := by
      have := mul_le_mul_of_nonneg_right hneg_t (hψ'_nn t (Set.right_mem_Icc.mpr ht₁t.le))
      linarith
    rw [hcomm, hibp, hψ'_t₁, zero_mul, sub_zero]
    linarith
  -- Bound `∫ (θ ψ' - (θ²/d) ψ - K ψ) ≤ (d / 2) * ψ' t` by completing the square
  have hθK_bound :
      (∫ u in t₁..t, N.logJacDeriv u * ψ' u) -
        (∫ u in t₁..t, (N.logJacDeriv u ^ 2 / d) * ψ u) -
        (∫ u in t₁..t, K * ψ u) ≤ (d / 2) * ψ' t := by
    have hcomb_eq :
        (∫ u in t₁..t, N.logJacDeriv u * ψ' u) -
          (∫ u in t₁..t, (N.logJacDeriv u ^ 2 / d) * ψ u) -
          (∫ u in t₁..t, K * ψ u) =
        ∫ u in t₁..t, (N.logJacDeriv u * ψ' u - (N.logJacDeriv u ^ 2 / d) * ψ u - K * ψ u) := by
      have h1 := hθψ'_int.sub (hsq_int.mul_continuousOn hψ_cont.continuousOn)
      have h2 : IntervalIntegrable (fun u ↦ K * ψ u) volume t₁ t :=
        (continuous_const.mul hψ_cont).intervalIntegrable t₁ t
      rw [← intervalIntegral.integral_sub hθψ'_int
        (hsq_int.mul_continuousOn hψ_cont.continuousOn), ← intervalIntegral.integral_sub h1 h2]
    rw [hcomb_eq]
    have hpt : ∀ u ∈ Set.Icc t₁ t,
        N.logJacDeriv u * ψ' u - (N.logJacDeriv u ^ 2 / d) * ψ u - K * ψ u ≤
          (d / 2) * ψ'' u := fun u hu ↦ by
      have hsq_nn : 0 ≤ (N.logJacDeriv u * modelSin κ (u - t₁) -
          d * modelCos κ (u - t₁)) ^ 2 / d := div_nonneg (sq_nonneg _) hd_pos.le
      have hK_step : -K * ψ u ≤ d * κ ^ 2 * ψ u :=
        mul_le_mul_of_nonneg_right hnegK_le (hψ_nn u hu)
      have hident : N.logJacDeriv u * ψ' u - (N.logJacDeriv u ^ 2 / d) * ψ u =
          d * modelCos κ (u - t₁) ^ 2 -
            (N.logJacDeriv u * modelSin κ (u - t₁) - d * modelCos κ (u - t₁)) ^ 2 / d := by
        simp only [ψ, ψ']; field_simp [hd_pos.ne']; ring
      have hψ''_eq : (d / 2) * ψ'' u =
          d * modelCos κ (u - t₁) ^ 2 + d * κ ^ 2 * ψ u := by
        simp only [ψ, ψ'']; ring
      linarith
    have hle := intervalIntegral.integral_mono_on ht₁t.le
      ((hθψ'_int.sub (hsq_int.mul_continuousOn hψ_cont.continuousOn)).sub
        ((continuous_const.mul hψ_cont).intervalIntegrable t₁ t))
      ((continuous_const.mul hψ''_cont).intervalIntegrable t₁ t) hpt
    have hrhs_eval : ∫ u in t₁..t, (d / 2) * ψ'' u = (d / 2) * ψ' t := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hψ'_deriv u)
          (hψ''_cont.intervalIntegrable t₁ t), hψ'_t₁, sub_zero]
    exact hle.trans_eq hrhs_eval
  -- Combine all bounds and divide by `ψ t = sn_κ(t - t₁)^2 > 0`
  have hmain : N.logDensityDeriv t * ψ t ≤ (d / 2 + 2 * a) * ψ' t := by
    have h1 : g t * ψ t ≤
        (∫ u in t₁..t, N.logJacDeriv u * ψ' u) - (∫ u in t₁..t, N.distortionDeriv u * ψ' u) +
          (A t * ψ t - ∫ u in t₁..t, (N.logJacDeriv u ^ 2 / d) * ψ u) +
          (K * t * ψ t - ∫ u in t₁..t, K * ψ u) := by
      linarith [hint_le, hlhs_eq, hrhs_split, hA_swap, hK_ibp, hlogD_split]
    have hg_def : g t * ψ t = N.logDensityDeriv t * ψ t + A t * ψ t + K * t * ψ t := by
      simp only [g]; ring
    linarith
  have hsn_pos : 0 < modelSin κ (t - t₁) := modelSin_pos hκ_nn (sub_pos.mpr ht₁t)
  have hψt_pos : 0 < ψ t := sq_pos_of_pos hsn_pos
  have hdiv := div_le_div_of_nonneg_right hmain hψt_pos.le
  refine (le_of_eq ?_).trans (hdiv.trans_eq ?_)
  · field_simp [hψt_pos.ne']
  · simp only [ψ, ψ']; field_simp [hsn_pos.ne']; ring

/-- **Monotonicity of `h(t) / sn_κ(t - t₀)^(n - 1 + 4a)`** along a Finsler needle (`2 ≤ n`,
`Ric_∞ ≥ K`, `|τ| ≤ a`): whenever `t₀ < s ≤ t` and `(t₀, t] ⊆ N.domain`,
`h(t) / sn_κ(t - t₀)^(n - 1 + 4a) ≤ h(s) / sn_κ(s - t₀)^(n - 1 + 4a)`. -/
theorem FinslerNeedle.density_div_modelSin_antitoneOn (hn : 2 ≤ n)
    (N : FinslerNeedle n F 𝔪 K) {a : ℝ} (ha : 0 ≤ a)
    (hdist : ∀ t ∈ N.domain, |N.distortion t| ≤ a)
    {t₀ s t : ℝ} (ht₀s : t₀ < s) (hst : s ≤ t)
    (hsub : Set.Ioc t₀ t ⊆ N.domain) :
    N.density t / modelSin (Real.sqrt (|K| / ((n : ℝ) - 1))) (t - t₀) ^ ((n : ℝ) - 1 + 4 * a) ≤
      N.density s /
        modelSin (Real.sqrt (|K| / ((n : ℝ) - 1))) (s - t₀) ^ ((n : ℝ) - 1 + 4 * a) := by
  set d : ℝ := (n : ℝ) - 1
  set p : ℝ := d + 4 * a
  set κ : ℝ := Real.sqrt (|K| / d)
  have hκ_nn : 0 ≤ κ := Real.sqrt_nonneg _
  have hs_dom : s ∈ N.domain := hsub ⟨ht₀s, hst⟩
  have ht_dom : t ∈ N.domain := hsub ⟨ht₀s.trans_le hst, le_rfl⟩
  -- For any `t₁ ∈ (t₀, s)`, integrate `logDensityDeriv_le_modelCot` over `[s, t]`
  have hlog_step : ∀ t₁ ∈ Set.Ioo t₀ s,
      Real.log (N.density t) - Real.log (N.density s) ≤
        p * (Real.log (modelSin κ (t - t₁)) - Real.log (modelSin κ (s - t₁))) := by
    intro t₁ ht₁
    have ht₁_dom : t₁ ∈ N.domain := hsub ⟨ht₁.1, ht₁.2.le.trans hst⟩
    have hsn_pos : ∀ u ∈ Set.Icc s t, 0 < modelSin κ (u - t₁) := fun u hu ↦
      modelSin_pos hκ_nn (by linarith [ht₁.2, hu.1])
    have hderiv_log : ∀ u ∈ Set.uIcc s t,
        HasDerivAt (fun x ↦ p * Real.log (modelSin κ (x - t₁)))
          (p * (modelCos κ (u - t₁) / modelSin κ (u - t₁))) u := fun u hu ↦ by
      rw [Set.uIcc_of_le hst] at hu
      have h1 : HasDerivAt (fun x ↦ modelSin κ (x - t₁)) (modelCos κ (u - t₁)) u := by
        simpa [Function.comp_def] using
          (hasDerivAt_modelSin κ (u - t₁)).comp u ((hasDerivAt_id u).sub_const t₁)
      exact (h1.log (hsn_pos u hu).ne').const_mul p
    have hrhs_cont : ContinuousOn (fun u ↦ p * (modelCos κ (u - t₁) / modelSin κ (u - t₁)))
        (Set.Icc s t) :=
      continuousOn_const.mul
        (((continuous_modelCos κ).comp (continuous_id.sub continuous_const)).continuousOn.div
          (((continuous_modelSin κ).comp (continuous_id.sub continuous_const)).continuousOn)
          fun u hu ↦ (hsn_pos u hu).ne')
    have hlogD_ii : IntervalIntegrable N.logDensityDeriv volume s t := by
      have hfun : N.logDensityDeriv = fun u ↦ N.logJacDeriv u - N.distortionDeriv u := by
        ext u; exact FinslerNeedle.logDensityDeriv_def N u
      rw [hfun]
      exact (N.intervalIntegrable_logJacDeriv hs_dom ht_dom).sub
        ((N.continuousOn_distortionDeriv.mono (N.convex_domain.ordConnected.out hs_dom ht_dom))
          |>.intervalIntegrable_of_Icc hst)
    have hle := intervalIntegral.integral_mono_on hst hlogD_ii
      (hrhs_cont.intervalIntegrable_of_Icc hst)
      fun u hu ↦ N.logDensityDeriv_le_modelCot hn ha hdist ht₁_dom
        (hsub ⟨ht₀s.trans_le hu.1, hu.2⟩) (ht₁.2.trans_le hu.1)
    rw [← N.log_density_sub hs_dom ht_dom] at hle
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_log
      (hrhs_cont.intervalIntegrable_of_Icc hst)
    linarith
  -- Let `t₁ ↓ t₀`
  have hlog_lim : Real.log (N.density t) - Real.log (N.density s) ≤
      p * (Real.log (modelSin κ (t - t₀)) - Real.log (modelSin κ (s - t₀))) := by
    let seq : ℕ → ℝ := fun k ↦ t₀ + (s - t₀) / ((k : ℝ) + 2)
    have hseq_mem : ∀ k : ℕ, seq k ∈ Set.Ioo t₀ s := fun k ↦ by
      have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hgt1 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      refine ⟨by simp only [seq]; linarith [div_pos (sub_pos.mpr ht₀s) hpos], ?_⟩
      simp only [seq]
      have : (s - t₀) / ((k : ℝ) + 2) < s - t₀ :=
        (div_lt_iff₀ hpos).mpr (by nlinarith [sub_pos.mpr ht₀s])
      linarith
    have hseq_tend : Tendsto seq atTop (𝓝 t₀) := by
      have hinv : Tendsto (fun k : ℕ ↦ (s - t₀) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq] using tendsto_const_nhds.add hinv
    have hsn_t_pos : 0 < modelSin κ (t - t₀) := modelSin_pos hκ_nn (by linarith)
    have hsn_s_pos : 0 < modelSin κ (s - t₀) := modelSin_pos hκ_nn (by linarith)
    have htend : Tendsto
        (fun k : ℕ ↦ p * (Real.log (modelSin κ (t - seq k)) - Real.log (modelSin κ (s - seq k))))
        atTop (𝓝 (p * (Real.log (modelSin κ (t - t₀)) - Real.log (modelSin κ (s - t₀))))) := by
      refine tendsto_const_nhds.mul ?_
      refine (Real.continuousAt_log hsn_t_pos.ne' |>.tendsto.comp ?_).sub
        (Real.continuousAt_log hsn_s_pos.ne' |>.tendsto.comp ?_)
      · exact ((continuous_modelSin κ).continuousAt.tendsto.comp
          (tendsto_const_nhds.sub hseq_tend))
      · exact ((continuous_modelSin κ).continuousAt.tendsto.comp
          (tendsto_const_nhds.sub hseq_tend))
    exact ge_of_tendsto htend (Eventually.of_forall fun k ↦ hlog_step (seq k) (hseq_mem k))
  -- Exponentiate to convert the logarithmic bound to the ratio bound
  have hsn_t_pos : 0 < modelSin κ (t - t₀) := modelSin_pos hκ_nn (by linarith)
  have hsn_s_pos : 0 < modelSin κ (s - t₀) := modelSin_pos hκ_nn (by linarith)
  have hpow_t_pos : 0 < modelSin κ (t - t₀) ^ p := Real.rpow_pos_of_pos hsn_t_pos p
  have hpow_s_pos : 0 < modelSin κ (s - t₀) ^ p := Real.rpow_pos_of_pos hsn_s_pos p
  have hexp := Real.exp_le_exp.mpr hlog_lim
  rw [Real.exp_sub, Real.exp_log (N.density_pos ht_dom), Real.exp_log (N.density_pos hs_dom),
    mul_sub, Real.exp_sub, mul_comm p, ← Real.rpow_def_of_pos hsn_t_pos,
    mul_comm p, ← Real.rpow_def_of_pos hsn_s_pos] at hexp
  rw [div_le_div_iff₀ hpow_t_pos hpow_s_pos]
  rw [div_le_div_iff₀ (N.density_pos hs_dom) hpow_s_pos] at hexp
  linarith

/-- **Gromov integral ratio comparison** in `ℝ≥0∞`: if `f v * g u ≤ f u * g v` for all
`u ∈ (0, r)` and `v ∈ (r, R)`, then `(∫_0^R f) * (∫_0^r g) ≤ (∫_0^r f) * (∫_0^R g)`. -/
theorem gromov_integral_ratio_le {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf_nn : ∀ u ∈ Set.Ioo 0 R, 0 ≤ f u) (hg_nn : ∀ u ∈ Set.Ioo 0 R, 0 ≤ g u)
    (hmono : ∀ u ∈ Set.Ioo 0 r, ∀ v ∈ Set.Ioo r R, f v * g u ≤ f u * g v) :
    (∫⁻ v in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (f v)) *
        (∫⁻ u in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (g u)) ≤
      (∫⁻ u in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (f u)) *
        (∫⁻ v in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (g v)) := by
  have hsplit : ∀ h : ℝ → ℝ≥0∞,
      ∫⁻ x in Set.Ioo (0 : ℝ) R, h x =
        (∫⁻ x in Set.Ioo (0 : ℝ) r, h x) + ∫⁻ x in Set.Ioo r R, h x := fun h ↦ by
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) r) (Set.Ico r R) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
    have hu : Set.Ioo (0 : ℝ) R = Set.Ioo (0 : ℝ) r ∪ Set.Ico r R := by
      ext x; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ico]
      constructor
      · intro ⟨h1, h2⟩
        rcases lt_or_ge x r with hlt | hge
        · exact Or.inl ⟨h1, hlt⟩
        · exact Or.inr ⟨hge, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans_le hrR⟩
        · exact ⟨hr.trans_le h1, h2⟩
    have hae : (Set.Ico r R : Set ℝ) =ᵐ[volume] Set.Ioo r R := Ioo_ae_eq_Ico.symm
    rw [hu, Measure.restrict_union hdisj measurableSet_Ico, lintegral_add_measure,
      setLIntegral_congr hae]
  rw [hsplit, hsplit, add_mul, mul_add]
  refine add_le_add le_rfl ?_
  have hlhs : (∫⁻ v in Set.Ioo r R, ENNReal.ofReal (f v)) *
        (∫⁻ u in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (g u)) =
      ∫⁻ v in Set.Ioo r R, ∫⁻ u in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (f v * g u) := by
    rw [← lintegral_mul_const _ (f := fun v ↦ ENNReal.ofReal (f v))
      (ENNReal.measurable_ofReal.comp hf)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
    rw [← lintegral_const_mul _ (f := fun u ↦ ENNReal.ofReal (g u))
      (ENNReal.measurable_ofReal.comp hg)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    rw [ENNReal.ofReal_mul (hf_nn v ⟨hr.trans hv.1, hv.2⟩)]
  have hrhs : (∫⁻ u in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (f u)) *
        (∫⁻ v in Set.Ioo r R, ENNReal.ofReal (g v)) =
      ∫⁻ v in Set.Ioo r R, ∫⁻ u in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (f u * g v) := by
    rw [mul_comm, ← lintegral_mul_const _ (f := fun v ↦ ENNReal.ofReal (g v))
      (ENNReal.measurable_ofReal.comp hg)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
    rw [← lintegral_const_mul _ (f := fun u ↦ ENNReal.ofReal (f u))
      (ENNReal.measurable_ofReal.comp hf)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    rw [mul_comm (f u), ENNReal.ofReal_mul (hg_nn v ⟨hr.trans hv.1, hv.2⟩)]
  rw [hlhs, hrhs]
  refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun v hv ↦ ?_)
  refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun u hu ↦ ?_)
  exact ENNReal.ofReal_le_ofReal (hmono u hu v hv)

/-- **Hyperbolic model integral ratio bound**: for `κ ≥ 0`, `p ≥ 0`, `0 < r ≤ R`,
`∫_0^R sn_κ(u)^p du ≤ (R / r)^(p + 1) * exp(R * (p + 1) * κ) * ∫_0^r sn_κ(u)^p du`. -/
theorem modelSin_integral_ratio_le {κ p r R : ℝ} (hκ : 0 ≤ κ) (hp : 0 ≤ p)
    (hr : 0 < r) (hrR : r ≤ R) :
    ∫⁻ u in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (modelSin κ u ^ p) ≤
      ENNReal.ofReal ((R / r) ^ (p + 1) * Real.exp (R * (p + 1) * κ)) *
        ∫⁻ u in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (modelSin κ u ^ p) := by
  have hR_pos : 0 < R := hr.trans_le hrR
  have hc_pos : 0 < R / r := div_pos hR_pos hr
  have hmeas_g : Measurable (fun u : ℝ ↦ ENNReal.ofReal (u ^ p)) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const p)
  -- Exact power scaling: `∫_0^R u^p du = (R / r)^(p + 1) * ∫_0^r u^p du`
  have hpow_scale :
      ∫⁻ u in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (u ^ p) =
        ENNReal.ofReal ((R / r) ^ (p + 1)) *
          ∫⁻ u in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (u ^ p) := by
    have hpre : (fun u : ℝ ↦ (R / r) * u) ⁻¹' Set.Ioo (0 : ℝ) R = Set.Ioo (0 : ℝ) r := by
      ext u; simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨pos_of_mul_pos_right h1 hc_pos.le, ?_⟩
        have h3 := (mul_lt_mul_iff_right₀ hr).mpr h2
        field_simp [hr.ne'] at h3
        exact h3
      · intro ⟨h1, h2⟩
        refine ⟨mul_pos hc_pos h1, ?_⟩
        calc (R / r) * u < (R / r) * r := mul_lt_mul_of_pos_left h2 hc_pos
          _ = R := div_mul_cancel₀ R hr.ne'
    have hchange :
        ∫⁻ u in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (u ^ p) =
          ENNReal.ofReal (R / r) *
            ∫⁻ u in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (((R / r) * u) ^ p) := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      have hmap : Measure.map (fun u : ℝ ↦ (R / r) * u) volume =
          ENNReal.ofReal (R / r)⁻¹ • (volume : Measure ℝ) := by
        simpa [abs_of_pos (div_pos hr hR_pos),
          Real.eNorm_eq_ofReal (inv_nonneg.mpr hc_pos.le)] using
          Real.map_volume_mul_left hc_pos.ne'
      have h1 := lintegral_map (μ := (volume : Measure ℝ))
        (hmeas_g.indicator (s := Set.Ioo (0 : ℝ) R) measurableSet_Ioo)
        (measurable_const_mul (R / r))
      rw [hmap, lintegral_smul_measure] at h1
      have hcomp : (fun u : ℝ ↦ (Set.Ioo (0 : ℝ) R).indicator
            (fun x ↦ ENNReal.ofReal (x ^ p)) ((R / r) * u)) =
          (Set.Ioo (0 : ℝ) r).indicator (fun u ↦ ENNReal.ofReal (((R / r) * u) ^ p)) := by
        ext u
        by_cases hu : u ∈ Set.Ioo (0 : ℝ) r
        · have hmem : (R / r) * u ∈ Set.Ioo (0 : ℝ) R := by rwa [← hpre] at hu
          simp [Set.indicator_of_mem hu, Set.indicator_of_mem hmem]
        · have hnot : (R / r) * u ∉ Set.Ioo (0 : ℝ) R := by rwa [← hpre] at hu
          simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem hnot]
      rw [hcomp] at h1
      have hmul := congr_arg (ENNReal.ofReal (R / r) * ·) h1
      rw [smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hc_pos.le, mul_inv_cancel₀ hc_pos.ne',
        ENNReal.ofReal_one, one_mul] at hmul
      exact hmul
    rw [hchange]
    have hfactor :
        ∫⁻ u in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (((R / r) * u) ^ p) =
          ENNReal.ofReal ((R / r) ^ p) *
            ∫⁻ u in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (u ^ p) := by
      rw [← lintegral_const_mul _ hmeas_g]
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      rw [Real.mul_rpow hc_pos.le hu.1.le,
        ENNReal.ofReal_mul (Real.rpow_nonneg hc_pos.le p)]
    rw [hfactor, ← mul_assoc, ← ENNReal.ofReal_mul hc_pos.le,
      Real.rpow_add hc_pos, Real.rpow_one, mul_comm ((R / r) ^ p)]
  -- Compare `sn_κ(u)^p` to `u^p` on `(0, R)` and `(0, r)`
  have hupper :
      ∫⁻ u in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (modelSin κ u ^ p) ≤
        ENNReal.ofReal (Real.exp (R * (p + 1) * κ)) *
          ∫⁻ u in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (u ^ p) := by
    rw [← lintegral_const_mul _ hmeas_g]
    refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun u hu ↦ ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : modelSin κ u ≤ u * Real.exp (κ * R) :=
      (modelSin_le_mul_exp hκ hu.1.le).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2.le hκ))
          hu.1.le)
    have h2 : modelSin κ u ^ p ≤ (u * Real.exp (κ * R)) ^ p :=
      Real.rpow_le_rpow (modelSin_nonneg hκ hu.1.le) h1 hp
    rw [Real.mul_rpow hu.1.le (Real.exp_pos _).le, ← Real.exp_mul, mul_comm (u ^ p)] at h2
    have hexp_le : Real.exp (κ * R * p) ≤ Real.exp (R * (p + 1) * κ) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hR_pos.le hκ])
    exact h2.trans (mul_le_mul_of_nonneg_right hexp_le (Real.rpow_nonneg hu.1.le p))
  have hlower :
      ∫⁻ u in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (u ^ p) ≤
        ∫⁻ u in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (modelSin κ u ^ p) := by
    refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun u hu ↦ ?_)
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hu.1.le (le_modelSin hκ hu.1.le) hp)
  calc ∫⁻ u in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (modelSin κ u ^ p)
      ≤ ENNReal.ofReal (Real.exp (R * (p + 1) * κ)) *
          ∫⁻ u in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (u ^ p) := hupper
    _ = ENNReal.ofReal (Real.exp (R * (p + 1) * κ)) *
          (ENNReal.ofReal ((R / r) ^ (p + 1)) *
            ∫⁻ u in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (u ^ p)) := by rw [hpow_scale]
    _ = ENNReal.ofReal ((R / r) ^ (p + 1) * Real.exp (R * (p + 1) * κ)) *
          ∫⁻ u in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (u ^ p) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm (Real.exp _)]
    _ ≤ ENNReal.ofReal ((R / r) ^ (p + 1) * Real.exp (R * (p + 1) * κ)) *
          ∫⁻ u in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (modelSin κ u ^ p) :=
        mul_le_mul_of_nonneg_left hlower zero_le

/-- **One-dimensional forward ray volume comparison** along a Finsler needle (`2 ≤ n`, `Ric_∞ ≥ K`,
`|τ| ≤ a`): for any base parameter `t₀ : ℝ` such that every `t ∈ N.domain` with `t > t₀` satisfies
`(t₀, t) ⊆ N.domain`, and any radii `0 < r ≤ R`,
`μ(I ∩ (t₀, t₀ + R)) ≤ (R / r)^(n + 4a) * exp(R * (n + 4a) * √(|K| / (n - 1))) *`
`μ(I ∩ (t₀, t₀ + r))`. -/
theorem FinslerNeedle.forward_ray_volume_comparison (hn : 2 ≤ n)
    (N : FinslerNeedle n F 𝔪 K) {a : ℝ} (ha : 0 ≤ a)
    (hdist : ∀ t ∈ N.domain, |N.distortion t| ≤ a)
    (t₀ : ℝ) (hdom : ∀ t ∈ N.domain, t₀ < t → Set.Ioo t₀ t ⊆ N.domain)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    N.paramMeasure (N.domain ∩ Set.Ioo t₀ (t₀ + R)) ≤
      ENNReal.ofReal ((R / r) ^ ((n : ℝ) + 4 * a) *
        Real.exp (R * ((n : ℝ) + 4 * a) * Real.sqrt (|K| / ((n : ℝ) - 1)))) *
        N.paramMeasure (N.domain ∩ Set.Ioo t₀ (t₀ + r)) := by
  classical
  set d : ℝ := (n : ℝ) - 1
  set p : ℝ := d + 4 * a
  set κ : ℝ := Real.sqrt (|K| / d)
  have hκ_nn : 0 ≤ κ := Real.sqrt_nonneg _
  have hp_nn : 0 ≤ p := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hp_add_one : p + 1 = (n : ℝ) + 4 * a := by simp only [p, d]; ring
  let D : Set ℝ := (fun u : ℝ ↦ t₀ + u) ⁻¹' N.domain
  have hD_open : IsOpen D := N.isOpen_domain.preimage (continuous_const.add continuous_id)
  let f : ℝ → ℝ := fun u ↦ if u ∈ D then N.density (t₀ + u) else 0
  let g : ℝ → ℝ := fun u ↦ modelSin κ u ^ p
  have hf_meas : Measurable f := by
    refine measurable_of_isOpen fun U hU ↦ ?_
    have hcont : ContinuousOn (fun u ↦ N.density (t₀ + u)) D :=
      N.continuousOn_density.comp (continuous_const.add continuous_id).continuousOn Subset.rfl
    have hpre_eq : f ⁻¹' U = (D ∩ (fun u ↦ N.density (t₀ + u)) ⁻¹' U) ∪
        (if (0 : ℝ) ∈ U then Dᶜ else ∅) := by
      ext u
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, f]
      by_cases hu : u ∈ D
      · simp [hu]
      · by_cases h0 : (0 : ℝ) ∈ U <;> simp [hu, h0]
    rw [hpre_eq]
    refine (hcont.isOpen_inter_preimage hD_open hU).measurableSet.union ?_
    split_ifs
    · exact hD_open.measurableSet.compl
    · exact MeasurableSet.empty
  have hg_meas : Measurable g := ((continuous_modelSin κ).measurable).pow_const p
  have hf_nn : ∀ u ∈ Set.Ioo 0 R, 0 ≤ f u := fun u _ ↦ by
    simp only [f]; split_ifs with h
    · exact (N.density_pos h).le
    · exact le_rfl
  have hg_nn : ∀ u ∈ Set.Ioo 0 R, 0 ≤ g u := fun u hu ↦
    Real.rpow_nonneg (modelSin_nonneg hκ_nn hu.1.le) p
  have hmono : ∀ u ∈ Set.Ioo 0 r, ∀ v ∈ Set.Ioo r R, f v * g u ≤ f u * g v := fun u hu v hv ↦ by
    simp only [f]
    by_cases hv_dom : v ∈ D
    · have hu_dom : u ∈ D :=
        hdom (t₀ + v) hv_dom (by linarith [hr, hv.1]) ⟨by linarith [hu.1], by linarith [hu.2, hv.1]⟩
      rw [ite_eq_left hv_dom, ite_eq_left hu_dom]
      have hsub : Set.Ioc t₀ (t₀ + v) ⊆ N.domain := fun x hx ↦ by
        rcases eq_or_lt_of_le hx.2 with rfl | hlt
        · exact hv_dom
        · exact hdom (t₀ + v) hv_dom (by linarith [hr, hv.1]) ⟨hx.1, hlt⟩
      have hant := N.density_div_modelSin_antitoneOn hn ha hdist (s := t₀ + u) (t := t₀ + v)
        (by linarith [hu.1]) (by linarith [hu.2, hv.1]) hsub
      simp only [add_sub_cancel_left] at hant
      have hgu_pos : 0 < g u := Real.rpow_pos_of_pos (modelSin_pos hκ_nn hu.1) p
      have hgv_pos : 0 < g v := Real.rpow_pos_of_pos (modelSin_pos hκ_nn (hr.trans hv.1)) p
      exact (div_le_div_iff₀ hgv_pos hgu_pos).mp hant
    · rw [ite_eq_right hv_dom, zero_mul]
      have hfu_nn : 0 ≤ if u ∈ D then N.density (t₀ + u) else 0 := by
        split_ifs with h
        · exact (N.density_pos h).le
        · exact le_rfl
      exact mul_nonneg hfu_nn (Real.rpow_nonneg (modelSin_nonneg hκ_nn (hr.trans hv.1).le) p)
  have hshift : ∀ ρ : ℝ,
      N.paramMeasure (N.domain ∩ Set.Ioo t₀ (t₀ + ρ)) =
        ∫⁻ u in Set.Ioo (0 : ℝ) ρ, ENNReal.ofReal (f u) := fun ρ ↦ by
    rw [N.paramMeasure_apply (N.isOpen_domain.measurableSet.inter measurableSet_Ioo),
      Set.inter_comm (N.domain ∩ _), ← Set.inter_assoc, Set.inter_self,
      ← lintegral_indicator (N.isOpen_domain.measurableSet.inter measurableSet_Ioo),
      ← lintegral_indicator measurableSet_Ioo]
    rw [← lintegral_add_left_eq_self _ t₀]
    congr 1; ext u
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) ρ
    · have hmem : t₀ + u ∈ Set.Ioo t₀ (t₀ + ρ) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      by_cases hdom_u : u ∈ D
      · have hmem' : t₀ + u ∈ N.domain ∩ Set.Ioo t₀ (t₀ + ρ) := ⟨hdom_u, hmem⟩
        simp [Set.indicator_of_mem hu, Set.indicator_of_mem hmem', f, hdom_u]
      · have hnot' : t₀ + u ∉ N.domain ∩ Set.Ioo t₀ (t₀ + ρ) := fun h ↦ hdom_u h.1
        simp [Set.indicator_of_mem hu, Set.indicator_of_notMem hnot', f, hdom_u]
    · have hnot : t₀ + u ∉ Set.Ioo t₀ (t₀ + ρ) := fun ⟨h1, h2⟩ ↦
        hu ⟨by linarith, by linarith⟩
      have hnot' : t₀ + u ∉ N.domain ∩ Set.Ioo t₀ (t₀ + ρ) := fun h ↦ hnot h.2
      simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem hnot']
  rw [hshift R, hshift r]
  have hgr := gromov_integral_ratio_le hr hrR hf_meas hg_meas hf_nn hg_nn hmono
  have hmod := modelSin_integral_ratio_le hκ_nn hp_nn hr hrR
  rw [hp_add_one] at hmod
  -- Cancel the strictly positive finite factor `∫_0^r g(u) du`
  set Ig_r := ∫⁻ u in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (g u)
  have hIg_pos : 0 < Ig_r := by
    have hsub : Set.Ioo (r / 4) (3 * r / 4) ⊆ Set.Ioo (0 : ℝ) r :=
      fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hlow : ∀ u ∈ Set.Ioo (r / 4) (3 * r / 4),
        ENNReal.ofReal ((r / 4) ^ p) ≤ ENNReal.ofReal (g u) := fun u hu ↦
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by linarith)
        ((by linarith [hu.1] : r / 4 ≤ u).trans (le_modelSin hκ_nn (by linarith [hu.1]))) hp_nn)
    have h1 : ENNReal.ofReal ((r / 4) ^ p) * volume (Set.Ioo (r / 4) (3 * r / 4)) ≤ Ig_r := by
      calc ENNReal.ofReal ((r / 4) ^ p) * volume (Set.Ioo (r / 4) (3 * r / 4))
          = ∫⁻ _ in Set.Ioo (r / 4) (3 * r / 4), ENNReal.ofReal ((r / 4) ^ p) := by
              rw [setLIntegral_const]
        _ ≤ ∫⁻ u in Set.Ioo (r / 4) (3 * r / 4), ENNReal.ofReal (g u) :=
              setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hlow)
        _ ≤ Ig_r := lintegral_mono_set hsub
    have hvol_pos : 0 < volume (Set.Ioo (r / 4) (3 * r / 4)) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
    exact lt_of_lt_of_le (ENNReal.mul_pos
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by linarith) p)).ne' hvol_pos.ne') h1
  have hIg_fin : Ig_r ≠ ⊤ := by
    have hbd : ∀ u ∈ Set.Ioo (0 : ℝ) r,
        ENNReal.ofReal (g u) ≤ ENNReal.ofReal ((r * Real.exp (κ * r)) ^ p) := fun u hu ↦ by
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (modelSin_nonneg hκ_nn hu.1.le) ?_ hp_nn)
      exact (modelSin_le_mul_exp hκ_nn hu.1.le).trans
        (mul_le_mul hu.2.le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2.le hκ_nn))
          (Real.exp_pos _).le hr.le)
    have hle : Ig_r ≤ ENNReal.ofReal ((r * Real.exp (κ * r)) ^ p) * volume (Set.Ioo (0 : ℝ) r) := by
      calc Ig_r ≤ ∫⁻ _ in Set.Ioo (0 : ℝ) r, ENNReal.ofReal ((r * Real.exp (κ * r)) ^ p) :=
            setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hbd)
        _ = ENNReal.ofReal ((r * Real.exp (κ * r)) ^ p) * volume (Set.Ioo (0 : ℝ) r) := by
            rw [setLIntegral_const]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) hle
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hcomb : (∫⁻ v in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (f v)) * Ig_r ≤
      (ENNReal.ofReal ((R / r) ^ ((n : ℝ) + 4 * a) *
          Real.exp (R * ((n : ℝ) + 4 * a) * κ)) *
        ∫⁻ u in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (f u)) * Ig_r := by
    calc (∫⁻ v in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (f v)) * Ig_r
        ≤ (∫⁻ u in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (f u)) *
            ∫⁻ v in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (g v) := hgr
      _ ≤ (∫⁻ u in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (f u)) *
            (ENNReal.ofReal ((R / r) ^ ((n : ℝ) + 4 * a) *
              Real.exp (R * ((n : ℝ) + 4 * a) * κ)) * Ig_r) :=
            mul_le_mul_of_nonneg_left hmod zero_le
      _ = (ENNReal.ofReal ((R / r) ^ ((n : ℝ) + 4 * a) *
            Real.exp (R * ((n : ℝ) + 4 * a) * κ)) *
          ∫⁻ u in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (f u)) * Ig_r := by ring
  have hmul_inv := mul_le_mul_of_nonneg_right hcomb (show (0 : ℝ≥0∞) ≤ Ig_r⁻¹ from zero_le)
  rwa [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hIg_pos.ne' hIg_fin, mul_one, mul_one] at
    hmul_inv

end NeedleRiccatiComparison

/-! ### 3. Metric-Measure Auxiliary Lemmas -/

section MetricMeasureAuxiliaries

/-- **Arbitrarily large radii with arbitrarily small forward difference quotients**: for any
monotone function `ψ : ℝ → ℝ` bounded above by `C`, any `η > 0`, and any `R₀ : ℝ`, there exist
`R ≥ R₀` and `δ > 0` such that `ψ (R + ε) - ψ R ≤ η * ε` for all `ε ∈ (0, δ)`. -/
theorem exists_ge_eventually_slope_le {ψ : ℝ → ℝ} (hmono : Monotone ψ) {C : ℝ}
    (hbdd : ∀ R : ℝ, ψ R ≤ C) {η : ℝ} (hη : 0 < η) (R₀ : ℝ) :
    ∃ R ≥ R₀, ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, ψ (R + ε) - ψ R ≤ η * ε := by
  by_contra hcontra
  push Not at hcontra
  -- Choose `R₁ > R₀` so large that `η * (R₁ - R₀) > C - ψ R₀`
  set R₁ := R₀ + max 1 ((C - ψ R₀ + 1) / η)
  have hR₀R₁ : R₀ < R₁ := by
    have : (1 : ℝ) ≤ max 1 ((C - ψ R₀ + 1) / η) := le_max_left _ _
    linarith
  have hR₁_big : C < ψ R₀ + η * (R₁ - R₀) := by
    have h1 : (C - ψ R₀ + 1) / η ≤ R₁ - R₀ := by
      simp only [R₁, add_sub_cancel_left]; exact le_max_right _ _
    have h2 : C - ψ R₀ + 1 ≤ η * (R₁ - R₀) := (div_le_iff₀' hη).mp h1
    linarith
  let S : Set ℝ := {t ∈ Set.Icc R₀ R₁ | ψ R₀ + η * (t - R₀) ≤ ψ t}
  have hS_ne : S.Nonempty := ⟨R₀, ⟨le_rfl, hR₀R₁.le⟩, by simp⟩
  have hS_bdd : BddAbove S := ⟨R₁, fun _ ht ↦ ht.1.2⟩
  set tStar := sSup S
  have htStar_ge : R₀ ≤ tStar := le_csSup hS_bdd ⟨⟨le_rfl, hR₀R₁.le⟩, by simp⟩
  have htStar_le : tStar ≤ R₁ := csSup_le hS_ne fun _ ht ↦ ht.1.2
  have htStar_mem : tStar ∈ S := by
    refine ⟨⟨htStar_ge, htStar_le⟩, ?_⟩
    by_contra hlt
    push Not at hlt
    set gap := (ψ R₀ + η * (tStar - R₀) - ψ tStar) / (2 * η)
    have hgap_pos : 0 < gap := div_pos (by linarith) (by positivity)
    obtain ⟨t, htS, hgt⟩ := exists_lt_of_lt_csSup hS_ne (by linarith : tStar - gap < tStar)
    have htle : t ≤ tStar := le_csSup hS_bdd htS
    have hψ_le : ψ t ≤ ψ tStar := hmono htle
    have h1 : η * (tStar - t) < η * gap := mul_lt_mul_of_pos_left (by linarith) hη
    have h2 : η * gap = (ψ R₀ + η * (tStar - R₀) - ψ tStar) / 2 := by
      simp only [gap]; field_simp [hη.ne']
    linarith [htS.2]
  rcases eq_or_lt_of_le htStar_le with heq | hlt
  · have hR₁_mem : R₁ ∈ S := heq ▸ htStar_mem
    linarith [hR₁_mem.2, hbdd R₁]
  · obtain ⟨ε, hε, hgt⟩ := hcontra tStar htStar_ge (R₁ - tStar) (sub_pos.mpr hlt)
    have hnext_mem : tStar + ε ∈ S := by
      refine ⟨⟨by linarith [hε.1], by linarith [hε.2]⟩, ?_⟩
      linarith [htStar_mem.2]
    linarith [le_csSup hS_bdd hnext_mem, hε.1]

/-- **Local comparability of forward and backward Finsler balls**: on a connected Hausdorff
second-countable smooth Finsler manifold with compact closed forward balls centered at `x`,
for every `δ > 0` there exists `ε ∈ (0, δ)` such that `B_x⁺(ε) ⊆ B_x⁻(δ)`. -/
theorem exists_forwardBall_subset_backwardBall {n : ℕ} {M : Type*} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [PreconnectedSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    (x : M) (hcomp_x : ∀ r : ℝ, IsCompact {z : M | finslerDist n F x z ≤ r})
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ finslerForwardBall n F x ε ⊆ finslerBackwardBall n F x δ := by
  by_contra hcontra
  push Not at hcontra
  have hex : ∀ k : ℕ, ∃ z : M,
      finslerDist n F x z < min (δ / 2) (1 / ((k : ℝ) + 1)) ∧ δ ≤ finslerDist n F z x := by
    intro k
    set ε := min (δ / 2) (1 / ((k : ℝ) + 1))
    have hε_pos : 0 < ε := lt_min (by linarith) (by positivity)
    have hε_lt : ε < δ := (min_le_left _ _).trans_lt (by linarith)
    have hnsub := hcontra ε hε_pos hε_lt
    rw [Set.not_subset] at hnsub
    obtain ⟨z, hz_fwd, hz_not_bwd⟩ := hnsub
    rw [finslerForwardBall_def] at hz_fwd
    rw [finslerBackwardBall_def] at hz_not_bwd
    exact ⟨z, hz_fwd, le_of_not_gt hz_not_bwd⟩
  choose z hz_fwd hz_bwd using hex
  have hz_mem : ∀ k : ℕ, z k ∈ {w : M | finslerDist n F x w ≤ 1} := fun k ↦ by
    have h1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr
        (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact (hz_fwd k).le.trans ((min_le_right _ _).trans h1)
  obtain ⟨z₀, _, φ, hφ_mono, hφ_tend⟩ := (hcomp_x 1).tendsto_subseq hz_mem
  have hcont_fwd : Continuous (fun w : M ↦ finslerDist n F x w) :=
    (continuous_finslerDist hF).comp (continuous_const.prodMk continuous_id)
  have hcont_bwd : Continuous (fun w : M ↦ finslerDist n F w x) :=
    (continuous_finslerDist hF).comp (continuous_id.prodMk continuous_const)
  have hd_tend : Tendsto (fun k ↦ finslerDist n F x (z (φ k))) atTop (𝓝 (finslerDist n F x z₀)) :=
    hcont_fwd.continuousAt.tendsto.comp hφ_tend
  have hd_zero : Tendsto (fun k ↦ finslerDist n F x (z (φ k))) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ finslerDist_nonneg F x (z (φ k)))
      (fun k ↦ (hz_fwd (φ k)).le.trans (min_le_right _ _)) ?_
    have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact h1.comp hφ_mono.tendsto_atTop
  have hz₀_eq : z₀ = x :=
    ((finslerDist_eq_zero_iff hF).mp (tendsto_nhds_unique hd_tend hd_zero)).symm
  have hbwd_tend : Tendsto (fun k ↦ finslerDist n F (z (φ k)) x) atTop (𝓝 0) := by
    simpa [hz₀_eq, finslerDist_self hF, Function.comp_def] using
      hcont_bwd.continuousAt.tendsto.comp hφ_tend
  have hδ_le_zero : δ ≤ 0 := ge_of_tendsto hbwd_tend (Eventually.of_forall fun k ↦ hz_bwd (φ k))
  linarith

end MetricMeasureAuxiliaries

/-! ### 4. Manifold-Level Forward Ball-Volume Comparison via Needle Decomposition -/

section VolumeReduction

/-- **Manifold-level forward ball-volume comparison from balanced needle decompositions** (proved
under standard Lean axioms): if every bounded measurable compactly supported zero-mean function on
`(M, F, 𝔪)` admits a `FinslerNeedleDecomposition` under `Ric_∞ ≥ K`, and `n ≥ 2`, `|τ_𝔪| ≤ a`,
then concentric forward balls of radii `0 < r ≤ R` satisfy the Cheng–Feng / Wei–Wylie volume
comparison inequality. -/
theorem forwardBall_volume_comparison_of_needle_decomposition {n : ℕ} (hn : 2 ≤ n) {M : Type*}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    (hcomp : ∀ (x : M) (r : ℝ), IsCompact {z : M | finslerDist n F x z ≤ r})
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪)
    {K a : ℝ} (ha : 0 ≤ a)
    (hdist : ∀ (x : M) (y : TangentSpace (𝓡 n) x), |manifoldDistortion n F 𝔪 x y| ≤ a)
    (hneedle : ∀ {f : M → ℝ}, Measurable f → (∃ C : ℝ, ∀ z : M, |f z| ≤ C) →
      (∃ S : Set M, IsCompact S ∧ ∀ z : M, z ∉ S → f z = 0) →
      (∫ z, f z ∂𝔪 = 0) → Nonempty (FinslerNeedleDecomposition n F 𝔪 K f))
    (x : M) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    𝔪 (finslerForwardBall n F x R) ≤
      ENNReal.ofReal ((R / r) ^ ((n : ℝ) + 4 * a) *
        Real.exp (R * ((n : ℝ) + 4 * a) * Real.sqrt (|K| / ((n : ℝ) - 1)))) *
        𝔪 (finslerForwardBall n F x r) := by
  classical
  have hloc : IsLocallyFiniteMeasure 𝔪 := h𝔪.isLocallyFiniteMeasure
  have hop : Measure.IsOpenPosMeasure 𝔪 := h𝔪.isOpenPosMeasure
  have hcont_x : Continuous (fun z : M ↦ finslerDist n F x z) :=
    (continuous_finslerDist hF).comp (continuous_const.prodMk continuous_id)
  have hball_open : ∀ ρ : ℝ, IsOpen (finslerForwardBall n F x ρ) := fun ρ ↦ by
    rw [finslerForwardBall_def]
    exact isOpen_lt hcont_x continuous_const
  have hball_fin : ∀ ρ : ℝ, 𝔪 (finslerForwardBall n F x ρ) ≠ ⊤ := fun ρ ↦
    ne_top_of_le_ne_top (hcomp x ρ).measure_lt_top.ne
      (measure_mono fun _ hz ↦ le_of_lt (by simpa [finslerForwardBall_def] using hz))
  have hball_pos : ∀ {ρ : ℝ}, 0 < ρ → 0 < 𝔪 (finslerForwardBall n F x ρ) := fun {ρ} hρ ↦
    (hball_open ρ).measure_pos 𝔪 ⟨x, by simp [finslerForwardBall_def, finslerDist_self hF, hρ]⟩
  have hsing_zero : 𝔪 {x} = 0 := by
    rw [h𝔪.measure_apply_eq_setLIntegral_chartMeasureDensity x (measurableSet_singleton x)
      (Set.singleton_subset_iff.mpr (mem_chart_source _ x)), Set.image_singleton]
    have hvol : (volume : Measure (EuclideanSpace ℝ (Fin n))) {(extChartAt (𝓡 n) x) x} = 0 := by
      cases n with
      | zero => omega
      | succ m => exact measure_singleton _
    exact setLIntegral_measure_zero _ _ hvol
  -- Comparison factor `C(r', R')`
  set κ : ℝ := Real.sqrt (|K| / ((n : ℝ) - 1))
  set α : ℝ := (n : ℝ) + 4 * a
  have hα_nn : 0 ≤ α := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let Cfac : ℝ → ℝ → ℝ := fun r' R' ↦ (R' / r') ^ α * Real.exp (R' * α * κ)
  -- Step 1: For every `δ ∈ (0, r)`, prove `𝔪(B_x⁺(R)) ≤ 𝔪(B_x⁺(δ)) + C(r - δ, R + δ) * 𝔪(B_x⁺(r))`
  have hδ_bound : ∀ δ : ℝ, 0 < δ → δ < r →
      𝔪 (finslerForwardBall n F x R) ≤
        𝔪 (finslerForwardBall n F x δ) +
          ENNReal.ofReal (Cfac (r - δ) (R + δ)) * 𝔪 (finslerForwardBall n F x r) := by
    intro δ hδ_pos hδ_lt
    obtain ⟨ε, hε_pos, hε_lt_δ, hε_sub_bwd⟩ :=
      exists_forwardBall_subset_backwardBall hF x (hcomp x) hδ_pos
    set A : Set M := finslerForwardBall n F x ε
    set B : Set M := finslerForwardBall n F x R \ A
    have hA_meas : MeasurableSet A := (hball_open ε).measurableSet
    have hB_meas : MeasurableSet B := (hball_open R).measurableSet.diff hA_meas
    have hA_sub_R : A ⊆ finslerForwardBall n F x R := fun z hz ↦ by
      dsimp only [A] at hz
      rw [finslerForwardBall_def, Set.mem_ofPred_eq] at hz ⊢
      exact lt_trans hz (by linarith)
    have hA_sub_δ : A ⊆ finslerForwardBall n F x δ := fun z hz ↦ by
      dsimp only [A] at hz
      rw [finslerForwardBall_def, Set.mem_ofPred_eq] at hz ⊢
      exact lt_trans hz hε_lt_δ
    have hAB_union : finslerForwardBall n F x R = A ∪ B := (Set.union_sdiff_cancel hA_sub_R).symm
    have hR_eq_add : 𝔪 (finslerForwardBall n F x R) = 𝔪 A + 𝔪 B := by
      rw [hAB_union, measure_union disjoint_sdiff_self_right hB_meas]
    have hC_mono : Cfac (r - ε) (R + δ) ≤ Cfac (r - δ) (R + δ) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      refine Real.rpow_le_rpow (div_nonneg (by linarith) (by linarith)) ?_ hα_nn
      exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    -- Bound `𝔪 B ≤ Cfac (r - ε) (R + δ) * 𝔪 (B_x⁺(r))` via needle decomposition
    have hB_bound : 𝔪 B ≤
        ENNReal.ofReal (Cfac (r - ε) (R + δ)) * 𝔪 (finslerForwardBall n F x r) := by
      by_cases hB0 : 𝔪 B = 0
      · rw [hB0]; exact zero_le
      have hA_pos : 0 < 𝔪 A := hball_pos hε_pos
      have hA_fin : 𝔪 A ≠ ⊤ := hball_fin ε
      have hB_fin : 𝔪 B ≠ ⊤ := ne_top_of_le_ne_top (hball_fin R) (measure_mono Set.sdiff_subset)
      have hA_rpos : 0 < (𝔪 A).toReal := ENNReal.toReal_pos hA_pos.ne' hA_fin
      have hB_rpos : 0 < (𝔪 B).toReal := ENNReal.toReal_pos hB0 hB_fin
      set c : ℝ := (𝔪 A).toReal / (𝔪 B).toReal
      have hc_pos : 0 < c := div_pos hA_rpos hB_rpos
      let f : M → ℝ := fun z ↦ A.indicator (fun _ ↦ (1 : ℝ)) z - B.indicator (fun _ ↦ c) z
      have hf_meas : Measurable f :=
        (measurable_const.indicator hA_meas).sub (measurable_const.indicator hB_meas)
      have hf_bdd : ∃ C : ℝ, ∀ z : M, |f z| ≤ C := ⟨1 + c, fun z ↦ by
        simp only [f]
        by_cases h1 : z ∈ A <;> by_cases h2 : z ∈ B
        · exact False.elim (h2.2 h1)
        · simp [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]; linarith
        · simp [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, abs_of_pos hc_pos]
        · simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]; linarith⟩
      have hf_supp : ∃ S : Set M, IsCompact S ∧ ∀ z : M, z ∉ S → f z = 0 :=
        ⟨{z : M | finslerDist n F x z ≤ R}, hcomp x R, fun z hz ↦ by
          have hzR : z ∉ finslerForwardBall n F x R := fun h ↦
            hz (le_of_lt (by simpa [finslerForwardBall_def] using h))
          have hzA : z ∉ A := fun h ↦ hzR (hA_sub_R h)
          have hzB : z ∉ B := fun h ↦ hzR h.1
          simp [f, Set.indicator_of_notMem hzA, Set.indicator_of_notMem hzB]⟩
      have hf_mean : ∫ z, f z ∂𝔪 = 0 := by
        have hiA : Integrable (A.indicator (fun _ : M ↦ (1 : ℝ))) 𝔪 :=
          (integrableOn_const hA_fin).integrable_indicator hA_meas
        have hiB : Integrable (B.indicator (fun _ : M ↦ c)) 𝔪 :=
          (integrableOn_const hB_fin).integrable_indicator hB_meas
        rw [integral_sub hiA hiB, integral_indicator_const _ hA_meas,
          integral_indicator_const _ hB_meas, smul_eq_mul, smul_eq_mul, mul_one,
          measureReal_def, measureReal_def]
        dsimp only [c]
        field_simp [hB_rpos.ne']
        ring
      obtain ⟨D⟩ := hneedle hf_meas hf_bdd hf_supp hf_mean
      -- `B ⊆ D.transportSet` up to an `𝔪`-null set since `f = -c ≠ 0` on `B`
      have hB_ae_T : 𝔪 (B \ D.transportSet) = 0 := by
        have hsub_null : B \ D.transportSet ⊆ {z : M | ¬(z ∉ D.transportSet → f z = 0)} := by
          intro z ⟨hzB, hzT⟩ h
          have hzA : z ∉ A := hzB.2
          have hfz : f z = -c := by
            simp [f, Set.indicator_of_notMem hzA, Set.indicator_of_mem hzB]
          linarith [h hzT]
        exact measure_mono_null hsub_null D.ae_eq_zero_of_notMem
      have hB_eq_int : 𝔪 B = ∫⁻ q, (D.needle q).measure B ∂D.indexMeasure := by
        have h1 : 𝔪 B = 𝔪 (B ∩ D.transportSet) := by
          refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
          calc 𝔪 B = 𝔪 ((B ∩ D.transportSet) ∪ (B \ D.transportSet)) := by
                rw [Set.inter_union_sdiff]
            _ ≤ 𝔪 (B ∩ D.transportSet) + 𝔪 (B \ D.transportSet) := measure_union_le _ _
            _ = 𝔪 (B ∩ D.transportSet) := by rw [hB_ae_T, add_zero]
        rw [h1, D.disintegration hB_meas]
      -- A.e. finiteness of needle measures of `A` and `B`
      have hae_A_fin : ∀ᵐ q ∂D.indexMeasure, (D.needle q).measure A ≠ ⊤ := by
        have hlt : ∫⁻ q, (D.needle q).measure A ∂D.indexMeasure < ⊤ := by
          rw [← D.disintegration hA_meas]
          exact lt_of_le_of_lt (measure_mono Set.inter_subset_left) hA_fin.lt_top
        filter_upwards [ae_lt_top (D.measurable_measure hA_meas) hlt.ne] with q hq
        exact hq.ne
      have hae_B_fin : ∀ᵐ q ∂D.indexMeasure, (D.needle q).measure B ≠ ⊤ := by
        have hlt : ∫⁻ q, (D.needle q).measure B ∂D.indexMeasure < ⊤ := by
          rw [← D.disintegration hB_meas]
          exact lt_of_le_of_lt (measure_mono Set.inter_subset_left) hB_fin.lt_top
        filter_upwards [ae_lt_top (D.measurable_measure hB_meas) hlt.ne] with q hq
        exact hq.ne
      -- Needle-wise bound for `D.indexMeasure`-a.e. `q`
      have hae_bound : ∀ᵐ q ∂D.indexMeasure,
          (D.needle q).measure B ≤
            ENNReal.ofReal (Cfac (r - ε) (R + δ)) *
              (D.needle q).measure (finslerForwardBall n F x r) := by
        filter_upwards [hae_A_fin, hae_B_fin, D.ae_integrable, D.ae_integral_eq_zero,
          D.ae_integral_Iic_nonneg] with q hqA hqB _ hq0 hqIic
        set N := D.needle q
        by_cases hNB0 : N.measure B = 0
        · rw [hNB0]; exact zero_le
        have hNB_pos : 0 < (N.measure B).toReal := ENNReal.toReal_pos hNB0 hqB
        have hcomp_eq : (fun t ↦ f (N.curve t)) =
            fun t ↦ (N.curve ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) t -
              (N.curve ⁻¹' B).indicator (fun _ ↦ c) t := by
          ext t
          by_cases h1 : N.curve t ∈ A <;> by_cases h2 : N.curve t ∈ B <;> simp [f, h1, h2]
        have hpreA_meas : MeasurableSet (N.curve ⁻¹' A) := hA_meas.preimage N.measurable_curve
        have hpreB_meas : MeasurableSet (N.curve ⁻¹' B) := hB_meas.preimage N.measurable_curve
        have hpreA_fin : N.paramMeasure (N.curve ⁻¹' A) ≠ ⊤ := by
          rwa [← N.measure_apply hA_meas]
        have hpreB_fin : N.paramMeasure (N.curve ⁻¹' B) ≠ ⊤ := by
          rwa [← N.measure_apply hB_meas]
        have hiA_N : Integrable ((N.curve ⁻¹' A).indicator (fun _ : ℝ ↦ (1 : ℝ))) N.paramMeasure :=
          (integrableOn_const hpreA_fin).integrable_indicator hpreA_meas
        have hiB_N : Integrable ((N.curve ⁻¹' B).indicator (fun _ : ℝ ↦ c)) N.paramMeasure :=
          (integrableOn_const hpreB_fin).integrable_indicator hpreB_meas
        have hint_val : (N.measure A).toReal - c * (N.measure B).toReal = 0 := by
          rw [hcomp_eq, integral_sub hiA_N hiB_N,
            integral_indicator_const _ hpreA_meas, integral_indicator_const _ hpreB_meas,
            smul_eq_mul, smul_eq_mul, mul_one, measureReal_def, measureReal_def,
            ← N.measure_apply hA_meas, ← N.measure_apply hB_meas] at hq0
          linarith
        have hNA_pos : 0 < N.measure A := by
          have : 0 < (N.measure A).toReal := by nlinarith
          exact ENNReal.toReal_pos_iff.mp this |>.1
        set SA : Set ℝ := N.domain ∩ N.curve ⁻¹' A
        have hSA_ne : SA.Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          have hzero : N.measure A = 0 := by
            rw [N.measure_apply hA_meas]
            refine le_antisymm ?_ zero_le
            calc N.paramMeasure (N.curve ⁻¹' A)
                ≤ N.paramMeasure (SA ∪ N.domainᶜ) := measure_mono fun t ht ↦ by
                    by_cases hd : t ∈ N.domain
                    · exact Or.inl ⟨hd, ht⟩
                    · exact Or.inr hd
              _ ≤ N.paramMeasure SA + N.paramMeasure N.domainᶜ := measure_union_le _ _
              _ = 0 := by rw [hemp, measure_empty, N.paramMeasure_compl_domain, add_zero]
          exact hNA_pos.ne' hzero
        have hSA_bdd : BddBelow SA := by
          obtain ⟨t₁, ht₁_dom, ht₁_A⟩ := hSA_ne
          refine ⟨t₁ - (δ + ε), fun s ⟨hs_dom, hs_A⟩ ↦ ?_⟩
          rcases le_or_gt s t₁ with hle | hgt
          · have hdist_eq : finslerDist n F (N.curve s) (N.curve t₁) = t₁ - s :=
              N.dist_eq hs_dom ht₁_dom hle
            have htri : finslerDist n F (N.curve s) (N.curve t₁) ≤
                finslerDist n F (N.curve s) x + finslerDist n F x (N.curve t₁) :=
              finslerDist_triangle hF (N.curve s) x (N.curve t₁)
            have hs_bwd : finslerDist n F (N.curve s) x < δ := by
              simpa [finslerBackwardBall_def] using hε_sub_bwd hs_A
            have ht₁_fwd : finslerDist n F x (N.curve t₁) < ε := by
              simpa [A, finslerForwardBall_def] using ht₁_A
            linarith
          · linarith
        set t₀ : ℝ := sInf SA
        have hdom_t₀ : ∀ t ∈ N.domain, t₀ < t → Set.Ioo t₀ t ⊆ N.domain := by
          intro t ht_dom ht₀t u hu
          obtain ⟨s₁, hs₁_SA, hs₁_lt⟩ := exists_lt_of_csInf_lt hSA_ne hu.1
          exact N.convex_domain.ordConnected.out hs₁_SA.1 ht_dom ⟨hs₁_lt.le, hu.2.le⟩
        -- Show `N.paramMeasure (N.domain ∩ N.curve ⁻¹' B ∩ Set.Iic t₀) = 0`
        have hB_left_zero : N.paramMeasure (N.domain ∩ N.curve ⁻¹' B ∩ Set.Iic t₀) = 0 := by
          have hIic_split : N.domain ∩ N.curve ⁻¹' B ∩ Set.Iic t₀ ⊆
              (⋃ k : ℕ, N.domain ∩ N.curve ⁻¹' B ∩ Set.Iic (t₀ - 1 / ((k : ℝ) + 1))) ∪ {t₀} := by
            intro t ⟨⟨ht_dom, ht_B⟩, ht_le⟩
            rcases eq_or_lt_of_le ht_le with rfl | hlt
            · exact Or.inr rfl
            · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
              refine Or.inl (Set.mem_iUnion.mpr ⟨k, ⟨⟨ht_dom, ht_B⟩, ?_⟩⟩)
              simp only [Set.mem_Iic]
              linarith
          refine measure_mono_null hIic_split (measure_union_null (measure_iUnion_null fun k ↦ ?_)
            (N.paramMeasure_singleton t₀))
          set sk : ℝ := t₀ - 1 / ((k : ℝ) + 1)
          have hsk_lt : sk < t₀ := by
            have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
            linarith
          by_cases hne_k : (N.domain ∩ Set.Iic sk).Nonempty
          · obtain ⟨s', hs'_dom, hs'_le⟩ := hne_k
            obtain ⟨t₁, ht₁_dom, ht₁_A⟩ := hSA_ne
            have ht₀_le : t₀ ≤ t₁ := csInf_le hSA_bdd ⟨ht₁_dom, ht₁_A⟩
            have hsk_dom : sk ∈ N.domain :=
              N.convex_domain.ordConnected.out hs'_dom ht₁_dom ⟨hs'_le, hsk_lt.le.trans ht₀_le⟩
            have hbal_k := hqIic sk hsk_dom
            rw [hcomp_eq, integral_sub hiA_N.integrableOn hiB_N.integrableOn] at hbal_k
            have hA_zero_k : N.paramMeasure (N.curve ⁻¹' A ∩ Set.Iic sk) = 0 := by
              refine le_antisymm ?_ zero_le
              calc N.paramMeasure (N.curve ⁻¹' A ∩ Set.Iic sk)
                  ≤ N.paramMeasure N.domainᶜ := measure_mono fun t ⟨htA, htle⟩ hd ↦ by
                      have hle_t : t₀ ≤ t := csInf_le hSA_bdd ⟨hd, htA⟩
                      have ht_le_sk : t ≤ sk := htle
                      linarith
                _ = 0 := N.paramMeasure_compl_domain
            have hIA_k : ∫ t in Set.Iic sk,
                (N.curve ⁻¹' A).indicator (fun _ : ℝ ↦ (1 : ℝ)) t ∂N.paramMeasure = 0 := by
              rw [setIntegral_indicator hpreA_meas, integral_const, smul_eq_mul, mul_one,
                measureReal_def, Measure.restrict_apply_univ, Set.inter_comm, hA_zero_k,
                ENNReal.toReal_zero]
            have hIB_k : ∫ t in Set.Iic sk,
                (N.curve ⁻¹' B).indicator (fun _ : ℝ ↦ c) t ∂N.paramMeasure =
                (N.paramMeasure (N.curve ⁻¹' B ∩ Set.Iic sk)).toReal * c := by
              rw [setIntegral_indicator hpreB_meas, integral_const, smul_eq_mul,
                measureReal_def, Measure.restrict_apply_univ, Set.inter_comm]
            rw [hIA_k, hIB_k] at hbal_k
            have hB_fin_k : N.paramMeasure (N.curve ⁻¹' B ∩ Set.Iic sk) ≠ ⊤ :=
              ne_top_of_le_ne_top hpreB_fin (measure_mono Set.inter_subset_left)
            have hB_r0 : (N.paramMeasure (N.curve ⁻¹' B ∩ Set.Iic sk)).toReal = 0 :=
              le_antisymm (by nlinarith) ENNReal.toReal_nonneg
            have hB0_k : N.paramMeasure (N.curve ⁻¹' B ∩ Set.Iic sk) = 0 :=
              (ENNReal.toReal_eq_zero_iff _).mp hB_r0 |>.resolve_right hB_fin_k
            refine measure_mono_null ?_ hB0_k
            intro t ⟨⟨_, htB⟩, htle⟩
            exact ⟨htB, htle⟩
          · rw [Set.not_nonempty_iff_eq_empty] at hne_k
            refine measure_mono_null ?_ measure_empty
            intro t ⟨⟨ht_dom, _⟩, htle⟩
            have : t ∈ N.domain ∩ Set.Iic sk := ⟨ht_dom, htle⟩
            rwa [hne_k] at this
        -- Show `N.domain ∩ N.curve ⁻¹' B ∩ Set.Ioi t₀ ⊆ N.domain ∩ Set.Ioo t₀ (t₀ + (R + δ))`
        have hB_right_sub : N.domain ∩ N.curve ⁻¹' B ∩ Set.Ioi t₀ ⊆
            N.domain ∩ Set.Ioo t₀ (t₀ + (R + δ)) := by
          intro t ⟨⟨ht_dom, ht_B⟩, ht_gt⟩
          refine ⟨ht_dom, ht_gt, ?_⟩
          have hd_lt : finslerDist n F x (N.curve t) < R := by
            simpa [finslerForwardBall_def] using ht_B.1
          set η := R - finslerDist n F x (N.curve t)
          have hη_pos : 0 < η := sub_pos.mpr hd_lt
          obtain ⟨s₁, hs₁_SA, hs₁_lt⟩ :=
            exists_lt_of_csInf_lt hSA_ne (lt_min ht_gt (by linarith : t₀ < t₀ + η))
          have hs₁_lt_t : s₁ < t := lt_of_lt_of_le hs₁_lt (min_le_left _ _)
          have hs₁_lt_η : s₁ < t₀ + η := lt_of_lt_of_le hs₁_lt (min_le_right _ _)
          have hdist_eq : finslerDist n F (N.curve s₁) (N.curve t) = t - s₁ :=
            N.dist_eq hs₁_SA.1 ht_dom hs₁_lt_t.le
          have htri : finslerDist n F (N.curve s₁) (N.curve t) ≤
              finslerDist n F (N.curve s₁) x + finslerDist n F x (N.curve t) :=
            finslerDist_triangle hF (N.curve s₁) x (N.curve t)
          have hs₁_bwd : finslerDist n F (N.curve s₁) x < δ := by
            simpa [finslerBackwardBall_def] using hε_sub_bwd hs₁_SA.2
          dsimp only [η] at hs₁_lt_η
          linarith
        -- Show `N.domain ∩ Set.Ioo t₀ (t₀ + (r - ε)) ⊆ N.curve ⁻¹' (finslerForwardBall n F x r)`
        have hr_sub : N.domain ∩ Set.Ioo t₀ (t₀ + (r - ε)) ⊆
            N.curve ⁻¹' finslerForwardBall n F x r := by
          intro t ⟨ht_dom, ht_gt, ht_lt⟩
          obtain ⟨s₁, hs₁_SA, hs₁_lt⟩ := exists_lt_of_csInf_lt hSA_ne ht_gt
          have hs₁_ge : t₀ ≤ s₁ := csInf_le hSA_bdd hs₁_SA
          have hdist_eq : finslerDist n F (N.curve s₁) (N.curve t) = t - s₁ :=
            N.dist_eq hs₁_SA.1 ht_dom hs₁_lt.le
          have htri : finslerDist n F x (N.curve t) ≤
              finslerDist n F x (N.curve s₁) + finslerDist n F (N.curve s₁) (N.curve t) :=
            finslerDist_triangle hF x (N.curve s₁) (N.curve t)
          have hs₁_fwd : finslerDist n F x (N.curve s₁) < ε := by
            simpa [A, finslerForwardBall_def] using hs₁_SA.2
          rw [Set.mem_preimage, finslerForwardBall_def, Set.mem_ofPred_eq]
          linarith
        -- Combine with `FinslerNeedle.forward_ray_volume_comparison`
        have hN_B_le : N.measure B ≤ N.paramMeasure (N.domain ∩ Set.Ioo t₀ (t₀ + (R + δ))) := by
          rw [N.measure_apply hB_meas]
          have hcov : N.curve ⁻¹' B ⊆
              (N.domain ∩ N.curve ⁻¹' B ∩ Set.Iic t₀) ∪
                (N.domain ∩ N.curve ⁻¹' B ∩ Set.Ioi t₀) ∪ N.domainᶜ := by
            intro t ht
            by_cases hd : t ∈ N.domain
            · rcases le_or_gt t t₀ with hle | hgt
              · exact Or.inl (Or.inl ⟨⟨hd, ht⟩, hle⟩)
              · exact Or.inl (Or.inr ⟨⟨hd, ht⟩, hgt⟩)
            · exact Or.inr hd
          calc N.paramMeasure (N.curve ⁻¹' B)
              ≤ N.paramMeasure ((N.domain ∩ N.curve ⁻¹' B ∩ Set.Iic t₀) ∪
                  (N.domain ∩ N.curve ⁻¹' B ∩ Set.Ioi t₀) ∪ N.domainᶜ) := measure_mono hcov
            _ ≤ N.paramMeasure (N.domain ∩ N.curve ⁻¹' B ∩ Set.Iic t₀) +
                  N.paramMeasure (N.domain ∩ N.curve ⁻¹' B ∩ Set.Ioi t₀) +
                  N.paramMeasure N.domainᶜ :=
                (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
            _ = N.paramMeasure (N.domain ∩ N.curve ⁻¹' B ∩ Set.Ioi t₀) := by
                rw [hB_left_zero, N.paramMeasure_compl_domain, zero_add, add_zero]
            _ ≤ N.paramMeasure (N.domain ∩ Set.Ioo t₀ (t₀ + (R + δ))) :=
                measure_mono hB_right_sub
        have hray := N.forward_ray_volume_comparison hn ha
          (fun t ht ↦ by rw [N.distortion_eq ht]; exact hdist _ _)
          t₀ hdom_t₀ (by linarith : 0 < r - ε) (by linarith : r - ε ≤ R + δ)
        calc N.measure B
            ≤ N.paramMeasure (N.domain ∩ Set.Ioo t₀ (t₀ + (R + δ))) := hN_B_le
          _ ≤ ENNReal.ofReal (Cfac (r - ε) (R + δ)) *
                N.paramMeasure (N.domain ∩ Set.Ioo t₀ (t₀ + (r - ε))) := hray
          _ ≤ ENNReal.ofReal (Cfac (r - ε) (R + δ)) *
                N.measure (finslerForwardBall n F x r) := by
              rw [N.measure_apply (hball_open r).measurableSet]
              exact mul_le_mul_of_nonneg_left (measure_mono hr_sub) zero_le
      -- Integrate over `q` using `D.disintegration`
      calc 𝔪 B = ∫⁻ q, (D.needle q).measure B ∂D.indexMeasure := hB_eq_int
        _ ≤ ∫⁻ q, ENNReal.ofReal (Cfac (r - ε) (R + δ)) *
              (D.needle q).measure (finslerForwardBall n F x r) ∂D.indexMeasure :=
            lintegral_mono_ae hae_bound
        _ = ENNReal.ofReal (Cfac (r - ε) (R + δ)) *
              ∫⁻ q, (D.needle q).measure (finslerForwardBall n F x r) ∂D.indexMeasure :=
            lintegral_const_mul _ (D.measurable_measure (hball_open r).measurableSet)
        _ = ENNReal.ofReal (Cfac (r - ε) (R + δ)) *
              𝔪 (finslerForwardBall n F x r ∩ D.transportSet) := by
            rw [D.disintegration (hball_open r).measurableSet]
        _ ≤ ENNReal.ofReal (Cfac (r - ε) (R + δ)) * 𝔪 (finslerForwardBall n F x r) :=
            mul_le_mul_of_nonneg_left (measure_mono Set.inter_subset_left) zero_le
    calc 𝔪 (finslerForwardBall n F x R)
        = 𝔪 A + 𝔪 B := hR_eq_add
      _ ≤ 𝔪 (finslerForwardBall n F x δ) +
            ENNReal.ofReal (Cfac (r - ε) (R + δ)) * 𝔪 (finslerForwardBall n F x r) :=
          add_le_add (measure_mono hA_sub_δ) hB_bound
      _ ≤ 𝔪 (finslerForwardBall n F x δ) +
            ENNReal.ofReal (Cfac (r - δ) (R + δ)) * 𝔪 (finslerForwardBall n F x r) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hC_mono) zero_le)
  -- Step 2: Send `δ_k = r / (k + 2) → 0⁺`
  let δseq : ℕ → ℝ := fun k ↦ r / ((k : ℝ) + 2)
  have hδ_pos : ∀ k : ℕ, 0 < δseq k := fun k ↦ by dsimp only [δseq]; positivity
  have hδ_lt : ∀ k : ℕ, δseq k < r := fun k ↦ by
    dsimp only [δseq]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hδ_tend : Tendsto δseq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hball_anti : Antitone (fun k : ℕ ↦ finslerForwardBall n F x (δseq k)) :=
    fun i j hij z hz ↦ by
      have hle : δseq j ≤ δseq i := by
        dsimp only [δseq]
        exact div_le_div_of_nonneg_left hr.le (by positivity)
          (by linarith [Nat.cast_le (α := ℝ).mpr hij])
      dsimp only at hz ⊢
      rw [finslerForwardBall_def, Set.mem_ofPred_eq] at hz ⊢
      exact lt_of_lt_of_le hz hle
  have hiInter_eq : (⋂ k : ℕ, finslerForwardBall n F x (δseq k)) = {x} := by
    ext z
    simp only [Set.mem_iInter, Set.mem_singleton_iff, finslerForwardBall_def]
    constructor
    · intro h
      have hd0 : finslerDist n F x z ≤ 0 :=
        ge_of_tendsto hδ_tend (Eventually.of_forall fun k ↦ (h k).le)
      have heq : finslerDist n F x z = 0 := le_antisymm hd0 (finslerDist_nonneg F x z)
      exact ((finslerDist_eq_zero_iff hF).mp heq).symm
    · rintro rfl k
      simpa [finslerDist_self hF] using hδ_pos k
  have hm_tend : Tendsto (fun k : ℕ ↦ 𝔪 (finslerForwardBall n F x (δseq k))) atTop (𝓝 0) := by
    rw [← hsing_zero, ← hiInter_eq]
    exact tendsto_measure_iInter_atTop
      (fun k ↦ (hball_open (δseq k)).measurableSet.nullMeasurableSet) hball_anti
      ⟨0, hball_fin (δseq 0)⟩
  have hC_tend : Tendsto (fun k : ℕ ↦ Cfac (r - δseq k) (R + δseq k)) atTop (𝓝 (Cfac r R)) := by
    have hr_t : Tendsto (fun k : ℕ ↦ r - δseq k) atTop (𝓝 r) := by
      simpa using tendsto_const_nhds.sub hδ_tend
    have hR_t : Tendsto (fun k : ℕ ↦ R + δseq k) atTop (𝓝 R) := by
      simpa using tendsto_const_nhds.add hδ_tend
    have hdiv_t : Tendsto (fun k : ℕ ↦ (R + δseq k) / (r - δseq k)) atTop (𝓝 (R / r)) :=
      hR_t.div hr_t hr.ne'
    have hpow_t : Tendsto (fun k : ℕ ↦ ((R + δseq k) / (r - δseq k)) ^ α) atTop
        (𝓝 ((R / r) ^ α)) :=
      hdiv_t.rpow_const (Or.inl (div_pos (hr.trans_le hrR) hr).ne')
    have hexp_t : Tendsto (fun k : ℕ ↦ Real.exp ((R + δseq k) * α * κ)) atTop
        (𝓝 (Real.exp (R * α * κ))) :=
      Real.continuous_exp.continuousAt.tendsto.comp
        ((hR_t.mul tendsto_const_nhds).mul tendsto_const_nhds)
    exact hpow_t.mul hexp_t
  have hrhs_tend : Tendsto (fun k : ℕ ↦ 𝔪 (finslerForwardBall n F x (δseq k)) +
        ENNReal.ofReal (Cfac (r - δseq k) (R + δseq k)) * 𝔪 (finslerForwardBall n F x r))
      atTop (𝓝 (ENNReal.ofReal (Cfac r R) * 𝔪 (finslerForwardBall n F x r))) := by
    have h2 := ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto _).comp hC_tend)
      (Or.inr (hball_fin r))
    simpa [zero_add] using hm_tend.add h2
  exact ge_of_tendsto hrhs_tend
    (Eventually.of_forall fun k ↦ hδ_bound (δseq k) (hδ_pos k) (hδ_lt k))

end VolumeReduction

end PaperLib.FinslerGeometry
