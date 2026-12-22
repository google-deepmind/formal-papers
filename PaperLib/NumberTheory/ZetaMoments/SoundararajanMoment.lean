module

public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Soundararajan Conditional Moment Analytic Infrastructure

Provides the self-contained analytic components for upper-tail moment bounds on
`∫ t in T..(2 * T), ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k)` under standard Lean axioms:
1. A general exponential layer-cake identity (via `MeasureTheory.lintegral_lintegral_swap`) in both
   `ENNReal` and Bochner integral forms, together with its specialization to
   `‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k)`.
2. A Gaussian interval integral bound for `∫ V in c..d, V * Real.exp (2 * k * V - a * V ^ 2)`
   proved via completing the square and `integral_gaussian`.
3. Parameterized regime-by-regime integral bounds across Regime 0 (`V ≤ V₀`), Regime 1
   (`∫ V in c..d` with exponential decay parameter `α > 0`), Regime 2 (split at `W` on `c..d`),
   and Regime 3 (`Set.Ioi c` with super-exponential decay `exp (-κ * V * log V)`).

## Main results

- `PaperLib.NumberTheory.ZetaMoments.lintegral_rpow_eq_exp_layercake`,
  `PaperLib.NumberTheory.ZetaMoments.integral_rpow_eq_exp_layercake`: general exponential layer-cake
  identities in `ENNReal` and Bochner integral form.
- `PaperLib.NumberTheory.ZetaMoments.lintegral_norm_riemannZeta_rpow_eq_layercake`,
  `PaperLib.NumberTheory.ZetaMoments.integral_norm_riemannZeta_rpow_eq_layercake`: specializations
  to `‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k)` on `[T, 2 * T]`.
- `PaperLib.NumberTheory.ZetaMoments.integral_mul_exp_sub_mul_sq_le`: weighted Gaussian interval
  integral bound via completing the square and `integral_gaussian`.
- `PaperLib.NumberTheory.ZetaMoments.lintegral_regime0_le`,
  `PaperLib.NumberTheory.ZetaMoments.integral_regime1_bound_le`,
  `PaperLib.NumberTheory.ZetaMoments.integral_regime2_split_bound_le`,
  `PaperLib.NumberTheory.ZetaMoments.lintegral_regime3_bound_le`: parameterized four-regime
  upper-tail integral bounds.

## References

- Kannan Soundararajan, *Moments of the Riemann zeta function*, Annals of Mathematics 170 (2009),
  no. 2, 981–993, DOI:10.4007/annals.2009.170.981.
- Winston Heap, Maksym Radziwiłł, and Kannan Soundararajan, *Sharp upper bounds for fractional
  moments of the Riemann zeta function*, The Quarterly Journal of Mathematics 70 (2019), no. 4,
  1387–1396, DOI:10.1093/qmathj/haz027.
* Tingyu Tao, *Optimization of the Implicit Constant for Upper Bounds for Moments of the Riemann
  zeta Function*, arXiv:2407.20023 (2024) (source licensed under CC BY 4.0).
-/

public section

open Complex Real Filter Set MeasureTheory
open scoped Topology ENNReal

namespace PaperLib.NumberTheory.ZetaMoments

/-! ### Section 1: Layer-cake identities -/

/-- General `ENNReal` exponential layer-cake identity for `f ^ p` on a measurable set `s` in an
`SFinite` measure space, proved via `MeasureTheory.lintegral_lintegral_swap`. -/
theorem lintegral_rpow_eq_exp_layercake {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SFinite μ] {s : Set α} (hs : MeasurableSet s) {f : α → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ x ∈ s, 0 ≤ f x) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x in s, ENNReal.ofReal (f x ^ p) ∂μ =
      ENNReal.ofReal p *
        ∫⁻ V : ℝ, ENNReal.ofReal (Real.exp (p * V)) * μ {x ∈ s | Real.exp V ≤ f x} := by
  let S : ℝ → Set α := fun V ↦ {x ∈ s | Real.exp V ≤ f x}
  let A : Set (α × ℝ) := {q : α × ℝ | q.1 ∈ s ∧ Real.exp q.2 ≤ f q.1}
  let F : α → ℝ → ℝ≥0∞ := fun x V ↦
    A.indicator (fun q : α × ℝ ↦ ENNReal.ofReal (Real.exp (p * q.2))) (x, V)
  have hA_meas : MeasurableSet A :=
    (hs.preimage measurable_fst).inter
      (measurableSet_le (Real.measurable_exp.comp measurable_snd) (hf_meas.comp measurable_fst))
  have hF_meas : AEMeasurable (Function.uncurry F) (μ.prod volume) := by
    have heq : Function.uncurry F =
        A.indicator (fun q : α × ℝ ↦ ENNReal.ofReal (Real.exp (p * q.2))) := by
      ext ⟨x, V⟩; rfl
    rw [heq]
    exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul measurable_snd))).indicator hA_meas |>.aemeasurable
  have hswap := lintegral_lintegral_swap (μ := μ) (ν := (volume : Measure ℝ)) hF_meas
  have hlhs_x : ∀ x : α, ENNReal.ofReal p * ∫⁻ V : ℝ, F x V =
      s.indicator (fun u ↦ ENNReal.ofReal (f u ^ p)) x := fun x ↦ by
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      by_cases hfx : 0 < f x
      · have hF_eq : ∀ V : ℝ, F x V =
            (Set.Iic (Real.log (f x))).indicator (fun u ↦ ENNReal.ofReal (Real.exp (p * u)))
              V := fun V ↦ by
          by_cases hV : V ≤ Real.log (f x)
          · have hmem : (x, V) ∈ A :=
              ⟨hx, (Real.exp_le_exp.mpr hV).trans_eq (Real.exp_log hfx)⟩
            simp [F, hmem, Set.indicator_of_mem (Set.mem_Iic.mpr hV)]
          · have hnot : (x, V) ∉ A := fun h ↦
              hV ((Real.log_exp V).symm.trans_le (Real.log_le_log (Real.exp_pos V) h.2))
            simp [F, hnot, Set.indicator_of_notMem (show V ∉ Set.Iic (Real.log (f x)) from hV)]
        simp_rw [hF_eq, lintegral_indicator measurableSet_Iic]
        have hint := integrableOn_exp_mul_Iic hp (Real.log (f x))
        rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
          integral_exp_mul_Iic hp (Real.log (f x)),
          ← ENNReal.ofReal_mul hp.le]
        congr 1
        rw [mul_div_cancel₀ _ hp.ne', mul_comm p _, ← Real.rpow_def_of_pos hfx]
      · have hfx0 : f x = 0 := le_antisymm (not_lt.mp hfx) (hf_nn x hx)
        have hF0 : ∀ V : ℝ, F x V = 0 := fun V ↦ by
          have hnot : (x, V) ∉ A := fun h ↦ by linarith [h.2, Real.exp_pos V]
          simp [F, hnot]
        simp [hF0, hfx0, Real.zero_rpow hp.ne']
    · have hF0 : ∀ V : ℝ, F x V = 0 := fun V ↦ by
        have hnot : (x, V) ∉ A := fun h ↦ hx h.1
        simp [F, hnot]
      simp [hF0, Set.indicator_of_notMem hx]
  have hrhs_V : ∀ V : ℝ, ∫⁻ x : α, F x V ∂μ = ENNReal.ofReal (Real.exp (p * V)) * μ (S V) :=
    fun V ↦ by
      have hF_eq : ∀ x : α, F x V =
          (S V).indicator (fun _ ↦ ENNReal.ofReal (Real.exp (p * V))) x := fun x ↦ by
        by_cases hx : x ∈ S V
        · have hmem : (x, V) ∈ A := hx
          simp [F, hmem, Set.indicator_of_mem hx]
        · have hnot : (x, V) ∉ A := fun h ↦ hx h
          simp [F, hnot, Set.indicator_of_notMem hx]
      have hS_meas : MeasurableSet (S V) :=
        hs.inter (measurableSet_le measurable_const hf_meas)
      simp_rw [hF_eq, lintegral_indicator hS_meas, setLIntegral_const]
  calc ∫⁻ x in s, ENNReal.ofReal (f x ^ p) ∂μ
      = ∫⁻ x : α, s.indicator (fun u ↦ ENNReal.ofReal (f u ^ p)) x ∂μ :=
          (lintegral_indicator hs _).symm
    _ = ∫⁻ x : α, (ENNReal.ofReal p * ∫⁻ V : ℝ, F x V) ∂μ :=
          lintegral_congr fun x ↦ (hlhs_x x).symm
    _ = ENNReal.ofReal p * ∫⁻ x : α, (∫⁻ V : ℝ, F x V) ∂μ :=
          lintegral_const_mul' (ENNReal.ofReal p) _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal p * ∫⁻ V : ℝ, ∫⁻ x : α, F x V ∂μ := by rw [hswap]
    _ = ENNReal.ofReal p * ∫⁻ V : ℝ, ENNReal.ofReal (Real.exp (p * V)) * μ (S V) :=
          congrArg (ENNReal.ofReal p * ·) (lintegral_congr hrhs_V)

/-- General Bochner layer-cake identity and `Integrable` certificate for the exponentially weighted
tail measure of `f` on a finite-measure measurable set `s`. -/
theorem integral_rpow_eq_exp_layercake {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SFinite μ] {s : Set α} (hs : MeasurableSet s) {f : α → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ x ∈ s, 0 ≤ f x) {p : ℝ} (hp : 0 < p) (hs_fin : μ s < ⊤)
    (hf_int : IntegrableOn (fun x ↦ f x ^ p) s μ) :
    Integrable (fun V : ℝ ↦ Real.exp (p * V) * (μ {x ∈ s | Real.exp V ≤ f x}).toReal) ∧
      ∫ x in s, f x ^ p ∂μ =
        p * ∫ V : ℝ, Real.exp (p * V) * (μ {x ∈ s | Real.exp V ≤ f x}).toReal := by
  let S : ℝ → Set α := fun V ↦ {x ∈ s | Real.exp V ≤ f x}
  let g : ℝ → ℝ := fun V ↦ Real.exp (p * V) * (μ (S V)).toReal
  have hS_sub : ∀ V : ℝ, S V ⊆ s := fun _ _ hx ↦ hx.1
  have hS_lt_top : ∀ V : ℝ, μ (S V) < ⊤ := fun V ↦ (measure_mono (hS_sub V)).trans_lt hs_fin
  have hS_anti : Antitone fun V : ℝ ↦ (μ (S V)).toReal := fun V₁ V₂ hV ↦
    ENNReal.toReal_mono (hS_lt_top V₁).ne
      (measure_mono fun _ hx ↦ ⟨hx.1, (Real.exp_le_exp.mpr hV).trans hx.2⟩)
  have hg_meas : Measurable g :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul hS_anti.measurable
  have hg_nn : ∀ V : ℝ, 0 ≤ g V := fun _ ↦ mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
  have hlayer := lintegral_rpow_eq_exp_layercake (μ := μ) hs hf_meas hf_nn hp
  have hfp_ae : ∀ᵐ x ∂μ.restrict s, 0 ≤ f x ^ p :=
    ae_restrict_of_forall_mem hs fun x hx ↦ Real.rpow_nonneg (hf_nn x hx) p
  have hlhs_fin : ∫⁻ x in s, ENNReal.ofReal (f x ^ p) ∂μ < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int hfp_ae]
    exact ENNReal.ofReal_lt_top
  have hg_lint_eq : ∀ V : ℝ, ENNReal.ofReal (Real.exp (p * V)) * μ (S V) =
      ENNReal.ofReal (g V) := fun V ↦ by
    rw [← ENNReal.ofReal_toReal (hS_lt_top V).ne, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hlint_g_lt : ∫⁻ V : ℝ, ENNReal.ofReal (g V) < ⊤ := by
    simp_rw [← hg_lint_eq]
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (by simp [hp])] at hlayer
    exact hlhs_fin.ne hlayer
  have hg_int : Integrable g := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    have heq : (fun V : ℝ ↦ ‖g V‖ₑ) = fun V : ℝ ↦ ENNReal.ofReal (g V) := by
      ext V; rw [Real.eNorm_of_nonneg (hg_nn V)]
    simpa only [HasFiniteIntegral, heq] using hlint_g_lt
  refine ⟨hg_int, ?_⟩
  have h1 : ENNReal.ofReal (∫ x in s, f x ^ p ∂μ) = ENNReal.ofReal (p * ∫ V : ℝ, g V) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int hfp_ae, hlayer,
      ENNReal.ofReal_mul hp.le, ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn)]
    exact congrArg (ENNReal.ofReal p * ·) (lintegral_congr hg_lint_eq)
  have hnn1 : 0 ≤ ∫ x in s, f x ^ p ∂μ :=
    setIntegral_nonneg hs fun x hx ↦ Real.rpow_nonneg (hf_nn x hx) p
  have hnn2 : 0 ≤ p * ∫ V : ℝ, g V := mul_nonneg hp.le (integral_nonneg hg_nn)
  exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp h1

private lemma continuous_norm_riemannZeta_half_add_mul_I :
    Continuous fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
  have hdiff : Differentiable ℝ fun t : ℝ ↦ riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    have hne : (1 / 2 : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h ↦ by
      have hre := congrArg Complex.re h; simp at hre
    have hline : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℂ) + (u : ℂ) * Complex.I) Complex.I t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt).mul_const Complex.I).const_add (1 / 2 : ℂ)
    exact ((differentiableAt_riemannZeta hne).restrictScalars ℝ).comp t hline.differentiableAt
  exact hdiff.continuous.norm

/-- `ENNReal` layer-cake identity for `‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k)` on `[T, 2 * T]`,
specialized from `lintegral_rpow_eq_exp_layercake`. -/
theorem lintegral_norm_riemannZeta_rpow_eq_layercake {k : ℝ} (hk : 0 < k) (T : ℝ) :
    ∫⁻ t in Set.Icc T (2 * T),
        ENNReal.ofReal (‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k)) =
      ENNReal.ofReal (2 * k) * ∫⁻ V : ℝ,
        ENNReal.ofReal (Real.exp (2 * k * V)) *
          volume {t ∈ Set.Icc T (2 * T) |
            Real.exp V ≤ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖} :=
  lintegral_rpow_eq_exp_layercake measurableSet_Icc
    continuous_norm_riemannZeta_half_add_mul_I.measurable (fun _ _ ↦ norm_nonneg _)
    (by linarith : 0 < 2 * k)

/-- Bochner layer-cake identity and `Integrable` certificate for the exponentially weighted
tail measure of `‖riemannZeta (1 / 2 + t * I)‖` on `[T, 2 * T]`. -/
theorem integral_norm_riemannZeta_rpow_eq_layercake {k T : ℝ} (hk : 0 < k) (hT : 0 < T) :
    Integrable (fun V : ℝ ↦ Real.exp (2 * k * V) *
      (volume {t ∈ Set.Icc T (2 * T) |
        Real.exp V ≤ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖}).toReal) ∧
    ∫ t in T..(2 * T), ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k) =
      2 * k * ∫ V : ℝ, Real.exp (2 * k * V) *
        (volume {t ∈ Set.Icc T (2 * T) |
          Real.exp V ≤ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖}).toReal := by
  have h2k : 0 < 2 * k := by linarith
  have hfp_cont : Continuous fun t : ℝ ↦
      ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k) :=
    continuous_norm_riemannZeta_half_add_mul_I.rpow_const fun _ ↦ Or.inr h2k.le
  have hfin : (volume : Measure ℝ) (Set.Icc T (2 * T)) < ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hres := integral_rpow_eq_exp_layercake measurableSet_Icc
    continuous_norm_riemannZeta_half_add_mul_I.measurable (fun _ _ ↦ norm_nonneg _) h2k hfin
    hfp_cont.continuousOn.integrableOn_Icc
  refine ⟨hres.1, ?_⟩
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  exact hres.2

/-! ### Section 2: Complete-the-square Gaussian integration bound -/

/-- Exact Gaussian interval integral bound: for `a > 0`, `k ≥ 0`, and arbitrary `c, d : ℝ`, bounds
`∫ V in c..d, V * exp (2 * k * V - a * V ^ 2)` via completing the square and `integral_gaussian`. -/
theorem integral_mul_exp_sub_mul_sq_le {a k : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (c d : ℝ) :
    ∫ V in c..d, V * Real.exp (2 * k * V - a * V ^ 2) ≤
      Real.exp (k ^ 2 / a) * (1 / (2 * a) + (k / a) * (Real.sqrt Real.pi / Real.sqrt a)) := by
  let f₁ : ℝ → ℝ := fun V ↦ (V - k / a) * Real.exp (-a * (V - k / a) ^ 2)
  let f₂ : ℝ → ℝ := fun V ↦ Real.exp (-a * (V - k / a) ^ 2)
  have hf₁_cont : Continuous f₁ := by fun_prop
  have hf₂_cont : Continuous f₂ := by fun_prop
  have hf₁_int : IntervalIntegrable f₁ volume c d := hf₁_cont.intervalIntegrable c d
  have hf₂_int : IntervalIntegrable f₂ volume c d := hf₂_cont.intervalIntegrable c d
  have hdecomp : (fun V : ℝ ↦ V * Real.exp (2 * k * V - a * V ^ 2)) =
      fun V : ℝ ↦ Real.exp (k ^ 2 / a) * f₁ V + (Real.exp (k ^ 2 / a) * (k / a)) * f₂ V := by
    ext V
    have hexp : Real.exp (k ^ 2 / a) * Real.exp (-a * (V - k / a) ^ 2) =
        Real.exp (2 * k * V - a * V ^ 2) := by
      rw [← Real.exp_add]; congr 1; field_simp [ha.ne']; ring
    dsimp only [f₁, f₂]
    calc V * Real.exp (2 * k * V - a * V ^ 2)
        = V * (Real.exp (k ^ 2 / a) * Real.exp (-a * (V - k / a) ^ 2)) := by rw [hexp]
      _ = Real.exp (k ^ 2 / a) * ((V - k / a) * Real.exp (-a * (V - k / a) ^ 2)) +
            (Real.exp (k ^ 2 / a) * (k / a)) * Real.exp (-a * (V - k / a) ^ 2) := by ring
  rw [hdecomp, intervalIntegral.integral_add (hf₁_int.const_mul _) (hf₂_int.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  let F₁ : ℝ → ℝ := fun V ↦ -(1 / (2 * a)) * Real.exp (-a * (V - k / a) ^ 2)
  have hderiv : ∀ V : ℝ, HasDerivAt F₁ (f₁ V) V := fun V ↦ by
    have hu : HasDerivAt (fun x : ℝ ↦ x - k / a) 1 V := (hasDerivAt_id V).sub_const (k / a)
    have hq : HasDerivAt (fun x : ℝ ↦ -a * (x - k / a) ^ 2) (-2 * a * (V - k / a)) V :=
      ((hu.pow 2).const_mul (-a)).congr_deriv (by ring)
    exact (hq.exp.const_mul (-(1 / (2 * a)))).congr_deriv (by dsimp only [f₁]; field_simp [ha.ne'])
  have hpart1 : ∫ V in c..d, f₁ V ≤ 1 / (2 * a) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun V _ ↦ hderiv V) hf₁_int]
    have hsub_eq : F₁ d - F₁ c =
        (1 / (2 * a)) * (Real.exp (-a * (c - k / a) ^ 2) - Real.exp (-a * (d - k / a) ^ 2)) := by
      dsimp only [F₁]; ring
    have hexp_diff : Real.exp (-a * (c - k / a) ^ 2) - Real.exp (-a * (d - k / a) ^ 2) ≤ 1 := by
      have h1 : Real.exp (-a * (c - k / a) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (c - k / a)])
      linarith [Real.exp_pos (-a * (d - k / a) ^ 2)]
    rw [hsub_eq]
    simpa using mul_le_mul_of_nonneg_left hexp_diff (by positivity : 0 ≤ 1 / (2 * a))
  have hpart2 : ∫ V in c..d, f₂ V ≤ Real.sqrt Real.pi / Real.sqrt a := by
    by_cases hcd : c ≤ d
    · rw [intervalIntegral.integral_of_le hcd]
      have hint_base : Integrable (fun u : ℝ ↦ Real.exp (-a * u ^ 2)) volume :=
        integrable_exp_neg_mul_sq ha
      have hint_shift : Integrable f₂ volume := hint_base.comp_sub_right (k / a)
      have hle_univ : ∫ V in Set.Ioc c d, f₂ V ≤ ∫ V : ℝ, f₂ V :=
        setIntegral_le_integral hint_shift (ae_of_all _ fun V ↦ (Real.exp_pos _).le)
      have hshift_eq : ∫ V : ℝ, f₂ V = ∫ u : ℝ, Real.exp (-a * u ^ 2) :=
        integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-a * u ^ 2)) (k / a)
      have hgauss_eq : ∫ u : ℝ, Real.exp (-a * u ^ 2) = Real.sqrt Real.pi / Real.sqrt a := by
        rw [integral_gaussian a, Real.sqrt_div Real.pi_pos.le a]
      exact hle_univ.trans_eq (hshift_eq.trans hgauss_eq)
    · rw [intervalIntegral.integral_symm]
      have hnn : 0 ≤ ∫ V in d..c, f₂ V :=
        intervalIntegral.integral_nonneg (le_of_not_ge hcd) fun _ _ ↦ (Real.exp_pos _).le
      have hnonneg_rhs : 0 ≤ Real.sqrt Real.pi / Real.sqrt a := by positivity
      linarith
  have hsum : (∫ V in c..d, f₁ V) + (k / a) * (∫ V in c..d, f₂ V) ≤
      1 / (2 * a) + (k / a) * (Real.sqrt Real.pi / Real.sqrt a) :=
    add_le_add hpart1 (mul_le_mul_of_nonneg_left hpart2 (div_nonneg hk ha.le))
  calc Real.exp (k ^ 2 / a) * (∫ V in c..d, f₁ V) +
          (Real.exp (k ^ 2 / a) * (k / a)) * (∫ V in c..d, f₂ V)
      = Real.exp (k ^ 2 / a) * ((∫ V in c..d, f₁ V) + (k / a) * (∫ V in c..d, f₂ V)) := by ring
    _ ≤ Real.exp (k ^ 2 / a) * (1 / (2 * a) + (k / a) * (Real.sqrt Real.pi / Real.sqrt a)) :=
        mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le

/-! ### Section 3: Regime-by-regime upper-tail integral bounds -/

private lemma pointwise_regime_factor (b T L₂ k V E : ℝ) :
    Real.exp (2 * k * V) * (b * T * (V / Real.sqrt L₂) * Real.exp E) =
      (b * T / Real.sqrt L₂) * (V * Real.exp (2 * k * V + E)) := by
  rw [Real.exp_add]; ring

/-- Regime 0 bound (`V ≤ V₀`): `2 * k * ∫⁻ V ≤ V₀, exp(2kV) * vol(S(T, V)) ≤ T * exp(2kV₀)`. -/
theorem lintegral_regime0_le {k T : ℝ} (hk : 0 < k) (hT : 0 ≤ T) (V₀ : ℝ) :
    ENNReal.ofReal (2 * k) * ∫⁻ V in Set.Iic V₀,
        ENNReal.ofReal (Real.exp (2 * k * V)) *
          volume {t ∈ Set.Icc T (2 * T) |
            Real.exp V ≤ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖} ≤
      ENNReal.ofReal (T * Real.exp (2 * k * V₀)) := by
  let S : ℝ → Set ℝ := fun V ↦ {t ∈ Set.Icc T (2 * T) |
    Real.exp V ≤ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖}
  have hsub : ∀ V : ℝ, S V ⊆ Set.Icc T (2 * T) := fun _ _ ht ↦ ht.1
  have hvol : ∀ V : ℝ, volume (S V) ≤ ENNReal.ofReal T := fun V ↦
    (measure_mono (hsub V)).trans_eq (by rw [Real.volume_Icc]; congr 1; ring)
  have hmono : ∫⁻ V in Set.Iic V₀, ENNReal.ofReal (Real.exp (2 * k * V)) * volume (S V) ≤
      ∫⁻ V in Set.Iic V₀, ENNReal.ofReal (Real.exp (2 * k * V)) * ENNReal.ofReal T :=
    lintegral_mono fun V ↦ by gcongr; exact hvol V
  have hint : IntegrableOn (fun V : ℝ ↦ Real.exp (2 * k * V) * T) (Set.Iic V₀) :=
    (integrableOn_exp_mul_Iic (by linarith : 0 < 2 * k) V₀).mul_const T
  have heval : ∫⁻ V in Set.Iic V₀, ENNReal.ofReal (Real.exp (2 * k * V)) * ENNReal.ofReal T =
      ENNReal.ofReal (T * (Real.exp (2 * k * V₀) / (2 * k))) := by
    have hcongr : ∀ V : ℝ, ENNReal.ofReal (Real.exp (2 * k * V)) * ENNReal.ofReal T =
        ENNReal.ofReal (Real.exp (2 * k * V) * T) := fun V ↦ by
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [lintegral_congr hcongr,
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity),
      integral_mul_const, integral_exp_mul_Iic (by linarith) V₀]
    congr 1; ring
  have h1 := hmono.trans_eq heval
  calc ENNReal.ofReal (2 * k) * ∫⁻ V in Set.Iic V₀,
          ENNReal.ofReal (Real.exp (2 * k * V)) * volume (S V)
      ≤ ENNReal.ofReal (2 * k) * ENNReal.ofReal (T * (Real.exp (2 * k * V₀) / (2 * k))) := by
        gcongr
    _ = ENNReal.ofReal (T * Real.exp (2 * k * V₀)) := by
        rw [← ENNReal.ofReal_mul (by linarith)]
        congr 1; field_simp [(by linarith : (2 * k : ℝ) ≠ 0)]

/-- Parameterized Regime 1 integral bound on arbitrary `[c, d]` with decay parameter `α > 0`. -/
theorem integral_regime1_bound_le {b₁ k T L₂ α : ℝ} (hb₁ : 0 ≤ b₁) (hk : 0 ≤ k)
    (hT : 0 ≤ T) (hL₂ : 1 ≤ L₂) (hα : 0 < α) (c d : ℝ) :
    ∫ V in c..d,
        Real.exp (2 * k * V) *
          (b₁ * T * (V / Real.sqrt L₂) * Real.exp (-(V ^ 2 / L₂) * α)) ≤
      b₁ * T * L₂ * Real.exp (k ^ 2 * L₂ / α) *
        (1 / (2 * α) + k * Real.sqrt Real.pi / (α * Real.sqrt α)) := by
  have hL₂_pos : 0 < L₂ := by linarith
  have hsqrt_pos : 0 < Real.sqrt L₂ := Real.sqrt_pos.mpr hL₂_pos
  have hsqrt_le : Real.sqrt L₂ ≤ L₂ := by
    have : 1 ≤ Real.sqrt L₂ := Real.one_le_sqrt.mpr hL₂
    nlinarith [Real.sq_sqrt hL₂_pos.le]
  set a : ℝ := α / L₂
  have ha_pos : 0 < a := div_pos hα hL₂_pos
  have hrew : (fun V : ℝ ↦ Real.exp (2 * k * V) *
      (b₁ * T * (V / Real.sqrt L₂) * Real.exp (-(V ^ 2 / L₂) * α))) =
      fun V : ℝ ↦ (b₁ * T / Real.sqrt L₂) * (V * Real.exp (2 * k * V - a * V ^ 2)) := by
    ext V; rw [pointwise_regime_factor]; congr 3
    dsimp only [a]; field_simp [hL₂_pos.ne']; ring
  rw [hrew, intervalIntegral.integral_const_mul]
  have hgauss := integral_mul_exp_sub_mul_sq_le ha_pos hk c d
  have h1 : 1 / (2 * a) / Real.sqrt L₂ ≤ L₂ / (2 * α) := by
    have heq : 1 / (2 * a) / Real.sqrt L₂ = Real.sqrt L₂ / (2 * α) := by
      have hsq := Real.mul_self_sqrt hL₂_pos.le
      dsimp only [a]
      field_simp [hα.ne', hsqrt_pos.ne']
      linarith
    rw [heq]
    exact div_le_div_of_nonneg_right hsqrt_le (by positivity)
  have h2 : (k / a) * (Real.sqrt Real.pi / Real.sqrt a) / Real.sqrt L₂ =
      L₂ * (k * Real.sqrt Real.pi / (α * Real.sqrt α)) := by
    have hsq_a : Real.sqrt a = Real.sqrt α / Real.sqrt L₂ := by
      dsimp only [a]; exact Real.sqrt_div hα.le L₂
    rw [hsq_a]
    dsimp only [a]
    have hα_sqrt_ne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    field_simp [hα.ne', hα_sqrt_ne, hL₂_pos.ne', hsqrt_pos.ne']
  have hpref : (1 / (2 * a) + (k / a) * (Real.sqrt Real.pi / Real.sqrt a)) / Real.sqrt L₂ ≤
      L₂ * (1 / (2 * α) + k * Real.sqrt Real.pi / (α * Real.sqrt α)) := by
    rw [add_div, h2, mul_add, mul_one_div]
    exact add_le_add h1 le_rfl
  have hk2_eq : k ^ 2 / a = k ^ 2 * L₂ / α := by
    dsimp only [a]; rw [div_div_eq_mul_div]
  calc (b₁ * T / Real.sqrt L₂) * ∫ V in c..d, V * Real.exp (2 * k * V - a * V ^ 2)
      ≤ (b₁ * T / Real.sqrt L₂) *
          (Real.exp (k ^ 2 / a) *
            (1 / (2 * a) + (k / a) * (Real.sqrt Real.pi / Real.sqrt a))) :=
        mul_le_mul_of_nonneg_left hgauss (by positivity)
    _ = b₁ * T * Real.exp (k ^ 2 * L₂ / α) *
          ((1 / (2 * a) + (k / a) * (Real.sqrt Real.pi / Real.sqrt a)) / Real.sqrt L₂) := by
        rw [hk2_eq]; ring
    _ ≤ b₁ * T * Real.exp (k ^ 2 * L₂ / α) *
          (L₂ * (1 / (2 * α) + k * Real.sqrt Real.pi / (α * Real.sqrt α))) :=
        mul_le_mul_of_nonneg_left hpref (by positivity)
    _ = b₁ * T * L₂ * Real.exp (k ^ 2 * L₂ / α) *
          (1 / (2 * α) + k * Real.sqrt Real.pi / (α * Real.sqrt α)) := by ring

/-- Parameterized Regime 2 split integral bound on `[c, d]` split at `W`, for general `s > 0`
and `k ≥ 0`. -/
theorem integral_regime2_split_bound_le {b₂ k s T L₂ L₃ μ c W d : ℝ}
    (hb₂ : 0 ≤ b₂) (hk : 0 ≤ k) (hs : 0 < s) (hT : 0 ≤ T) (hL₂ : 1 ≤ L₂) (hL₃ : 0 < L₃)
    (hμ : 0 < μ) (hcW : c ≤ W) (hWd : W ≤ d) (hd_hi : μ * d < L₂ * L₃)
    (hW_lo : (2 * k + 1) * L₂ / (1 - μ * d / (L₂ * L₃)) ^ 2 ≤ W)
    (hW_hi : μ * W / (L₂ * L₃) ≤ s / (2 * (2 * k ^ 2 + s))) :
    ∫ V in c..d,
        Real.exp (2 * k * V) *
          (b₂ * T * (V / Real.sqrt L₂) *
            Real.exp (-(V ^ 2 / L₂) * (1 - μ * V / (L₂ * L₃)) ^ 2)) ≤
      b₂ * (2 + 8 * Real.sqrt Real.pi * k) * T * L₂ *
        Real.exp ((k ^ 2 + s / 2) * L₂) + b₂ * T := by
  have hL₂_pos : 0 < L₂ := by linarith
  have hden_pos : 0 < 1 - μ * d / (L₂ * L₃) := by
    have : μ * d / (L₂ * L₃) < 1 := (div_lt_one (mul_pos hL₂_pos hL₃)).mpr hd_hi
    linarith
  have hW_pos : 0 < W := lt_of_lt_of_le (by positivity) hW_lo
  let g : ℝ → ℝ := fun V ↦ Real.exp (2 * k * V) *
    (b₂ * T * (V / Real.sqrt L₂) * Real.exp (-(V ^ 2 / L₂) * (1 - μ * V / (L₂ * L₃)) ^ 2))
  have hg_cont : Continuous g := by fun_prop
  have hsplit : ∫ V in c..d, g V = (∫ V in c..W, g V) + ∫ V in W..d, g V :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable c W) (hg_cont.intervalIntegrable W d)).symm
  have hpart1 : ∫ V in c..W, g V ≤
      b₂ * (2 + 8 * Real.sqrt Real.pi * k) * T * L₂ * Real.exp ((k ^ 2 + s / 2) * L₂) := by
    let c' : ℝ := max c 0
    have hc'_nn : 0 ≤ c' := le_max_right c 0
    have hc'_W : c' ≤ W := max_le hcW hW_pos.le
    have hc_le_part : ∫ V in c..W, g V ≤ ∫ V in c'..W, g V := by
      by_cases hc : c ≤ 0
      · have hc'0 : c' = 0 := max_eq_right hc
        rw [hc'0, ← intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable c 0) (hg_cont.intervalIntegrable 0 W)]
        have hnonpos : ∫ V in c..0, g V ≤ 0 := by
          have hneg : 0 ≤ ∫ V in c..0, -g V := by
            refine intervalIntegral.integral_nonneg hc fun V hV ↦ ?_
            have hV_nonpos : V ≤ 0 := hV.2
            have h1 : 0 ≤ Real.exp (2 * k * V) * (b₂ * T / Real.sqrt L₂) *
                Real.exp (-(V ^ 2 / L₂) * (1 - μ * V / (L₂ * L₃)) ^ 2) := by positivity
            have h2 : g V = -(Real.exp (2 * k * V) * (b₂ * T / Real.sqrt L₂) *
                Real.exp (-(V ^ 2 / L₂) * (1 - μ * V / (L₂ * L₃)) ^ 2) * (-V)) := by
              dsimp only [g]; ring
            rw [h2, neg_neg]
            exact mul_nonneg h1 (neg_nonneg.mpr hV_nonpos)
          rw [intervalIntegral.integral_neg] at hneg
          linarith
        linarith
      · rw [show c' = c from max_eq_left (le_of_not_ge hc)]
    let δ : ℝ := μ * W / (L₂ * L₃)
    let r : ℝ := s / (2 * k ^ 2 + s)
    let α : ℝ := (1 - δ) ^ 2
    have hr_le1 : r ≤ 1 := by
      dsimp only [r]; rw [div_le_one (by positivity)]; nlinarith
    have hδ_r : δ ≤ r / 2 := by
      calc δ ≤ s / (2 * (2 * k ^ 2 + s)) := hW_hi
        _ = r / 2 := by dsimp only [r]; rw [div_div, mul_comm (2 * k ^ 2 + s) 2]
    have hδ_half : δ ≤ 1 / 2 := hδ_r.trans (by linarith)
    have hα_lo : (1 / 4 : ℝ) ≤ α := by
      calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
        _ ≤ (1 - δ) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have hα_pos : 0 < α := lt_of_lt_of_le (by norm_num) hα_lo
    have hα_r : 1 - r ≤ α := by
      have hsq : (1 - r / 2) ^ 2 ≤ (1 - δ) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith [sq_nonneg r]
    have h1mr : 1 - r = k ^ 2 / (k ^ 2 + s / 2) := by
      dsimp only [r]; field_simp [(by positivity : 2 * k ^ 2 + s ≠ 0)]; ring
    have hk2_α : k ^ 2 * L₂ / α ≤ (k ^ 2 + s / 2) * L₂ := by
      have hk2_base : k ^ 2 / α ≤ k ^ 2 + s / 2 := by
        rw [div_le_iff₀ hα_pos]
        have h1 : k ^ 2 / (k ^ 2 + s / 2) ≤ α := h1mr ▸ hα_r
        rw [div_le_iff₀ (by positivity)] at h1
        linarith
      calc k ^ 2 * L₂ / α = (k ^ 2 / α) * L₂ := by ring
        _ ≤ (k ^ 2 + s / 2) * L₂ := mul_le_mul_of_nonneg_right hk2_base hL₂_pos.le
    have hpt1 : ∀ V ∈ Set.Icc c' W,
        g V ≤ Real.exp (2 * k * V) *
          (b₂ * T * (V / Real.sqrt L₂) * Real.exp (-(V ^ 2 / L₂) * α)) := fun V hV ↦ by
      have hV_nn : 0 ≤ V := hc'_nn.trans hV.1
      have hμV : μ * V / (L₂ * L₃) ≤ δ := by
        dsimp only [δ]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV.2 hμ.le) (by positivity)
      have hsq_le : α ≤ (1 - μ * V / (L₂ * L₃)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have hexp_le : -(V ^ 2 / L₂) * (1 - μ * V / (L₂ * L₃)) ^ 2 ≤ -(V ^ 2 / L₂) * α := by
        have h1 : (V ^ 2 / L₂) * α ≤ (V ^ 2 / L₂) * (1 - μ * V / (L₂ * L₃)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
        linarith
      dsimp only [g]
      gcongr
    have hmaj1_cont : Continuous fun V : ℝ ↦
        Real.exp (2 * k * V) * (b₂ * T * (V / Real.sqrt L₂) * Real.exp (-(V ^ 2 / L₂) * α)) := by
      fun_prop
    have hint1 := intervalIntegral.integral_mono_on (μ := volume) hc'_W
      (hg_cont.intervalIntegrable (μ := volume) c' W)
      (hmaj1_cont.intervalIntegrable (μ := volume) c' W) hpt1
    have hreg1 := integral_regime1_bound_le hb₂ hk hT hL₂ hα_pos c' W
    have hsqrt_α : 1 / 2 ≤ Real.sqrt α := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by norm_num; exact hα_lo)
    have h1_bound : 1 / (2 * α) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h2_bound : k * Real.sqrt Real.pi / (α * Real.sqrt α) ≤ 8 * Real.sqrt Real.pi * k := by
      have hden_lo : (1 / 8 : ℝ) ≤ α * Real.sqrt α := by
        calc (1 / 8 : ℝ) = (1 / 4) * (1 / 2) := by norm_num
          _ ≤ α * Real.sqrt α := mul_le_mul hα_lo hsqrt_α (by norm_num) (by positivity)
      have hinv : 1 / (α * Real.sqrt α) ≤ 8 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      calc k * Real.sqrt Real.pi / (α * Real.sqrt α)
          = (k * Real.sqrt Real.pi) * (1 / (α * Real.sqrt α)) := by ring
        _ ≤ (k * Real.sqrt Real.pi) * 8 := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = 8 * Real.sqrt Real.pi * k := by ring
    have hpref : 1 / (2 * α) + k * Real.sqrt Real.pi / (α * Real.sqrt α) ≤
        2 + 8 * Real.sqrt Real.pi * k := add_le_add h1_bound h2_bound
    calc ∫ V in c..W, g V
        ≤ ∫ V in c'..W, g V := hc_le_part
      _ ≤ b₂ * T * L₂ * Real.exp (k ^ 2 * L₂ / α) *
            (1 / (2 * α) + k * Real.sqrt Real.pi / (α * Real.sqrt α)) :=
          hint1.trans hreg1
      _ ≤ b₂ * T * L₂ * Real.exp ((k ^ 2 + s / 2) * L₂) * (2 + 8 * Real.sqrt Real.pi * k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hk2_α) (by positivity))
            hpref (by positivity) (by positivity)
      _ = b₂ * (2 + 8 * Real.sqrt Real.pi * k) * T * L₂ * Real.exp ((k ^ 2 + s / 2) * L₂) := by
          ring
  have hpart2 : ∫ V in W..d, g V ≤ b₂ * T := by
    have hpt2 : ∀ V ∈ Set.Icc W d, g V ≤ (b₂ * T / Real.sqrt L₂) * (V * Real.exp (-V)) :=
      fun V hV ↦ by
        have hV_pos : 0 < V := lt_of_lt_of_le hW_pos hV.1
        have hden_le : 1 - μ * d / (L₂ * L₃) ≤ 1 - μ * V / (L₂ * L₃) := by
          have : μ * V / (L₂ * L₃) ≤ μ * d / (L₂ * L₃) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV.2 hμ.le) (by positivity)
          linarith
        have hsq_le : (1 - μ * d / (L₂ * L₃)) ^ 2 ≤ (1 - μ * V / (L₂ * L₃)) ^ 2 :=
          pow_le_pow_left₀ hden_pos.le hden_le 2
        have hW_mul : (2 * k + 1) * L₂ ≤ W * (1 - μ * d / (L₂ * L₃)) ^ 2 :=
          (div_le_iff₀ (sq_pos_of_pos hden_pos)).mp hW_lo
        have hV_mul : (2 * k + 1) * L₂ ≤ V * (1 - μ * V / (L₂ * L₃)) ^ 2 := by
          calc (2 * k + 1) * L₂ ≤ W * (1 - μ * d / (L₂ * L₃)) ^ 2 := hW_mul
            _ ≤ V * (1 - μ * V / (L₂ * L₃)) ^ 2 :=
              mul_le_mul hV.1 hsq_le (sq_nonneg _) hV_pos.le
        have hexp_le : 2 * k * V + -(V ^ 2 / L₂) * (1 - μ * V / (L₂ * L₃)) ^ 2 ≤ -V := by
          have h1 : (2 * k + 1) * V ≤ (V ^ 2 / L₂) * (1 - μ * V / (L₂ * L₃)) ^ 2 := by
            have h2 := mul_le_mul_of_nonneg_right hV_mul (div_nonneg hV_pos.le hL₂_pos.le)
            calc (2 * k + 1) * V = (2 * k + 1) * L₂ * (V / L₂) := by field_simp [hL₂_pos.ne']
              _ ≤ V * (1 - μ * V / (L₂ * L₃)) ^ 2 * (V / L₂) := h2
              _ = (V ^ 2 / L₂) * (1 - μ * V / (L₂ * L₃)) ^ 2 := by ring
          linarith
        rw [show g V = _ from pointwise_regime_factor b₂ T L₂ k V _]; gcongr
    have hmaj2_cont : Continuous fun V : ℝ ↦ (b₂ * T / Real.sqrt L₂) * (V * Real.exp (-V)) := by
      fun_prop
    have hint2 := intervalIntegral.integral_mono_on (μ := volume) hWd
      (hg_cont.intervalIntegrable (μ := volume) W d)
      (hmaj2_cont.intervalIntegrable (μ := volume) W d) hpt2
    rw [intervalIntegral.integral_const_mul] at hint2
    have hderiv_ve : ∀ V : ℝ,
        HasDerivAt (fun x : ℝ ↦ -(x + 1) * Real.exp (-x)) (V * Real.exp (-V)) V := fun V ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -(x + 1)) (-1) V := ((hasDerivAt_id V).add_const 1).neg
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-V)) V := by
        simpa using (hasDerivAt_neg V).exp
      exact (h1.mul h2).congr_deriv (by ring)
    have heval2 : ∫ V in W..d, V * Real.exp (-V) ≤ 1 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun V _ ↦ hderiv_ve V)
        ((by fun_prop : Continuous fun V : ℝ ↦ V * Real.exp (-V)).intervalIntegrable W d)]
      have hd_nn : 0 ≤ (d + 1) * Real.exp (-d) := by
        have : 0 ≤ d := hW_pos.le.trans hWd
        positivity
      have hW_le : (W + 1) * Real.exp (-W) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos W)]
        exact Real.add_one_le_exp W
      linarith
    calc ∫ V in W..d, g V
        ≤ (b₂ * T / Real.sqrt L₂) * 1 :=
          hint2.trans (mul_le_mul_of_nonneg_left heval2 (by positivity))
      _ = b₂ * T / Real.sqrt L₂ := mul_one _
      _ ≤ b₂ * T := div_le_self (by positivity) (Real.one_le_sqrt.mpr hL₂)
  rw [hsplit]
  exact add_le_add hpart1 hpart2

/-- Parameterized Regime 3 integral bound on `(c, ∞)` with `c ≥ exp((2 * k + 1) / κ)`. -/
theorem lintegral_regime3_bound_le {b₃ k T κ c : ℝ} (hb₃ : 0 ≤ b₃) (hk : 0 < k) (hT : 0 ≤ T)
    (hκ : 0 < κ) (hc : Real.exp ((2 * k + 1) / κ) ≤ c) :
    ENNReal.ofReal (2 * k) * ∫⁻ V in Set.Ioi c,
        ENNReal.ofReal (Real.exp (2 * k * V) * (b₃ * T * Real.exp (-κ * V * Real.log V))) ≤
      ENNReal.ofReal (2 * b₃ * k * T) := by
  have hc_pos : 0 < c := lt_of_lt_of_le (Real.exp_pos _) hc
  have hpt : ∀ V ∈ Set.Ioi c,
      ENNReal.ofReal (Real.exp (2 * k * V) * (b₃ * T * Real.exp (-κ * V * Real.log V))) ≤
      ENNReal.ofReal (b₃ * T * Real.exp (-V)) := fun V hV ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    have hV_gt : c < V := hV
    have hV_pos : 0 < V := hc_pos.trans hV_gt
    have hlogV : (2 * k + 1) / κ ≤ Real.log V := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (hc.trans hV_gt.le)
    have hκlogV : 2 * k + 1 ≤ κ * Real.log V := by
      calc 2 * k + 1 = κ * ((2 * k + 1) / κ) := by field_simp [hκ.ne']
        _ ≤ κ * Real.log V := mul_le_mul_of_nonneg_left hlogV hκ.le
    have hexp_le : 2 * k * V + (-κ * V * Real.log V) ≤ -V := by
      have h1 : (2 * k + 1) * V ≤ κ * V * Real.log V := by
        calc (2 * k + 1) * V ≤ (κ * Real.log V) * V := mul_le_mul_of_nonneg_right hκlogV hV_pos.le
          _ = κ * V * Real.log V := by ring
      linarith
    have heq : Real.exp (2 * k * V) * (b₃ * T * Real.exp (-κ * V * Real.log V)) =
        b₃ * T * Real.exp (2 * k * V + (-κ * V * Real.log V)) := by
      rw [Real.exp_add]; ring
    rw [heq]; gcongr
  have hmono : ∫⁻ V in Set.Ioi c,
        ENNReal.ofReal (Real.exp (2 * k * V) * (b₃ * T * Real.exp (-κ * V * Real.log V))) ≤
      ∫⁻ V in Set.Ioi c, ENNReal.ofReal (b₃ * T * Real.exp (-V)) :=
    setLIntegral_mono' measurableSet_Ioi hpt
  have hint_neg : IntegrableOn (fun V : ℝ ↦ Real.exp (-V)) (Set.Ioi c) :=
    integrableOn_exp_neg_Ioi c
  have hint : IntegrableOn (fun V : ℝ ↦ b₃ * T * Real.exp (-V)) (Set.Ioi c) :=
    Integrable.const_mul hint_neg (b₃ * T)
  have heval : ∫⁻ V in Set.Ioi c, ENNReal.ofReal (b₃ * T * Real.exp (-V)) =
      ENNReal.ofReal (b₃ * T * Real.exp (-c)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity),
      integral_const_mul, integral_exp_neg_Ioi c]
  have hexp_le1 : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1 := hmono.trans_eq heval
  calc ENNReal.ofReal (2 * k) * ∫⁻ V in Set.Ioi c, _
      ≤ ENNReal.ofReal (2 * k) * ENNReal.ofReal (b₃ * T * Real.exp (-c)) := by gcongr
    _ = ENNReal.ofReal (2 * b₃ * k * T * Real.exp (-c)) := by
        rw [← ENNReal.ofReal_mul (by linarith)]; congr 1; ring
    _ ≤ ENNReal.ofReal (2 * b₃ * k * T) := ENNReal.ofReal_le_ofReal (by
        calc 2 * b₃ * k * T * Real.exp (-c) ≤ 2 * b₃ * k * T * 1 :=
              mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
          _ = 2 * b₃ * k * T := mul_one _)

end PaperLib.NumberTheory.ZetaMoments
