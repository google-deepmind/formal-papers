module

public import PaperLib.InformationTheory.KullbackLeibler.Transport
public import TauCeti.Probability.Concentration.Poincare.Herbst
public import TauCeti.Probability.Distributions.Rademacher.Basic

import TauCeti.Analysis.SpecialFunctions.Exp.Half

/-!
# The Herbst Argument, Sub-Gaussian Tails, and Transportation–Entropy Inequalities

This module complements `TauCeti.Probability.Concentration.Poincare.Herbst` (which establishes
the Lipschitz Herbst theorem on finite-dimensional spaces for
`MeasureTheory.Measure.LogSobolevInequality`) with infinite-dimensional smooth `K`-gradient Herbst
bounds, the one-sided Lipschitz tail bound, the Otto–Villani / Bobkov–Götze deduction of Marton's
`L¹` transportation–entropy inequality (`InformationTheory.HasTransportEntropy`), and separation
witnesses on `ℝ`.

1. **Bounded smooth Herbst differential inequality**: applying `μ.LogSobolevInequality C` to
   `x ↦ exp (s * g x / 2)` (`s > 0`) for bounded smooth `g` with `‖fderiv ℝ g x‖ ≤ K` bounds the
   derivative of `s ↦ log (∫ exp (s * g) dμ) / s` by `C * K² / 2` and yields `(C * K ^ 2)`-MGF
   bounds.
2. **Unbounded smooth `K`-gradient Herbst theorem on general normed spaces**: via a smooth
   `1`-Lipschitz odd saturation `smoothSat` and median-based control of truncated means, any smooth
   `f : E → ℝ` with `‖fderiv ℝ f x‖ ≤ K` (without boundedness or integrability hypotheses) has
   finite exponential moments of all orders, is `μ`-integrable, and satisfies centered
   `(C * K ^ 2)`-sub-Gaussian MGF and tail bounds.
3. **One-sided `K`-Lipschitz tail bound on finite-dimensional normed spaces**: derived directly
   from `MeasureTheory.Measure.LogSobolevInequality.hasSubgaussianMGF_of_lipschitzWith` in
   `TauCeti.Probability.Concentration.Poincare.Herbst`.
4. **Otto–Villani / Bobkov–Götze `L¹` transportation–entropy inequality**: Bobkov–Götze duality
   (`InformationTheory.hasTransportEntropy_iff_forall_lipschitzWith_hasSubgaussianMGF`) deduces
   `InformationTheory.HasTransportEntropy μ C` and `W₁(ν, μ)² ≤ 2 * C * klDiv ν μ`.
5. **Domain-authentic witnesses and strict separation**: on `ℝ`, Dirac measures satisfy
   `LogSobolevInequality` and `HasTransportEntropy` at constant `0`, while
   `TauCeti.Probability.rademacherMeasure` satisfies `HasTransportEntropy 1` yet fails both
   `PoincareInequality` and `LogSobolevInequality` for every real constant.

## Main declarations

* `MeasureTheory.Measure.LogSobolevInequality`
    `.hasSubgaussianMGF_sub_integral_of_bdd_of_norm_fderiv_le`
* `MeasureTheory.Measure.LogSobolevInequality.integrable_exp_mul_of_norm_fderiv_le`,
  `MeasureTheory.Measure.LogSobolevInequality.integrable_of_norm_fderiv_le`,
  `MeasureTheory.Measure.LogSobolevInequality.hasSubgaussianMGF_sub_integral_of_norm_fderiv_le`,
  `MeasureTheory.Measure.LogSobolevInequality.measureReal_sub_integral_ge_le_of_norm_fderiv_le`,
  `MeasureTheory.Measure.LogSobolevInequality.measureReal_abs_sub_integral_ge_le_of_norm_fderiv_le`
* `MeasureTheory.Measure.LogSobolevInequality.measureReal_sub_integral_ge_le_of_lipschitzWith`
* `MeasureTheory.Measure.LogSobolevInequality.hasTransportEntropy`,
  `MeasureTheory.Measure.LogSobolevInequality.wassersteinEDist_sq_le_klDiv`,
  `MeasureTheory.Measure.LogSobolevInequality.wassersteinEDist_sq_le_klDiv_of_pos`
* `MeasureTheory.Measure.logSobolevInequality_dirac_zero`,
  `MeasureTheory.Measure.logSobolevInequality_dirac`,
  `MeasureTheory.Measure.not_poincareInequality_rademacherMeasure`,
  `MeasureTheory.Measure.not_logSobolevInequality_rademacherMeasure`,
  `MeasureTheory.Measure.exists_hasTransportEntropy_and_not_poincareInequality`

## References

* Shahar Mendelson, Grigoris Paouris, Roman Vershynin, *Can we spot a fake?*, arXiv:2410.18880
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff Topology NNReal ENNReal

namespace MeasureTheory.Measure

section SubgaussianHelpers

private lemma lintegral_exp_mul_le_of_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {gseq : ℕ → Ω → ℝ} {g : Ω → ℝ} {B : ℝ} (hgseq_meas : ∀ n, Measurable (gseq n))
    (htend : ∀ x, Tendsto (fun n ↦ gseq n x) atTop (𝓝 (g x))) {t : ℝ}
    (hint : ∀ n, Integrable (fun x ↦ exp (t * gseq n x)) μ)
    (hle : ∀ n, ∫ x, exp (t * gseq n x) ∂μ ≤ exp B) :
    ∫⁻ x, ENNReal.ofReal (exp (t * g x)) ∂μ ≤ ENNReal.ofReal (exp B) := by
  have hlim (x : Ω) : Tendsto (fun n ↦ ENNReal.ofReal (exp (t * gseq n x))) atTop
      (𝓝 (ENNReal.ofReal (exp (t * g x)))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((continuous_exp.tendsto _).comp (tendsto_const_nhds.mul (htend x)))
  calc ∫⁻ x, ENNReal.ofReal (exp (t * g x)) ∂μ
      = ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (exp (t * gseq n x))) atTop ∂μ :=
        lintegral_congr fun x ↦ (hlim x).liminf_eq.symm
    _ ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (exp (t * gseq n x)) ∂μ) atTop :=
        lintegral_liminf_le (f := fun n x ↦ ENNReal.ofReal (exp (t * gseq n x)))
          fun n ↦ ENNReal.measurable_ofReal.comp ((hgseq_meas n).const_mul t).exp
    _ ≤ ⨆ n, ∫⁻ x, ENNReal.ofReal (exp (t * gseq n x)) ∂μ :=
        le_trans liminf_le_limsup limsup_le_iSup
    _ ≤ ENNReal.ofReal (exp B) := iSup_le fun n ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (hint n) (.of_forall fun _ ↦ (exp_pos _).le)]
        exact ENNReal.ofReal_le_ofReal (hle n)

private lemma hasSubgaussianMGF_of_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {gseq : ℕ → Ω → ℝ} {g : Ω → ℝ} {c : ℝ≥0} (hg : Measurable g)
    (hgseq_meas : ∀ n, Measurable (gseq n)) (hsub : ∀ n, HasSubgaussianMGF (gseq n) c μ)
    (htend : ∀ x, Tendsto (fun n ↦ gseq n x) atTop (𝓝 (g x))) :
    HasSubgaussianMGF g c μ := by
  have hbound (t : ℝ) := lintegral_exp_mul_le_of_tendsto hgseq_meas htend
    (fun n ↦ (hsub n).integrable_exp_mul t) (fun n ↦ (hsub n).mgf_le t)
  have hint (t : ℝ) : Integrable (fun x ↦ exp (t * g x)) μ :=
    (integrable_toReal_of_lintegral_ne_top
      (ENNReal.measurable_ofReal.comp (hg.const_mul t).exp).aemeasurable
      ((hbound t).trans_lt ENNReal.ofReal_lt_top).ne).congr
      (.of_forall fun x ↦ ENNReal.toReal_ofReal (exp_pos _).le)
  refine ⟨hint, fun t ↦ (ENNReal.ofReal_le_ofReal_iff (exp_pos _).le).mp ?_⟩
  rw [mgf, ofReal_integral_eq_lintegral_ofReal (hint t) (.of_forall fun _ ↦ (exp_pos _).le)]
  exact hbound t

private lemma measureReal_ge_le_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {C K : ℝ≥0}
    (h : HasSubgaussianMGF X (C * K ^ 2) μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {x | ε ≤ X x} ≤ exp (-ε ^ 2 / (2 * (C : ℝ) * (K : ℝ) ^ 2)) := by
  have hc : 2 * ((C * K ^ 2 : ℝ≥0) : ℝ) = 2 * (C : ℝ) * (K : ℝ) ^ 2 := by push_cast; ring
  simpa only [hc] using h.measure_ge_le hε

private lemma measureReal_abs_ge_le_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {C K : ℝ≥0}
    (h : HasSubgaussianMGF X (C * K ^ 2) μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {x | ε ≤ |X x|} ≤ 2 * exp (-ε ^ 2 / (2 * (C : ℝ) * (K : ℝ) ^ 2)) := by
  have hsub : {x | ε ≤ |X x|} ⊆ {x | ε ≤ X x} ∪ {x | ε ≤ (-X) x} := fun x hx ↦ by
    rw [mem_ofPred_eq, le_abs'] at hx
    exact hx.elim (fun h1 ↦ Or.inr (by simp only [mem_ofPred_eq, Pi.neg_apply]; linarith)) Or.inl
  calc μ.real {x | ε ≤ |X x|}
      ≤ μ.real {x | ε ≤ X x} + μ.real {x | ε ≤ (-X) x} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ exp (-ε ^ 2 / (2 * (C : ℝ) * (K : ℝ) ^ 2)) +
          exp (-ε ^ 2 / (2 * (C : ℝ) * (K : ℝ) ^ 2)) :=
        add_le_add (measureReal_ge_le_of_hasSubgaussianMGF h hε)
          (measureReal_ge_le_of_hasSubgaussianMGF h.neg hε)
    _ = 2 * exp (-ε ^ 2 / (2 * (C : ℝ) * (K : ℝ) ^ 2)) := by ring

end SubgaussianHelpers

/-! ### Part 1: Bounded smooth Herbst differential inequality and MGF bound -/

section BoundedSmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ]

private lemma log_integral_exp_mul_le_of_bdd {C K : ℝ≥0} (hLSI : μ.LogSobolevInequality C)
    {g : E → ℝ} (hg : ContDiff ℝ ∞ g) {M : ℝ} (hM : ∀ x, |g x| ≤ M)
    (hgd : ∀ x, ‖fderiv ℝ g x‖ ≤ K) {t : ℝ} (ht : 0 < t) :
    Real.log (∫ x, exp (t * g x) ∂μ) ≤
      t * (∫ x, g x ∂μ) + (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 / 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg (g 0)).trans (hM 0)
  have hgm : Measurable g := hg.continuous.measurable
  let Z : ℝ → ℝ := fun s ↦ ∫ x, exp (s * g x) ∂μ
  have hZ_int (s : ℝ) : Integrable (fun x ↦ exp (s * g x)) μ :=
    integrable_exp_mul_of_mem_Icc (a := -M) (b := M) hgm.aemeasurable
      (.of_forall fun x ↦ abs_le.mp (hM x))
  have hZ_pos (s : ℝ) : 0 < Z s := integral_exp_pos (hZ_int s)
  have h_int_mem (s : ℝ) : s ∈ interior (integrableExpSet g μ) := by
    simp [integrableExpSet, hZ_int]
  have hlogZ_deriv (s : ℝ) : HasDerivAt (fun u ↦ Real.log (Z u))
      ((∫ x, g x * exp (s * g x) ∂μ) / Z s) s :=
    (hasDerivAt_mgf (h_int_mem s)).log (hZ_pos s).ne'
  let H : ℝ → ℝ := fun s ↦ Real.log (Z s) / s
  have hH_hasDeriv {s : ℝ} (hs : 0 < s) : HasDerivAt H
      (((∫ x, g x * exp (s * g x) ∂μ) / Z s * s - Real.log (Z s) * 1) / s ^ 2) s :=
    (hlogZ_deriv s).div (hasDerivAt_id s) hs.ne'
  have hH_deriv_le {s : ℝ} (hs : 0 < s) : deriv H s ≤ (C : ℝ) * (K : ℝ) ^ 2 / 2 := by
    let fs : E → ℝ := fun x ↦ exp (s * g x / 2)
    have hfs_smooth : ContDiff ℝ ∞ fs := by dsimp [fs]; fun_prop
    have hfs_sq (x : E) : fs x ^ 2 = exp (s * g x) := by
      dsimp [fs]; rw [pow_two, Real.exp_half_mul_exp_half]
    have hfs_deriv (x : E) : ‖fderiv ℝ fs x‖ ≤ |s| / 2 * (K : ℝ) * exp (s * g x / 2) := by
      have hgd_at : DifferentiableAt ℝ g x := (hg.differentiable (by simp)).differentiableAt
      have hfeq : fs = fun y ↦ exp (((s / 2 : ℝ) • g) y) := by
        ext y; simp only [fs, Pi.smul_apply, smul_eq_mul]; congr 1; ring
      rw [hfeq, fderiv_exp (hgd_at.const_smul _), fderiv_const_smul hgd_at, norm_smul, norm_smul,
        Real.norm_eq_abs, abs_of_pos (exp_pos _), Real.norm_eq_abs, abs_div, abs_two,
        show ((s / 2 : ℝ) • g) x = s * g x / 2 by simp only [Pi.smul_apply, smul_eq_mul]; ring]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hgd x) (by positivity)) (exp_pos _).le).trans_eq (by ring)
    have hfs_fderiv : MemLp (fun x ↦ ‖fderiv ℝ fs x‖) 2 μ := by
      refine MemLp.of_bound ((hfs_smooth.continuous_fderiv (by simp)).norm.aestronglyMeasurable)
        (|s| / 2 * (K : ℝ) * exp (|s| * M / 2)) (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      refine (hfs_deriv x).trans ?_
      have hsx : s * g x / 2 ≤ |s| * M / 2 := by
        refine div_le_div_of_nonneg_right ((le_abs_self _).trans ?_) zero_le_two
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg s)
      gcongr
    have hfs2_int : Integrable (fun x ↦ fs x ^ 2) μ := by simp_rw [hfs_sq]; exact hZ_int s
    have hfs2log_int : Integrable (fun x ↦ fs x ^ 2 * Real.log (fs x ^ 2)) μ := by
      have heq (x : E) : fs x ^ 2 * Real.log (fs x ^ 2) = s * (g x * exp (s * g x)) := by
        rw [hfs_sq, Real.log_exp]; ring
      simp_rw [heq]
      have hmeas_ge : Measurable fun x ↦ g x * exp (s * g x) := hgm.mul (hgm.const_mul s).exp
      refine (Integrable.of_bound hmeas_ge.aestronglyMeasurable
        (M * exp (|s| * M)) (.of_forall fun x ↦ ?_)).const_mul s
      change ‖g x * exp (s * g x)‖ ≤ M * exp (|s| * M)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      refine mul_le_mul (hM x) (exp_le_exp.mpr ((le_abs_self _).trans ?_)) (exp_pos _).le hM0
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg s)
    have hlsi := hLSI.apply fs hfs_smooth hfs_fderiv hfs2_int hfs2log_int
    rw [Measure.entropy_def] at hlsi
    simp_rw [hfs_sq, Real.log_exp] at hlsi
    have hint_lhs : ∫ x, exp (s * g x) * (s * g x) ∂μ = s * ∫ x, g x * exp (s * g x) ∂μ := by
      rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun x ↦ by ring)
    have hgrad_le : ∫ x, ‖fderiv ℝ fs x‖ ^ 2 ∂μ ≤ s ^ 2 / 4 * (K : ℝ) ^ 2 * Z s := by
      have hpt (x : E) : ‖fderiv ℝ fs x‖ ^ 2 ≤ s ^ 2 / 4 * (K : ℝ) ^ 2 * exp (s * g x) := by
        calc ‖fderiv ℝ fs x‖ ^ 2
            ≤ (|s| / 2 * (K : ℝ) * exp (s * g x / 2)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hfs_deriv x) 2
          _ = |s| ^ 2 / 4 * (K : ℝ) ^ 2 * (exp (s * g x / 2) * exp (s * g x / 2)) := by ring
          _ = s ^ 2 / 4 * (K : ℝ) ^ 2 * exp (s * g x) := by
              rw [sq_abs, Real.exp_half_mul_exp_half]
      calc ∫ x, ‖fderiv ℝ fs x‖ ^ 2 ∂μ
          ≤ ∫ x, (s ^ 2 / 4 * (K : ℝ) ^ 2 * exp (s * g x)) ∂μ :=
            integral_mono hfs_fderiv.integrable_sq ((hZ_int s).const_mul _) hpt
        _ = s ^ 2 / 4 * (K : ℝ) ^ 2 * Z s := integral_const_mul _ _
    have hC_nonneg : 0 ≤ (C : ℝ) := C.coe_nonneg
    have hent_le : s * ∫ x, g x * exp (s * g x) ∂μ - Z s * Real.log (Z s) ≤
        (C : ℝ) * (K : ℝ) ^ 2 / 2 * s ^ 2 * Z s := by
      calc s * ∫ x, g x * exp (s * g x) ∂μ - Z s * Real.log (Z s)
          = ∫ x, exp (s * g x) * (s * g x) ∂μ - Z s * Real.log (Z s) := by rw [hint_lhs]
        _ ≤ 2 * (C : ℝ) * ∫ x, ‖fderiv ℝ fs x‖ ^ 2 ∂μ := hlsi
        _ ≤ 2 * (C : ℝ) * (s ^ 2 / 4 * (K : ℝ) ^ 2 * Z s) := by gcongr
        _ = (C : ℝ) * (K : ℝ) ^ 2 / 2 * s ^ 2 * Z s := by ring
    rw [(hH_hasDeriv hs).deriv, div_le_iff₀ (sq_pos_of_pos hs)]
    set I := ∫ x, g x * exp (s * g x) ∂μ
    have hZ_ne : Z s ≠ 0 := (hZ_pos s).ne'
    have hnum : I / Z s * s - Real.log (Z s) * 1 = (s * I - Z s * Real.log (Z s)) / Z s := by
      field_simp
    rwa [hnum, div_le_iff₀ (hZ_pos s)]
  let Φ : ℝ → ℝ := fun s ↦ (C : ℝ) * (K : ℝ) ^ 2 / 2 * s - H s
  have hΦ_diff : ∀ s ∈ Ioi (0 : ℝ), DifferentiableAt ℝ Φ s := fun s hs ↦
    ((differentiableAt_id.const_mul _).sub (hH_hasDeriv hs).differentiableAt)
  have hΦ_mono : MonotoneOn Φ (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun s hs ↦ (hΦ_diff s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hΦ_diff s (by simpa using hs)).differentiableWithinAt) (fun s hs ↦ ?_)
    rw [interior_Ioi] at hs
    have hd : HasDerivAt Φ ((C : ℝ) * (K : ℝ) ^ 2 / 2 - deriv H s) s := by
      have h1 : HasDerivAt (fun u ↦ (C : ℝ) * (K : ℝ) ^ 2 / 2 * u)
          ((C : ℝ) * (K : ℝ) ^ 2 / 2) s := by
        simpa using (hasDerivAt_id s).const_mul ((C : ℝ) * (K : ℝ) ^ 2 / 2)
      exact h1.sub (hH_hasDeriv hs).differentiableAt.hasDerivAt
    rw [hd.deriv]; linarith [hH_deriv_le hs]
  have hZ0 : Z 0 = 1 := by simp [Z]
  have hderiv0 : HasDerivAt (fun u ↦ Real.log (Z u)) (∫ x, g x ∂μ) 0 := by
    simpa [hZ0] using hlogZ_deriv 0
  have hH_tend : Tendsto H (𝓝[>] 0) (𝓝 (∫ x, g x ∂μ)) := by
    have hmono : Tendsto (slope (fun u ↦ Real.log (Z u)) 0) (𝓝[>] 0) (𝓝 (∫ x, g x ∂μ)) :=
      (hasDerivAt_iff_tendsto_slope.mp hderiv0).mono_left
        (nhdsWithin_mono 0 (fun u (hu : 0 < u) ↦ ne_of_gt hu))
    exact hmono.congr fun u ↦ by simp [slope_def_field, hZ0, H]
  have hΦ_tend : Tendsto Φ (𝓝[>] 0) (𝓝 (-(∫ x, g x ∂μ))) := by
    have h1 : Tendsto (fun s : ℝ ↦ (C : ℝ) * (K : ℝ) ^ 2 / 2 * s) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun s : ℝ ↦ (C : ℝ) * (K : ℝ) ^ 2 / 2 * s :=
        continuous_const.mul continuous_id'
      simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    simpa [Φ] using h1.sub hH_tend
  have hΦ_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Φ ε ≤ Φ t := by
    filter_upwards [Ioo_mem_nhdsGT ht] with ε hε
    exact hΦ_mono hε.1 ht hε.2.le
  have hle : -(∫ x, g x ∂μ) ≤ Φ t := le_of_tendsto hΦ_tend hΦ_ev
  dsimp only [Φ, H] at hle
  have hle' : Real.log (Z t) / t ≤ (∫ x, g x ∂μ) + (C : ℝ) * (K : ℝ) ^ 2 / 2 * t := by linarith
  rw [div_le_iff₀ ht] at hle'
  dsimp only [Z] at hle'
  linarith

private lemma mgf_sub_integral_le_of_bdd_pos {C K : ℝ≥0} (hLSI : μ.LogSobolevInequality C)
    {g : E → ℝ} (hg : ContDiff ℝ ∞ g) {M : ℝ} (hM : ∀ x, |g x| ≤ M)
    (hgd : ∀ x, ‖fderiv ℝ g x‖ ≤ K) {t : ℝ} (ht : 0 < t) :
    mgf (fun x ↦ g x - ∫ y, g y ∂μ) μ t ≤ exp (((C * K ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2) := by
  set m := ∫ y, g y ∂μ
  have hexp_le : ∫ x, exp (t * g x) ∂μ ≤ exp (t * m + (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 / 2) := by
    rw [← exp_log (integral_exp_pos (integrable_exp_mul_of_mem_Icc (a := -M) (b := M)
      hg.continuous.measurable.aemeasurable (.of_forall fun x ↦ abs_le.mp (hM x))))]
    exact exp_le_exp.mpr (log_integral_exp_mul_le_of_bdd hLSI hg hM hgd ht)
  calc mgf (fun x ↦ g x - m) μ t
      = exp (-t * m) * ∫ x, exp (t * g x) ∂μ := by
          rw [mgf, ← integral_const_mul]
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          change exp (t * (g x - m)) = exp (-t * m) * exp (t * g x)
          rw [← exp_add]; congr 1; ring
    _ ≤ exp (-t * m) * exp (t * m + (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hexp_le (exp_pos _).le
    _ = exp (((C * K ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2) := by rw [← exp_add]; congr 1; push_cast; ring

/-- **Bounded smooth Herbst theorem.** If a probability measure `μ` on a real normed space `E`
satisfies `LogSobolevInequality μ C` (`C : ℝ≥0`), and `g : E → ℝ` is smooth, uniformly bounded,
and satisfies `‖fderiv ℝ g x‖ ≤ K` everywhere (`K : ℝ≥0`), then `g - ∫ y, g y ∂μ` has a
`(C * K ^ 2)`-sub-Gaussian moment-generating function under `μ`. -/
theorem LogSobolevInequality.hasSubgaussianMGF_sub_integral_of_bdd_of_norm_fderiv_le
    {C K : ℝ≥0} (hLSI : μ.LogSobolevInequality C) {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgM : ∃ M, ∀ x, |g x| ≤ M) (hgd : ∀ x, ‖fderiv ℝ g x‖ ≤ K) :
    HasSubgaussianMGF (fun x ↦ g x - ∫ y, g y ∂μ) (C * K ^ 2) μ := by
  obtain ⟨M, hM⟩ := hgM
  have hgm : Measurable g := hg.continuous.measurable
  set m := ∫ y, g y ∂μ
  have hm_le : |m| ≤ M := by
    calc |m| ≤ ∫ y, |g y| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _, M ∂μ := integral_mono (Integrable.of_bound hgm.aestronglyMeasurable M
          (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM x)).abs (integrable_const M) hM
      _ = M := by simp
  have hgc_bdd (x : E) : |g x - m| ≤ 2 * M := by
    calc |g x - m| ≤ |g x| + |m| := abs_sub _ _
      _ ≤ M + M := add_le_add (hM x) hm_le
      _ = 2 * M := by ring
  refine ⟨fun t ↦ integrable_exp_mul_of_mem_Icc (a := -(2 * M)) (b := 2 * M)
      (hgm.sub measurable_const).aemeasurable (.of_forall fun x ↦ abs_le.mp (hgc_bdd x)),
    fun t ↦ ?_⟩
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hneg := mgf_sub_integral_le_of_bdd_pos hLSI hg.neg
      (fun x ↦ by simpa using hM x) (fun x ↦ by simpa [fderiv_neg] using hgd x) (neg_pos.mpr ht)
    have heq : mgf (fun x ↦ -g x - ∫ y, -g y ∂μ) μ (-t) = mgf (fun x ↦ g x - m) μ t := by
      simp only [mgf, integral_neg]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only [m]; congr 1; ring)
    simpa only [heq, neg_sq] using hneg
  · simp [mgf]
  · exact mgf_sub_integral_le_of_bdd_pos hLSI hg hM hgd ht

end BoundedSmooth

/-! ### Part 2: Smooth saturation and unbounded `K`-gradient Herbst theorem -/

section SmoothSaturation

private noncomputable def satBump (u : ℝ) : ℝ :=
  Real.smoothTransition (2 - u) * Real.smoothTransition (2 + u)

private lemma satBump_def :
    satBump = fun u : ℝ ↦ Real.smoothTransition (2 - u) * Real.smoothTransition (2 + u) := rfl

private lemma satBump_apply (u : ℝ) :
    satBump u = Real.smoothTransition (2 - u) * Real.smoothTransition (2 + u) := rfl

private noncomputable def smoothSat (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, satBump u

private lemma smoothSat_apply (t : ℝ) : smoothSat t = ∫ u in (0 : ℝ)..t, satBump u := rfl

private lemma contDiff_satBump : ContDiff ℝ ∞ satBump := by
  rw [satBump_def]
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

private lemma hasDerivAt_smoothSat (t : ℝ) : HasDerivAt smoothSat (satBump t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (contDiff_satBump.continuous.intervalIntegrable 0 t)
    (contDiff_satBump.continuous.stronglyMeasurableAtFilter _ _)
    contDiff_satBump.continuous.continuousAt

private lemma contDiff_smoothSat : ContDiff ℝ ∞ smoothSat :=
  contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_smoothSat t).differentiableAt,
    by simpa [funext fun t ↦ (hasDerivAt_smoothSat t).deriv] using contDiff_satBump⟩

private lemma satBump_nonneg (u : ℝ) : 0 ≤ satBump u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma satBump_le_one (u : ℝ) : satBump u ≤ 1 := by
  calc satBump u = Real.smoothTransition (2 - u) * Real.smoothTransition (2 + u) := rfl
    _ ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma satBump_even (u : ℝ) : satBump (-u) = satBump u := by
  rw [satBump_apply, satBump_apply, sub_neg_eq_add, show 2 + -u = 2 - u by ring, mul_comm]

private lemma norm_fderiv_smoothSat_le_one (t : ℝ) : ‖fderiv ℝ smoothSat t‖ ≤ 1 := by
  rw [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs, (hasDerivAt_smoothSat t).deriv,
    abs_of_nonneg (satBump_nonneg t)]
  exact satBump_le_one t

private lemma smoothSat_odd (t : ℝ) : smoothSat (-t) = -smoothSat t := by
  rw [smoothSat_apply, smoothSat_apply]
  have hcomp := intervalIntegral.integral_comp_neg (f := satBump) (a := (0 : ℝ)) (b := -t)
  simp only [neg_zero, neg_neg, satBump_even] at hcomp
  rw [hcomp, intervalIntegral.integral_symm]

private lemma smoothSat_nonneg_of_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ smoothSat t :=
  intervalIntegral.integral_nonneg ht fun u _ ↦ satBump_nonneg u

private lemma smoothSat_le_self_of_nonneg {t : ℝ} (ht : 0 ≤ t) : smoothSat t ≤ t := by
  calc smoothSat t = ∫ u in (0 : ℝ)..t, satBump u := rfl
    _ ≤ ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
        intervalIntegral.integral_mono_on ht
          (contDiff_satBump.continuous.intervalIntegrable (μ := volume) 0 t)
          intervalIntegrable_const fun u _ ↦ satBump_le_one u
    _ = t := by simp

private lemma smoothSat_le_two_of_nonneg {t : ℝ} (ht : 0 ≤ t) : smoothSat t ≤ 2 := by
  rcases le_or_gt t 2 with ht2 | ht2
  · exact (smoothSat_le_self_of_nonneg ht).trans ht2
  · have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (contDiff_satBump.continuous.intervalIntegrable (μ := volume) 0 2)
      (contDiff_satBump.continuous.intervalIntegrable (μ := volume) 2 t)).symm
    have hzero : ∫ u in (2 : ℝ)..t, satBump u = 0 := by
      rw [intervalIntegral.integral_of_le ht2.le]
      exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
        simp [satBump, Real.smoothTransition.zero_of_nonpos (by linarith [hu.1] : 2 - u ≤ 0)]
    calc smoothSat t = (∫ u in (0 : ℝ)..2, satBump u) + ∫ u in (2 : ℝ)..t, satBump u := hsplit
      _ = smoothSat 2 := by rw [hzero, add_zero]; rfl
      _ ≤ 2 := smoothSat_le_self_of_nonneg zero_le_two

private lemma abs_smoothSat_le_abs (t : ℝ) : |smoothSat t| ≤ |t| := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg (smoothSat_nonneg_of_nonneg ht), abs_of_nonneg ht]
    exact smoothSat_le_self_of_nonneg ht
  · have hnt : 0 ≤ -t := neg_nonneg.mpr ht
    rw [show smoothSat t = -smoothSat (-t) by rw [smoothSat_odd, neg_neg], abs_neg,
      abs_of_nonneg (smoothSat_nonneg_of_nonneg hnt), abs_of_nonpos ht]
    exact smoothSat_le_self_of_nonneg hnt

private lemma abs_smoothSat_le_two (t : ℝ) : |smoothSat t| ≤ 2 := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg (smoothSat_nonneg_of_nonneg ht)]
    exact smoothSat_le_two_of_nonneg ht
  · have hnt : 0 ≤ -t := neg_nonneg.mpr ht
    rw [show smoothSat t = -smoothSat (-t) by rw [smoothSat_odd, neg_neg], abs_neg,
      abs_of_nonneg (smoothSat_nonneg_of_nonneg hnt)]
    exact smoothSat_le_two_of_nonneg hnt

private lemma smoothSat_eq_self_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : smoothSat t = t := by
  have hpos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : |s| ≤ 1) : smoothSat s = s := by
    rw [smoothSat_apply]
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ))]
    · simp
    · intro u hu
      rw [uIcc_of_le hs0] at hu
      have hu1 : u ≤ 1 := hu.2.trans (abs_le.mp hs1).2
      simp [satBump, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - u),
        Real.smoothTransition.one_of_one_le (by linarith [hu.1] : 1 ≤ 2 + u)]
  rcases le_total 0 t with ht0 | ht0
  · exact hpos ht0 ht
  · linarith [smoothSat_odd t, hpos (neg_nonneg.mpr ht0) (by simpa using ht)]

private noncomputable def truncSat {E : Type*} (h : E → ℝ) (n : ℕ) (x : E) : ℝ :=
  ((n : ℝ) + 1) * smoothSat (h x / ((n : ℝ) + 1))

private lemma truncSat_def {E : Type*} (h : E → ℝ) (n : ℕ) :
    truncSat h n = fun x ↦ ((n : ℝ) + 1) * smoothSat (h x / ((n : ℝ) + 1)) := rfl

private lemma truncSat_apply {E : Type*} (h : E → ℝ) (n : ℕ) (x : E) :
    truncSat h n x = ((n : ℝ) + 1) * smoothSat (h x / ((n : ℝ) + 1)) := rfl

private lemma contDiff_truncSat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} (hh : ContDiff ℝ ∞ h) (n : ℕ) : ContDiff ℝ ∞ (truncSat h n) := by
  rw [truncSat_def]
  exact contDiff_const.mul (contDiff_smoothSat.comp (hh.div_const ((n : ℝ) + 1)))

private lemma abs_truncSat_le_mul {E : Type*} (h : E → ℝ) (n : ℕ) (x : E) :
    |truncSat h n x| ≤ 2 * ((n : ℝ) + 1) := by
  rw [truncSat_apply]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [abs_mul, abs_of_pos hn_pos, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_smoothSat_le_two _) hn_pos.le

private lemma abs_truncSat_le_abs {E : Type*} (h : E → ℝ) (n : ℕ) (x : E) :
    |truncSat h n x| ≤ |h x| := by
  rw [truncSat_apply]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [abs_mul, abs_of_pos hn_pos]
  calc ((n : ℝ) + 1) * |smoothSat (h x / ((n : ℝ) + 1))|
      ≤ ((n : ℝ) + 1) * |h x / ((n : ℝ) + 1)| :=
        mul_le_mul_of_nonneg_left (abs_smoothSat_le_abs _) hn_pos.le
    _ = |h x| := by rw [abs_div, abs_of_pos hn_pos, mul_div_cancel₀ _ hn_pos.ne']

private lemma norm_fderiv_truncSat_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} {K : ℝ≥0} (hh : ContDiff ℝ ∞ h) (hhd : ∀ x, ‖fderiv ℝ h x‖ ≤ K)
    (n : ℕ) (x : E) : ‖fderiv ℝ (truncSat h n) x‖ ≤ K := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let α : E → ℝ := (((n : ℝ) + 1)⁻¹ : ℝ) • h
  have hhd_at : DifferentiableAt ℝ h x := (hh.differentiable (by simp)).differentiableAt
  have hα_diff : DifferentiableAt ℝ α x := hhd_at.const_smul (((n : ℝ) + 1)⁻¹ : ℝ)
  have hd1 : DifferentiableAt ℝ (smoothSat ∘ α) x :=
    (contDiff_smoothSat.differentiable (by simp)).differentiableAt.comp x hα_diff
  have heq : truncSat h n = ((n : ℝ) + 1) • (smoothSat ∘ α) := by
    ext y; simp [truncSat, α, div_eq_inv_mul]
  rw [heq, fderiv_const_smul hd1, fderiv_comp x
      ((contDiff_smoothSat.differentiable (by simp)).differentiableAt) hα_diff,
    show α = (((n : ℝ) + 1)⁻¹ : ℝ) • h from rfl, fderiv_const_smul hhd_at,
    ContinuousLinearMap.comp_smul, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc ‖fderiv ℝ smoothSat (_ : ℝ)‖ * ‖fderiv ℝ h x‖
      ≤ 1 * (K : ℝ) := mul_le_mul (norm_fderiv_smoothSat_le_one _) (hhd x)
          (norm_nonneg _) zero_le_one
    _ = K := one_mul _

private lemma tendsto_truncSat {E : Type*} (h : E → ℝ) (x : E) :
    Tendsto (fun n ↦ truncSat h n x) atTop (𝓝 (h x)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈|h x|⌉₊] with n hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have habs : |h x / ((n : ℝ) + 1)| ≤ 1 := by
    rw [abs_div, abs_of_pos hn_pos, div_le_one hn_pos]
    linarith [(Nat.le_ceil |h x|).trans (Nat.cast_le.mpr hn_ge)]
  rw [truncSat_apply, smoothSat_eq_self_of_abs_le_one habs, mul_div_cancel₀ _ hn_pos.ne']

private lemma abs_mean_le_of_hasSubgaussianMGF_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {fn : Ω → ℝ} {m : ℝ} {σ : ℝ≥0}
    (hsub : HasSubgaussianMGF (fun x ↦ fn x - m) σ μ)
    {R : ℝ} (hmed : (1 / 2 : ℝ) ≤ μ.real {x | |fn x| ≤ R}) :
    |m| ≤ R + √(2 * ((σ : ℝ) + 1) * Real.log 8) := by
  set B : ℝ := √(2 * ((σ : ℝ) + 1) * Real.log 8)
  have hB_pos : 0 < B :=
    Real.sqrt_pos.mpr (mul_pos (by positivity) (Real.log_pos (by norm_num)))
  have hsub' : HasSubgaussianMGF (fun x ↦ fn x - m) (σ + 1) μ :=
    ⟨hsub.integrable_exp_mul, fun t ↦ (hsub.mgf_le t).trans
      (exp_le_exp.mpr (by push_cast; nlinarith [sq_nonneg t]))⟩
  have htail : μ.real {x | B ≤ |fn x - m|} < 1 / 2 := by
    have hsub_set : {x | B ≤ |fn x - m|} ⊆
        {x | B ≤ fn x - m} ∪ {x | B ≤ (-(fun y ↦ fn y - m)) x} := fun x hx ↦ by
      rw [mem_ofPred_eq, le_abs'] at hx
      exact hx.elim (fun h1 ↦ Or.inr (by simp only [mem_ofPred_eq, Pi.neg_apply]; linarith)) Or.inl
    have hle : μ.real {x | B ≤ |fn x - m|} ≤
        2 * exp (-B ^ 2 / (2 * ((σ + 1 : ℝ≥0) : ℝ))) := by
      calc μ.real {x | B ≤ |fn x - m|}
          ≤ μ.real {x | B ≤ fn x - m} + μ.real {x | B ≤ (-(fun y ↦ fn y - m)) x} :=
            (measureReal_mono hsub_set).trans (measureReal_union_le _ _)
        _ ≤ exp (-B ^ 2 / (2 * ((σ + 1 : ℝ≥0) : ℝ))) +
              exp (-B ^ 2 / (2 * ((σ + 1 : ℝ≥0) : ℝ))) :=
            add_le_add (hsub'.measure_ge_le hB_pos.le) (hsub'.neg.measure_ge_le hB_pos.le)
        _ = 2 * exp (-B ^ 2 / (2 * ((σ + 1 : ℝ≥0) : ℝ))) := by ring
    have hexp_eq : exp (-B ^ 2 / (2 * ((σ + 1 : ℝ≥0) : ℝ))) = 1 / 8 := by
      have hB2 : B ^ 2 = 2 * ((σ : ℝ) + 1) * Real.log 8 :=
        Real.sq_sqrt (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))
      have hden : (0 : ℝ) < 2 * ((σ + 1 : ℝ≥0) : ℝ) := by push_cast; positivity
      have hquot : -B ^ 2 / (2 * ((σ + 1 : ℝ≥0) : ℝ)) = -Real.log 8 := by
        rw [hB2]; push_cast; field_simp
      rw [hquot, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 8)]; norm_num
    linarith
  have hne : ({x | |fn x| ≤ R} ∩ {x | B ≤ |fn x - m|}ᶜ).Nonempty := by
    by_contra hemp
    have hsub_c : {x | |fn x| ≤ R} ⊆ {x | B ≤ |fn x - m|} :=
      Set.disjoint_compl_right_iff_subset.mp
        (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hemp))
    linarith [measureReal_mono hsub_c (measure_ne_top μ _)]
  obtain ⟨x, hxR, hxB⟩ := hne
  simp only [mem_ofPred_eq, mem_compl_iff, not_le] at hxR hxB
  linarith [abs_sub_abs_le_abs_sub m (fn x), abs_sub_comm (fn x) m]

end SmoothSaturation

section UnboundedSmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ]

/-- **Exponential integrability in Herbst's theorem (smooth case).** On any real normed space `E`
with measurable open sets, if a probability measure `μ` satisfies `LogSobolevInequality μ C`
(`C : ℝ≥0`), then every smooth function `f : E → ℝ` with `‖fderiv ℝ f x‖ ≤ K` (`K : ℝ≥0`) has
finite exponential moments of every real order `t : ℝ`, without assuming `f` bounded or a priori
integrable. -/
theorem LogSobolevInequality.integrable_exp_mul_of_norm_fderiv_le
    {C K : ℝ≥0} (hLSI : μ.LogSobolevInequality C) {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfd : ∀ x, ‖fderiv ℝ f x‖ ≤ K) (t : ℝ) :
    Integrable (fun x ↦ exp (t * f x)) μ := by
  let h : E → ℝ := fun x ↦ f x - f 0
  have hh_smooth : ContDiff ℝ ∞ h := hf.sub contDiff_const
  have hsub_n (n : ℕ) :
      HasSubgaussianMGF (fun x ↦ truncSat h n x - ∫ y, truncSat h n y ∂μ) (C * K ^ 2) μ :=
    hLSI.hasSubgaussianMGF_sub_integral_of_bdd_of_norm_fderiv_le
      (contDiff_truncSat hh_smooth n) ⟨2 * ((n : ℝ) + 1), abs_truncSat_le_mul h n⟩
      (norm_fderiv_truncSat_le hh_smooth (fun x ↦ by simpa [h, fderiv_sub_const] using hfd x) n)
  obtain ⟨R, hR⟩ : ∃ R : ℕ, (1 / 2 : ℝ) ≤ μ.real {x | |h x| ≤ R} := by
    have hunion : (⋃ R : ℕ, {x : E | |h x| ≤ (R : ℝ)}) = univ :=
      eq_univ_of_forall fun x ↦ mem_iUnion.mpr (exists_nat_ge |h x|)
    have hmono : Monotone fun R : ℕ ↦ {x : E | |h x| ≤ (R : ℝ)} := fun m n hmn x hx ↦
      mem_ofPred_eq.mpr ((mem_ofPred_eq.mp hx).trans (Nat.cast_le.mpr hmn))
    have htend : Tendsto (fun R : ℕ ↦ μ {x | |h x| ≤ (R : ℝ)}) atTop (𝓝 (μ univ)) := by
      rw [← hunion]; exact tendsto_measure_iUnion_atTop hmono
    rw [measure_univ] at htend
    have hreal : Tendsto (fun R : ℕ ↦ μ.real {x | |h x| ≤ (R : ℝ)}) atTop (𝓝 1) := by
      simpa [Function.comp_def, Measure.real] using
        (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp htend
    obtain ⟨R, hR⟩ := (hreal.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
    exact ⟨R, hR.le⟩
  let M_mean : ℝ := (R : ℝ) + √(2 * (((C * K ^ 2 : ℝ≥0) : ℝ) + 1) * Real.log 8)
  have hmean_bdd (n : ℕ) : |∫ y, truncSat h n y ∂μ| ≤ M_mean := by
    have hsub_ev : {x | |h x| ≤ (R : ℝ)} ⊆ {x | |truncSat h n x| ≤ (R : ℝ)} := fun x hx ↦
      (abs_truncSat_le_abs h n x).trans hx
    exact abs_mean_le_of_hasSubgaussianMGF_sub (hsub_n n)
      (hR.trans (measureReal_mono hsub_ev (measure_ne_top μ _)))
  have hlint_h := lintegral_exp_mul_le_of_tendsto
    (B := |t| * M_mean + ((C * K ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2)
    (fun n ↦ (contDiff_truncSat hh_smooth n).continuous.measurable)
    (tendsto_truncSat h)
    (fun n ↦ integrable_exp_mul_of_mem_Icc (a := -(2 * ((n : ℝ) + 1))) (b := 2 * ((n : ℝ) + 1))
      (contDiff_truncSat hh_smooth n).continuous.measurable.aemeasurable
      (.of_forall fun x ↦ abs_le.mp (abs_truncSat_le_mul h n x)))
    fun n ↦ by
      set mn := ∫ y, truncSat h n y ∂μ
      have hdecomp : ∫ x, exp (t * truncSat h n x) ∂μ =
          exp (t * mn) * mgf (fun x ↦ truncSat h n x - mn) μ t := by
        rw [mgf, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        change exp (t * truncSat h n x) = exp (t * mn) * exp (t * (truncSat h n x - mn))
        rw [← exp_add]; congr 1; ring
      rw [hdecomp]
      calc exp (t * mn) * mgf (fun x ↦ truncSat h n x - mn) μ t
          ≤ exp (|t| * M_mean) * exp (((C * K ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2) := by
            refine mul_le_mul ?_ ((hsub_n n).mgf_le t) mgf_nonneg (exp_pos _).le
            refine exp_le_exp.mpr ((le_abs_self _).trans ?_)
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hmean_bdd n) (abs_nonneg t)
        _ = exp (|t| * M_mean + ((C * K ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2) := (exp_add _ _).symm
  have hmeas_h : Measurable fun x ↦ ENNReal.ofReal (exp (t * h x)) :=
    ENNReal.measurable_ofReal.comp (hh_smooth.continuous.measurable.const_mul t).exp
  have hint_h : Integrable (fun x ↦ exp (t * h x)) μ :=
    (integrable_toReal_of_lintegral_ne_top hmeas_h.aemeasurable
      (hlint_h.trans_lt ENNReal.ofReal_lt_top).ne).congr
      (.of_forall fun x ↦ ENNReal.toReal_ofReal (exp_pos _).le)
  refine (hint_h.const_mul (exp (t * f 0))).congr (.of_forall fun x ↦ ?_)
  change exp (t * f 0) * exp (t * (f x - f 0)) = exp (t * f x)
  rw [← exp_add]; congr 1; ring

/-- **Integrability in Herbst's theorem (smooth case).** Under `LogSobolevInequality μ C`, every
smooth function `f : E → ℝ` with bounded Fréchet derivative `‖fderiv ℝ f x‖ ≤ K` is `μ`-integrable.
-/
theorem LogSobolevInequality.integrable_of_norm_fderiv_le
    {C K : ℝ≥0} (hLSI : μ.LogSobolevInequality C) {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfd : ∀ x, ‖fderiv ℝ f x‖ ≤ K) : Integrable f μ := by
  have hset : integrableExpSet f μ = univ :=
    eq_univ_of_forall (hLSI.integrable_exp_mul_of_norm_fderiv_le hf hfd)
  exact integrable_of_mem_interior_integrableExpSet (by simp [hset])

/-- **Herbst's sub-Gaussian MGF theorem for smooth `K`-gradient observables.** On any real normed
space `E` with measurable open sets, if a probability measure `μ` satisfies
`LogSobolevInequality μ C` (`C : ℝ≥0`), then every smooth function `f : E → ℝ` with
`‖fderiv ℝ f x‖ ≤ K` (`K : ℝ≥0`) satisfies
`HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂μ) (C * K ^ 2) μ`. -/
theorem LogSobolevInequality.hasSubgaussianMGF_sub_integral_of_norm_fderiv_le
    {C K : ℝ≥0} (hLSI : μ.LogSobolevInequality C) {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfd : ∀ x, ‖fderiv ℝ f x‖ ≤ K) :
    HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂μ) (C * K ^ 2) μ := by
  let h : E → ℝ := fun x ↦ f x - f 0
  have hh_smooth : ContDiff ℝ ∞ h := hf.sub contDiff_const
  have hf_int : Integrable f μ := hLSI.integrable_of_norm_fderiv_le hf hfd
  have hh_int : Integrable h μ := hf_int.sub (integrable_const _)
  have hsub_n (n : ℕ) :
      HasSubgaussianMGF (fun x ↦ truncSat h n x - ∫ y, truncSat h n y ∂μ) (C * K ^ 2) μ :=
    hLSI.hasSubgaussianMGF_sub_integral_of_bdd_of_norm_fderiv_le
      (contDiff_truncSat hh_smooth n) ⟨2 * ((n : ℝ) + 1), abs_truncSat_le_mul h n⟩
      (norm_fderiv_truncSat_le hh_smooth (fun x ↦ by simpa [h, fderiv_sub_const] using hfd x) n)
  have hint_tend : Tendsto (fun n ↦ ∫ y, truncSat h n y ∂μ) atTop (𝓝 (∫ y, h y ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ ‖h x‖)
      (fun n ↦ (contDiff_truncSat hh_smooth n).continuous.aestronglyMeasurable) hh_int.norm
      (fun n ↦ .of_forall fun x ↦ by simpa [Real.norm_eq_abs] using abs_truncSat_le_abs h n x)
      (.of_forall (tendsto_truncSat h))
  have hsub_h : HasSubgaussianMGF (fun x ↦ h x - ∫ y, h y ∂μ) (C * K ^ 2) μ :=
    hasSubgaussianMGF_of_tendsto_ae
      (hh_smooth.continuous.measurable.sub measurable_const)
      (fun n ↦ (contDiff_truncSat hh_smooth n).continuous.measurable.sub measurable_const)
      hsub_n (fun x ↦ (tendsto_truncSat h x).sub hint_tend)
  refine hsub_h.congr (.of_forall fun x ↦ ?_)
  dsimp [h]; rw [integral_sub hf_int (integrable_const _)]; simp

/-- **One-sided Herbst tail bound for smooth `K`-gradient observables.** Under
`LogSobolevInequality μ C`, every smooth `f : E → ℝ` with `‖fderiv ℝ f x‖ ≤ K` satisfies
`μ.real {x | ε ≤ f x - ∫ y, f y ∂μ} ≤ exp (-ε ^ 2 / (2 * C * K ^ 2))` for all `ε ≥ 0`. -/
theorem LogSobolevInequality.measureReal_sub_integral_ge_le_of_norm_fderiv_le
    {C K : ℝ≥0} (hLSI : μ.LogSobolevInequality C) {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfd : ∀ x, ‖fderiv ℝ f x‖ ≤ K) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {x | ε ≤ f x - ∫ y, f y ∂μ} ≤ exp (-ε ^ 2 / (2 * (C : ℝ) * (K : ℝ) ^ 2)) :=
  measureReal_ge_le_of_hasSubgaussianMGF
    (hLSI.hasSubgaussianMGF_sub_integral_of_norm_fderiv_le hf hfd) hε

/-- **Two-sided Herbst tail bound for smooth `K`-gradient observables.** Under
`LogSobolevInequality μ C`, every smooth `f : E → ℝ` with `‖fderiv ℝ f x‖ ≤ K` satisfies
`μ.real {x | ε ≤ |f x - ∫ y, f y ∂μ|} ≤ 2 * exp (-ε ^ 2 / (2 * C * K ^ 2))` for all `ε ≥ 0`. -/
theorem LogSobolevInequality.measureReal_abs_sub_integral_ge_le_of_norm_fderiv_le
    {C K : ℝ≥0} (hLSI : μ.LogSobolevInequality C) {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfd : ∀ x, ‖fderiv ℝ f x‖ ≤ K) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {x | ε ≤ |f x - ∫ y, f y ∂μ|} ≤ 2 * exp (-ε ^ 2 / (2 * (C : ℝ) * (K : ℝ) ^ 2)) :=
  measureReal_abs_ge_le_of_hasSubgaussianMGF
    (hLSI.hasSubgaussianMGF_sub_integral_of_norm_fderiv_le hf hfd) hε

end UnboundedSmooth

/-! ### Part 3: One-sided `K`-Lipschitz tail bound on finite-dimensional normed spaces -/

section LipschitzHerbst

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ]

/-- **One-sided Herbst tail bound for `K`-Lipschitz observables.** On a finite-dimensional real
normed space `E` with measurable open sets, if a probability measure `μ` satisfies
`LogSobolevInequality μ C` (`C : ℝ≥0`), then every `K`-Lipschitz function `f : E → ℝ` satisfies
`μ.real {x | ε ≤ f x - ∫ y, f y ∂μ} ≤ exp (-ε ^ 2 / (2 * C * K ^ 2))` for all `ε ≥ 0`. -/
theorem LogSobolevInequality.measureReal_sub_integral_ge_le_of_lipschitzWith
    {C K : ℝ≥0} (hLSI : μ.LogSobolevInequality C) {f : E → ℝ} (hf : LipschitzWith K f)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {x | ε ≤ f x - ∫ y, f y ∂μ} ≤ exp (-ε ^ 2 / (2 * (C : ℝ) * (K : ℝ) ^ 2)) :=
  measureReal_ge_le_of_hasSubgaussianMGF
    (by simpa only [Real.toNNReal_coe] using hLSI.hasSubgaussianMGF_of_lipschitzWith hf) hε

end LipschitzHerbst

/-! ### Part 4: Otto–Villani / Bobkov–Götze `L¹` transportation–entropy inequality -/

section TransportEntropy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ]

/-- **Logarithmic Sobolev inequality implies `T₁(C)`.** On a finite-dimensional real Borel normed
space `E`, every probability measure `μ` satisfying `LogSobolevInequality μ C` (`C : ℝ≥0`) satisfies
Marton's `L¹` transportation–entropy inequality `InformationTheory.HasTransportEntropy μ C`. -/
theorem LogSobolevInequality.hasTransportEntropy {C : ℝ≥0} (hLSI : μ.LogSobolevInequality C) :
    InformationTheory.HasTransportEntropy μ C := by
  have hmom : TauCeti.HasFiniteMoment 1 μ := by
    refine TauCeti.hasFiniteMoment_def.mpr ⟨0, ?_⟩
    rw [← memLp_dist_iff_memLp_edist, memLp_one_iff_integrable]
    exact hLSI.integrable_of_lipschitzWith (LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, NNReal.coe_one, one_mul]; exact abs_dist_sub_le x y (0 : E))
  exact (InformationTheory.hasTransportEntropy_iff_forall_lipschitzWith_hasSubgaussianMGF
    hmom).mpr fun _ hf ↦ by simpa using hLSI.hasSubgaussianMGF_of_lipschitzWith hf

/-- **Quadratic `W₁`–KL bound under a logarithmic Sobolev inequality.** If `μ` satisfies
`LogSobolevInequality μ C` (`C : ℝ≥0`) on a finite-dimensional real Borel normed space `E`, then
every probability measure `ν` on `E` with `InformationTheory.klDiv ν μ ≠ ⊤` satisfies
`TauCeti.wassersteinEDist 1 ν μ ^ 2 ≤ 2 * C * InformationTheory.klDiv ν μ`. -/
theorem LogSobolevInequality.wassersteinEDist_sq_le_klDiv {C : ℝ≥0}
    (hLSI : μ.LogSobolevInequality C) {ν : Measure E} (hν : IsProbabilityMeasure ν)
    (hkl : InformationTheory.klDiv ν μ ≠ ⊤) :
    TauCeti.wassersteinEDist 1 ν μ ^ 2 ≤ 2 * (C : ℝ≥0∞) * InformationTheory.klDiv ν μ :=
  have := hν
  hLSI.hasTransportEntropy.wassersteinEDist_sq_le ν hkl

/-- **Unconditional quadratic `W₁`–KL bound for positive log-Sobolev constant.** When `0 < C`,
`LogSobolevInequality μ C` implies
`TauCeti.wassersteinEDist 1 ν μ ^ 2 ≤ 2 * C * InformationTheory.klDiv ν μ` for every probability
measure `ν` on `E`, including when `InformationTheory.klDiv ν μ = ⊤`. -/
theorem LogSobolevInequality.wassersteinEDist_sq_le_klDiv_of_pos {C : ℝ≥0}
    (hLSI : μ.LogSobolevInequality C) (hC : 0 < C) {ν : Measure E} (hν : IsProbabilityMeasure ν) :
    TauCeti.wassersteinEDist 1 ν μ ^ 2 ≤ 2 * (C : ℝ≥0∞) * InformationTheory.klDiv ν μ :=
  have := hν
  hLSI.hasTransportEntropy.wassersteinEDist_sq_le_of_pos hC ν

end TransportEntropy

/-! ### Part 5: Domain-authentic witnesses and strict separation on `ℝ` -/

section Witnesses

/-- Every Dirac probability measure `Measure.dirac x₀` on a real normed space with measurable
singletons satisfies `LogSobolevInequality` with constant `0 : ℝ≥0`. -/
theorem logSobolevInequality_dirac_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (x₀ : E) :
    (Measure.dirac x₀).LogSobolevInequality (0 : ℝ≥0) := by
  rw [LogSobolevInequality_def]
  intro f _ _ _ _
  simp [entropy_def]

/-- Every Dirac probability measure `Measure.dirac x₀` on a real normed space with measurable
singletons satisfies `LogSobolevInequality` for every nonnegative constant `C ≥ 0`. -/
theorem logSobolevInequality_dirac {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (x₀ : E) {C : ℝ} (hC : 0 ≤ C) :
    (Measure.dirac x₀).LogSobolevInequality C :=
  (logSobolevInequality_dirac_zero x₀).mono hC

private noncomputable def rademacherStep (x : ℝ) : ℝ :=
  Real.smoothTransition (x + 1 / 2)

private lemma rademacherStep_apply (x : ℝ) :
    rademacherStep x = Real.smoothTransition (x + 1 / 2) := rfl

private lemma contDiff_rademacherStep : ContDiff ℝ ∞ rademacherStep :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private lemma rademacherStep_one : rademacherStep 1 = 1 :=
  Real.smoothTransition.one_of_one_le (by norm_num)

private lemma rademacherStep_neg_one : rademacherStep (-1) = 0 :=
  Real.smoothTransition.zero_of_nonpos (by norm_num)

private lemma ae_norm_fderiv_rademacherStep_eq_zero :
    ∀ᵐ x ∂TauCeti.Probability.rademacherMeasure, ‖fderiv ℝ rademacherStep x‖ = 0 := by
  have hd_one : fderiv ℝ rademacherStep 1 = 0 := by
    have hev : rademacherStep =ᶠ[nhds 1] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)] with x hx
      exact Real.smoothTransition.one_of_one_le (by simp at hx; linarith)
    rw [hev.fderiv_eq]; simp
  have hd_neg : fderiv ℝ rademacherStep (-1) = 0 := by
    have hev : rademacherStep =ᶠ[nhds (-1)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds (by norm_num : (-1 : ℝ) < -1 / 2)] with x hx
      exact Real.smoothTransition.zero_of_nonpos (by simp at hx; linarith)
    rw [hev.fderiv_eq]; simp
  rw [TauCeti.Probability.rademacherMeasure_eq]
  refine ae_add_measure_iff.2 ⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _⟩
  · rw [ae_dirac_eq]; exact Filter.eventually_pure.2 (by simp [hd_neg])
  · rw [ae_dirac_eq]; exact Filter.eventually_pure.2 (by simp [hd_one])

/-- The symmetric Rademacher probability measure `(1 / 2) • δ₋₁ + (1 / 2) • δ₁` on `ℝ` satisfies
no Poincaré inequality, for any real constant `C`. -/
theorem not_poincareInequality_rademacherMeasure (C : ℝ) :
    ¬ TauCeti.Probability.rademacherMeasure.PoincareInequality C := by
  intro hP
  have hmem : MemLp rademacherStep 2 TauCeti.Probability.rademacherMeasure :=
    MemLp.of_bound contDiff_rademacherStep.continuous.aestronglyMeasurable 1
      (.of_forall fun x ↦ by
        rw [rademacherStep_apply, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _)
  have hdmem : MemLp (fun x ↦ ‖fderiv ℝ rademacherStep x‖) 2
      TauCeti.Probability.rademacherMeasure :=
    MemLp.zero.ae_eq (ae_norm_fderiv_rademacherStep_eq_zero.mono fun _ hx ↦ hx.symm)
  have h0 := hP.apply rademacherStep contDiff_rademacherStep hmem hdmem
  have hgrad0 : ∫ x, ‖fderiv ℝ rademacherStep x‖ ^ 2 ∂TauCeti.Probability.rademacherMeasure = 0 :=
    integral_eq_zero_of_ae (ae_norm_fderiv_rademacherStep_eq_zero.mono fun _ hx ↦ by simp [hx])
  rw [hgrad0, mul_zero, variance_eq_sub hmem,
    TauCeti.Probability.integral_rademacherMeasure (rademacherStep ^ 2),
    TauCeti.Probability.integral_rademacherMeasure rademacherStep] at h0
  simp only [Pi.pow_apply, smul_eq_mul, rademacherStep_one, rademacherStep_neg_one] at h0
  norm_num at h0

/-- The symmetric Rademacher probability measure `(1 / 2) • δ₋₁ + (1 / 2) • δ₁` on `ℝ` satisfies
no logarithmic Sobolev inequality, for any real constant `C`. -/
theorem not_logSobolevInequality_rademacherMeasure (C : ℝ) :
    ¬ TauCeti.Probability.rademacherMeasure.LogSobolevInequality C := by
  intro hL
  have hdmem : MemLp (fun x ↦ ‖fderiv ℝ rademacherStep x‖) 2
      TauCeti.Probability.rademacherMeasure :=
    MemLp.zero.ae_eq (ae_norm_fderiv_rademacherStep_eq_zero.mono fun _ hx ↦ hx.symm)
  have h0 := hL.apply rademacherStep contDiff_rademacherStep hdmem
    (TauCeti.Probability.integrable_rademacherMeasure _)
    (TauCeti.Probability.integrable_rademacherMeasure _)
  have hgrad0 : ∫ x, ‖fderiv ℝ rademacherStep x‖ ^ 2 ∂TauCeti.Probability.rademacherMeasure = 0 :=
    integral_eq_zero_of_ae (ae_norm_fderiv_rademacherStep_eq_zero.mono fun _ hx ↦ by simp [hx])
  rw [hgrad0, mul_zero, entropy_def,
    TauCeti.Probability.integral_rademacherMeasure
      (fun x ↦ rademacherStep x ^ 2 * Real.log (rademacherStep x ^ 2)),
    TauCeti.Probability.integral_rademacherMeasure (fun x ↦ rademacherStep x ^ 2)] at h0
  simp only [smul_eq_mul, rademacherStep_one, rademacherStep_neg_one, one_pow, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.log_one, mul_zero, Real.log_zero,
    zero_add, mul_one] at h0
  have hlog : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  nlinarith

/-- **Strict weakness of `HasTransportEntropy` relative to Poincaré and log-Sobolev inequalities.**
On the nontrivial space `ℝ`, `TauCeti.Probability.rademacherMeasure` satisfies
`InformationTheory.HasTransportEntropy μ 1` while failing both `PoincareInequality` and
`LogSobolevInequality` for every real constant `C`, whereas `Measure.dirac (0 : ℝ)` satisfies both
`LogSobolevInequality` and `HasTransportEntropy` with constant `0`. -/
theorem exists_hasTransportEntropy_and_not_poincareInequality :
    (LogSobolevInequality (Measure.dirac (0 : ℝ)) (0 : ℝ≥0) ∧
      InformationTheory.HasTransportEntropy (Measure.dirac (0 : ℝ)) 0) ∧
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ InformationTheory.HasTransportEntropy μ 1 ∧
      (∀ C : ℝ, ¬ PoincareInequality μ C) ∧ (∀ C : ℝ, ¬ LogSobolevInequality μ C) :=
  ⟨⟨logSobolevInequality_dirac_zero 0,
      (logSobolevInequality_dirac_zero 0).hasTransportEntropy⟩,
    TauCeti.Probability.rademacherMeasure, inferInstance,
    InformationTheory.hasTransportEntropy_rademacherMeasure,
    not_poincareInequality_rademacherMeasure,
    not_logSobolevInequality_rademacherMeasure⟩

end Witnesses

end MeasureTheory.Measure
