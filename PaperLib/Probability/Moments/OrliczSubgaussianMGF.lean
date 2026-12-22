module

public import PaperLib.Probability.Moments.OrliczPsiNorm
public import PaperLib.Probability.EmpiricalProcess.ExpPowerOrlicz
public import PaperLib.Probability.Concentration.SubgaussianQuadraticForm.SubgaussianTail

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# $\psi_2$-Orlicz Sub-Gaussian Moment-Generating Bounds and Norm Concentration

Bridges between the exponential Orlicz quasi-norm API (`ProbabilityTheory.eOrliczPsiNorm`,
`ProbabilityTheory.psiOrliczNorm`) and the exponential-power Luxemburg norm API
(`ProbabilityTheory.expPowerYoung`, `ProbabilityTheory.orliczPsiNorm`), sharp second-moment
control for $\psi_2$ random variables, Vershynin's unit-constant sub-Gaussian moment-generating
function bound for centered $\psi_2$ variables and vectors, dimension-normalized Euclidean norm
tail concentration, and concrete Rademacher sharpness and non-centered counterexamples.

## Main declarations

* `ProbabilityTheory.eOrliczPsiNorm_eq_eLuxemburgNorm_expPowerYoung`,
  `ProbabilityTheory.psiOrliczNorm_eq_orliczPsiNorm`,
  `ProbabilityTheory.eLuxemburgNorm_expPowerYoung_le_of_memOrliczPsi`.
* `ProbabilityTheory.memLp_two_of_memOrliczPsi_two`,
  `ProbabilityTheory.integral_sq_le_log_two_mul_sq_of_memOrliczPsi`,
  `ProbabilityTheory.integral_sq_le_sq_of_memOrliczPsi`.
* `ProbabilityTheory.integrable_exp_mul_of_memOrliczPsi_two`,
  `ProbabilityTheory.integral_exp_mul_le_exp_sq_of_memOrliczPsi_two`,
  `ProbabilityTheory.hasSubgaussianMGF_of_memOrliczPsi_two`,
  `ProbabilityTheory.hasSubgaussianVectorMGF_of_psiOrliczNorm_inner`,
  `ProbabilityTheory.hasSubgaussianVectorMGF_of_psiOrliczNorm`.
* `ProbabilityTheory.measureReal_norm_gt_le_of_hasSubgaussianVectorMGF`,
  `ProbabilityTheory.measureReal_norm_ge_le_of_hasSubgaussianVectorMGF`.
* `ProbabilityTheory.rademacher_orliczSubgaussianMGF_witness`,
  `ProbabilityTheory.exists_nontrivial_not_integral_exp_mul_le_exp_sq_of_memOrliczPsi_two`.

## References

* Mohammad Hossein Amani, Simone Bombari, Marco Mondelli, Rattana Pukdee, Stefano Rini, *Sharp
  asymptotics on the compression of two-layer neural networks*, arXiv:2205.08199 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open PaperLib.ProbabilityTheory
  (HasSubgaussianVectorMGF hasSubgaussianVectorMGF_iff_hasSubgaussianMGF)
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.L2Operator Topology

namespace ProbabilityTheory

/-! ### Bridges between `OrliczPsiNorm` and `ExpPowerOrlicz` -/

section LuxemburgBridges

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Exact identification of `ProbabilityTheory.eOrliczPsiNorm` with
`MeasureTheory.eLuxemburgNorm (expPowerYoung p)`. -/
theorem eOrliczPsiNorm_eq_eLuxemburgNorm_expPowerYoung (p : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    eOrliczPsiNorm p X μ = MeasureTheory.eLuxemburgNorm (expPowerYoung p) X μ := by
  simp only [eOrliczPsiNorm_def, MeasureTheory.eLuxemburgNorm_def,
    show ∀ (ω : Ω) (c : ℝ≥0), ENNReal.ofReal (psiOrlicz p (|X ω| / (c : ℝ))) =
      expPowerYoung p (‖X ω‖₊ / c) from fun ω c ↦ by
        simp [psiOrlicz_def, expPowerYoung_apply, NNReal.coe_div, coe_nnNorm]]

/-- Exact equality of real-valued $\psi_p$-Orlicz norms `psiOrliczNorm` and `orliczPsiNorm`. -/
theorem psiOrliczNorm_eq_orliczPsiNorm (p : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    psiOrliczNorm p X μ = orliczPsiNorm p X μ := by
  rw [psiOrliczNorm_def, orliczPsiNorm_def, eOrliczPsiNorm_eq_eLuxemburgNorm_expPowerYoung]

/-- An explicit real bound on `psiOrliczNorm p X μ` under `MemOrliczPsi` yields the
corresponding `ENNReal.ofReal` upper bound on `eLuxemburgNorm (expPowerYoung p) X μ`. -/
theorem eLuxemburgNorm_expPowerYoung_le_of_memOrliczPsi {p K : ℝ} (hK : 0 ≤ K)
    {X : Ω → ℝ} {μ : Measure Ω} (hmem : MemOrliczPsi p X μ)
    (hle : psiOrliczNorm p X μ ≤ K) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung p) X μ ≤ ENNReal.ofReal K := by
  rw [← eOrliczPsiNorm_eq_eLuxemburgNorm_expPowerYoung]
  exact (ENNReal.le_ofReal_iff_toReal_le hmem hK).mpr hle

end LuxemburgBridges

/-! ### Second moment bound from $\psi_2$ Orlicz norm -/

section SecondMoment

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma ae_zero_of_psiOrliczNorm_two_eq_zero {μ : Measure Ω}
    {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi 2 X μ)
    (hzero : psiOrliczNorm 2 X μ = 0) : X =ᵐ[μ] 0 :=
  (eOrliczPsiNorm_eq_zero_iff zero_lt_two hX).mp
    ((ENNReal.toReal_eq_zero_iff _).mp hzero |>.resolve_right hmem)

private lemma integrable_and_integral_exp_div_sq_le_two {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : ℝ} {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    (hmem : MemOrliczPsi 2 X μ) (hle : psiOrliczNorm 2 X μ ≤ K) :
    Integrable (fun ω ↦ Real.exp ((X ω / K) ^ 2)) μ ∧
      ∫ ω, Real.exp ((X ω / K) ^ 2) ∂μ ≤ 2 := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp ((X ω / K) ^ 2)) μ :=
    (Real.continuous_exp.comp ((continuous_id.div_const K).pow 2)).comp_aestronglyMeasurable hX
  rcases eq_or_lt_of_le (psiOrliczNorm_nonneg 2 X μ) with hs0 | hs_pos
  · have hae := ae_zero_of_psiOrliczNorm_two_eq_zero hX hmem hs0.symm
    have hcongr : (fun ω ↦ Real.exp ((X ω / K) ^ 2)) =ᵐ[μ] fun _ ↦ (1 : ℝ) :=
      hae.mono fun _ hω ↦ by simp [hω]
    refine ⟨(integrable_const (1 : ℝ)).congr hcongr.symm, ?_⟩
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
    norm_num
  · set s : ℝ := psiOrliczNorm 2 X μ
    have h1 := lintegral_psiOrlicz_div_psiOrliczNorm_le_one zero_lt_two hX hmem hs_pos
    have hlint_s : ∫⁻ ω, ENNReal.ofReal (Real.exp ((X ω / s) ^ 2)) ∂μ ≤ 2 := by
      have hpt : ∀ ω, ENNReal.ofReal (Real.exp ((X ω / s) ^ 2)) =
          ENNReal.ofReal (psiOrlicz 2 (|X ω| / s)) + 1 := fun ω ↦ by
        have hsq : (|X ω| / s) ^ (2 : ℝ) = (X ω / s) ^ 2 := by
          rw [Real.rpow_two, div_pow, sq_abs, ← div_pow]
        rw [← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add (psiOrlicz_nonneg 2 (by positivity)) zero_le_one,
          psiOrlicz_def, hsq, sub_add_cancel]
      simp_rw [hpt]
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      exact (add_le_add_left h1 1).trans_eq one_add_one_eq_two
    have hle_pt : ∀ ω, Real.exp ((X ω / K) ^ 2) ≤ Real.exp ((X ω / s) ^ 2) := fun ω ↦ by
      refine Real.exp_le_exp.mpr ?_
      rw [div_pow, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hs_pos)
        (pow_le_pow_left₀ hs_pos.le hle 2)
    have hlint_K : ∫⁻ ω, ENNReal.ofReal (Real.exp ((X ω / K) ^ 2)) ∂μ ≤ 2 :=
      (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hle_pt ω)).trans hlint_s
    have hint : Integrable (fun ω ↦ Real.exp ((X ω / K) ^ 2)) μ :=
      (lintegral_ofReal_ne_top_iff_integrable hmeas
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).mp
          (hlint_K.trans_lt ENNReal.ofNat_lt_top).ne
    refine ⟨hint, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hmeas]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_two (by simpa using hlint_K)

/-- On a probability space, every a.e.-strongly-measurable $X \in L^{\psi_2}(\mu)$ belongs to
$L^2(\mu)$. -/
theorem memLp_two_of_memOrliczPsi_two {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi 2 X μ) :
    MemLp X 2 μ := by
  simpa using hmem.memLp zero_lt_two hX 2

/-- **Second moment bound from $\psi_2$ norm**: on a probability space, if
$X \in L^{\psi_2}(\mu)$ is a.e.-strongly-measurable with $\|X\|_{\psi_2} \le K$, then
$$\int X^2\,d\mu \le (\log 2)\,K^2.$$ -/
theorem integral_sq_le_log_two_mul_sq_of_memOrliczPsi {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : ℝ} (hK : 0 ≤ K) {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    (hmem : MemOrliczPsi 2 X μ) (hle : psiOrliczNorm 2 X μ ≤ K) :
    ∫ ω, X ω ^ 2 ∂μ ≤ Real.log 2 * K ^ 2 := by
  rcases hK.eq_or_lt with rfl | hKpos
  · have hzero : psiOrliczNorm 2 X μ = 0 :=
      le_antisymm hle (psiOrliczNorm_nonneg 2 X μ)
    have hcongr : (fun ω ↦ X ω ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
      (ae_zero_of_psiOrliczNorm_two_eq_zero hX hmem hzero).mono fun _ hω ↦ by simp [hω]
    rw [integral_congr_ae hcongr, integral_zero]
    simp
  · obtain ⟨hint_exp, hexp_le⟩ := integrable_and_integral_exp_div_sq_le_two hX hmem hle
    have hmeas_sq : AEStronglyMeasurable (fun ω ↦ (X ω / K) ^ 2) μ :=
      ((continuous_id.div_const K).pow 2).comp_aestronglyMeasurable hX
    have hint_sq : Integrable (fun ω ↦ (X ω / K) ^ 2) μ := by
      refine hint_exp.mono' hmeas_sq (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      linarith [Real.add_one_le_exp ((X ω / K) ^ 2)]
    have hjensen := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ mem_univ _) hint_sq hint_exp
    have hlog_le : ∫ ω, (X ω / K) ^ 2 ∂μ ≤ Real.log 2 :=
      (Real.le_log_iff_exp_le zero_lt_two).mpr (hjensen.trans hexp_le)
    have hdiv_eq : ∫ ω, (X ω / K) ^ 2 ∂μ = (∫ ω, X ω ^ 2 ∂μ) / K ^ 2 := by
      simp_rw [div_pow]
      exact integral_div (K ^ 2) (fun ω ↦ X ω ^ 2)
    rw [hdiv_eq, div_le_iff₀ (sq_pos_of_pos hKpos)] at hlog_le
    exact hlog_le

/-- Coarse second moment bound $\int X^2\,d\mu \le K^2$ for $\|X\|_{\psi_2} \le K$ (using
$\log 2 \le 1$). -/
theorem integral_sq_le_sq_of_memOrliczPsi {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : ℝ} (hK : 0 ≤ K) {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    (hmem : MemOrliczPsi 2 X μ) (hle : psiOrliczNorm 2 X μ ≤ K) :
    ∫ ω, X ω ^ 2 ∂μ ≤ K ^ 2 := by
  have hlog_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  calc ∫ ω, X ω ^ 2 ∂μ ≤ Real.log 2 * K ^ 2 :=
        integral_sq_le_log_two_mul_sq_of_memOrliczPsi hK hX hmem hle
    _ ≤ 1 * K ^ 2 := mul_le_mul_of_nonneg_right hlog_le1 (sq_nonneg K)
    _ = K ^ 2 := one_mul _

end SecondMoment

/-! ### Vershynin Proposition 2.5.2: MGF of centered $\psi_2$ variables and vectors -/

section VershyninMGF

private lemma exp_le_add_exp_sq (x : ℝ) : Real.exp x ≤ x + Real.exp (x ^ 2) := by
  let g : ℝ → ℝ := fun u ↦ u + Real.exp (u ^ 2) - Real.exp u
  let g' : ℝ → ℝ := fun u ↦ 1 + 2 * u * Real.exp (u ^ 2) - Real.exp u
  let g'' : ℝ → ℝ := fun u ↦ (2 + 4 * u ^ 2) * Real.exp (u ^ 2) - Real.exp u
  have hg' : ∀ u : ℝ, HasDerivAt g (g' u) u := fun u ↦ by
    have hsq : HasDerivAt (fun v : ℝ ↦ Real.exp (v ^ 2)) (2 * u * Real.exp (u ^ 2)) u := by
      simpa [mul_comm] using ((hasDerivAt_pow 2 u).exp).congr_deriv (by norm_num; ring)
    exact ((hasDerivAt_id u).add hsq).sub (Real.hasDerivAt_exp u)
  have hg'' : ∀ u : ℝ, HasDerivAt g' (g'' u) u := fun u ↦ by
    have hsq : HasDerivAt (fun v : ℝ ↦ Real.exp (v ^ 2)) (2 * u * Real.exp (u ^ 2)) u := by
      simpa [mul_comm] using ((hasDerivAt_pow 2 u).exp).congr_deriv (by norm_num; ring)
    have hmul : HasDerivAt (fun v : ℝ ↦ 2 * v * Real.exp (v ^ 2))
        (2 * Real.exp (u ^ 2) + 2 * u * (2 * u * Real.exp (u ^ 2))) u :=
      (((hasDerivAt_id u).const_mul 2).mul hsq).congr_deriv (by simp)
    exact (((hasDerivAt_const u (1 : ℝ)).add hmul).sub (Real.hasDerivAt_exp u)).congr_deriv (by
      dsimp only [g'']; ring)
  have hg''_nn : ∀ u : ℝ, 0 ≤ g'' u := fun u ↦ by
    have hexp14 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
      have hpow4 : Real.exp (1 / 4 : ℝ) ^ 4 = Real.exp 1 := by
        rw [← exp_natCast_mul]; norm_num
      by_contra! hgt
      have hpow_gt : (2 : ℝ) ^ 4 < Real.exp (1 / 4 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ hgt zero_le_two (by decide)
      rw [hpow4] at hpow_gt; linarith [Real.exp_one_lt_three]
    have hquad : u - u ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
    have h1 : Real.exp (u - u ^ 2) ≤ 2 + 4 * u ^ 2 :=
      (Real.exp_le_exp.mpr hquad).trans (hexp14.trans (by linarith [sq_nonneg u]))
    have hmul : Real.exp (u - u ^ 2) * Real.exp (u ^ 2) ≤ (2 + 4 * u ^ 2) * Real.exp (u ^ 2) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    rw [← Real.exp_add, sub_add_cancel] at hmul
    dsimp only [g'']; linarith
  have hconv : ConvexOn ℝ Set.univ g :=
    convexOn_of_hasDerivWithinAt2_nonneg convex_univ (by fun_prop)
      (fun u _ ↦ (hg' u).hasDerivWithinAt) (fun u _ ↦ (hg'' u).hasDerivWithinAt)
      (fun u _ ↦ hg''_nn u)
  have hg0 : g 0 = 0 := by simp [g]
  have hg'0 : g' 0 = 0 := by simp [g']
  suffices 0 ≤ g x by dsimp only [g] at this; linarith
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hslope := hconv.slope_le_of_hasDerivAt (mem_univ x) (mem_univ 0) hx (hg' 0)
    rw [hg'0, slope_def_field, hg0, zero_sub, div_le_iff₀ (sub_pos.mpr hx), zero_mul] at hslope
    linarith
  · simp [hg0]
  · have hslope := hconv.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ x) hx (hg' 0)
    rw [hg'0, slope_def_field, hg0, sub_zero, sub_zero, le_div_iff₀ hx, zero_mul] at hslope
    exact hslope

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Exponential integrability from $\psi_2$ norm**: on a probability space, if
$X \in L^{\psi_2}(\mu)$ is a.e.-strongly-measurable with $\|X\|_{\psi_2} \le K$, then
$\exp(t X)$ is integrable for all $t \in \mathbb{R}$. -/
theorem integrable_exp_mul_of_memOrliczPsi_two {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : ℝ} (hK : 0 ≤ K) {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    (hmem : MemOrliczPsi 2 X μ) (hle : psiOrliczNorm 2 X μ ≤ K) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (t * X ω)) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable (hX.const_mul t)
  rcases hK.eq_or_lt with rfl | hKpos
  · have hzero : psiOrliczNorm 2 X μ = 0 := le_antisymm hle (psiOrliczNorm_nonneg 2 X μ)
    have hae := ae_zero_of_psiOrliczNorm_two_eq_zero hX hmem hzero
    exact (integrable_const (1 : ℝ)).congr (hae.mono fun _ hω ↦ by simp [hω])
  · obtain ⟨hint_exp, _⟩ := integrable_and_integral_exp_div_sq_le_two hX hmem hle
    refine (hint_exp.const_mul (Real.exp ((t * K) ^ 2 / 4))).mono' hmeas (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ (X ω / K - t * K / 2) ^ 2 := sq_nonneg _
    have hid : t * X ω = (t * K) * (X ω / K) := by field_simp [hKpos.ne']
    nlinarith

/-- **Vershynin Proposition 2.5.2 (sharp centered $\psi_2$ MGF bound)**: on a probability space,
if $X \in L^{\psi_2}(\mu)$ is a.e.-strongly-measurable with $\mathbb{E}[X] = 0$ and
$\|X\|_{\psi_2} \le K$, then for every $t \in \mathbb{R}$,
$$\int \exp(t X)\,d\mu \le \exp(t^2 K^2).$$ -/
theorem integral_exp_mul_le_exp_sq_of_memOrliczPsi_two {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : ℝ} (hK : 0 ≤ K) {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    (hmem : MemOrliczPsi 2 X μ) (hle : psiOrliczNorm 2 X μ ≤ K)
    (hmean : ∫ ω, X ω ∂μ = 0) (t : ℝ) :
    ∫ ω, Real.exp (t * X ω) ∂μ ≤ Real.exp (t ^ 2 * K ^ 2) := by
  rcases hK.eq_or_lt with rfl | hKpos
  · have hzero : psiOrliczNorm 2 X μ = 0 := le_antisymm hle (psiOrliczNorm_nonneg 2 X μ)
    have hcongr : (fun ω ↦ Real.exp (t * X ω)) =ᵐ[μ] fun _ ↦ (1 : ℝ) :=
      (ae_zero_of_psiOrliczNorm_two_eq_zero hX hmem hzero).mono fun _ hω ↦ by simp [hω]
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]; simp
  · rcases eq_or_ne t 0 with rfl | ht0
    · simp
    obtain ⟨hint_exp, hexp_le⟩ := integrable_and_integral_exp_div_sq_le_two hX hmem hle
    have hint_tX := integrable_exp_mul_of_memOrliczPsi_two hK hX hmem hle t
    by_cases hsmall : |t| * K ≤ 1
    · set α : ℝ := (t * K) ^ 2
      have hα_pos : 0 < α := sq_pos_of_ne_zero (mul_ne_zero ht0 hKpos.ne')
      have hα_le1 : α ≤ 1 := by
        calc α = (|t| * K) ^ 2 := by rw [mul_pow, sq_abs, ← mul_pow]
          _ ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) hsmall 2
          _ = 1 := one_pow 2
      let Y : Ω → ℝ := fun ω ↦ Real.exp ((X ω / K) ^ 2)
      have hY_pow : ∀ ω, Y ω ^ α = Real.exp ((t * X ω) ^ 2) := fun ω ↦ by
        dsimp only [Y]; rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        congr 1; dsimp only [α]; field_simp [hKpos.ne']
      have hY_meas : AEStronglyMeasurable (fun ω ↦ Y ω ^ α) μ := by
        simp_rw [hY_pow]
        exact (Real.continuous_exp.comp ((continuous_const.mul continuous_id).pow 2))
          |>.comp_aestronglyMeasurable hX
      have hint_Yα : Integrable (fun ω ↦ Y ω ^ α) μ := by
        refine hint_exp.mono' hY_meas (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _)]
        exact (Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp (sq_nonneg _)) hα_le1).trans_eq
          (Real.rpow_one _)
      have hint_rhs : Integrable (fun ω ↦ t * X ω + Y ω ^ α) μ :=
        ((hmem.integrable zero_lt_two hX).const_mul t).add hint_Yα
      have hstep1 : ∫ ω, Real.exp (t * X ω) ∂μ ≤ ∫ ω, Y ω ^ α ∂μ := by
        refine (integral_mono hint_tX hint_rhs fun ω ↦ ?_).trans_eq ?_
        · rw [hY_pow]; exact exp_le_add_exp_sq (t * X ω)
        · rw [integral_add ((hmem.integrable zero_lt_two hX).const_mul t) hint_Yα,
            integral_const_mul, hmean, mul_zero, zero_add]
      have hjensen := (convexOn_rpow (one_le_one_div hα_pos hα_le1)).map_integral_le
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity)) isClosed_Ici
        (ae_of_all _ fun ω ↦ mem_Ici.mpr (Real.rpow_nonneg (Real.exp_pos _).le _))
        hint_Yα (hint_exp.congr (ae_of_all _ fun ω ↦ by
          dsimp only [Function.comp_apply]
          rw [← Real.rpow_mul (Real.exp_pos _).le, mul_one_div_cancel hα_pos.ne', Real.rpow_one]))
      have hpow_int : (∫ ω, Y ω ^ α ∂μ) ^ (1 / α) ≤ 2 := by
        refine hjensen.trans ?_
        rw [show (fun x ↦ (fun y : ℝ ↦ y ^ (1 / α)) (Y x ^ α)) = Y from funext fun ω ↦ by
          dsimp only
          rw [← Real.rpow_mul (Real.exp_pos _).le, mul_one_div_cancel hα_pos.ne', Real.rpow_one]]
        exact hexp_le
      have hstep2 : ∫ ω, Y ω ^ α ∂μ ≤ (2 : ℝ) ^ α := by
        have hint_nn : 0 ≤ ∫ ω, Y ω ^ α ∂μ :=
          integral_nonneg fun _ ↦ Real.rpow_nonneg (Real.exp_pos _).le _
        have hle_rpow := Real.rpow_le_rpow (Real.rpow_nonneg hint_nn _) hpow_int hα_pos.le
        rwa [← Real.rpow_mul hint_nn, one_div_mul_cancel hα_pos.ne', Real.rpow_one] at hle_rpow
      have hstep3 : (2 : ℝ) ^ α ≤ Real.exp (t ^ 2 * K ^ 2) := by
        rw [Real.rpow_def_of_pos zero_lt_two]; refine Real.exp_le_exp.mpr ?_
        have hlog1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        calc Real.log 2 * α ≤ 1 * α := mul_le_mul_of_nonneg_right hlog1 hα_pos.le
          _ = t ^ 2 * K ^ 2 := by dsimp only [α]; ring
      exact hstep1.trans (hstep2.trans hstep3)
    · push Not at hsmall
      have hα_gt1 : 1 < t ^ 2 * K ^ 2 := by
        have hsq : 1 ^ 2 < (|t| * K) ^ 2 := pow_lt_pow_left₀ hsmall zero_le_one two_ne_zero
        rwa [one_pow, mul_pow, sq_abs] at hsq
      have hpt : ∀ ω, Real.exp (t * X ω) ≤
          Real.exp ((t * K) ^ 2 / 4) * Real.exp ((X ω / K) ^ 2) := fun ω ↦ by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hsq : 0 ≤ (X ω / K - t * K / 2) ^ 2 := sq_nonneg _
        have hid : t * X ω = (t * K) * (X ω / K) := by field_simp [hKpos.ne']
        nlinarith
      have hstep1 : ∫ ω, Real.exp (t * X ω) ∂μ ≤ 2 * Real.exp ((t * K) ^ 2 / 4) := by
        calc ∫ ω, Real.exp (t * X ω) ∂μ
            ≤ ∫ ω, Real.exp ((t * K) ^ 2 / 4) * Real.exp ((X ω / K) ^ 2) ∂μ :=
              integral_mono hint_tX (hint_exp.const_mul _) hpt
          _ = Real.exp ((t * K) ^ 2 / 4) * ∫ ω, Real.exp ((X ω / K) ^ 2) ∂μ :=
              integral_const_mul _ _
          _ ≤ Real.exp ((t * K) ^ 2 / 4) * 2 :=
              mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
          _ = 2 * Real.exp ((t * K) ^ 2 / 4) := mul_comm _ _
      refine hstep1.trans ?_
      rw [← Real.exp_log zero_lt_two, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hlog34 : Real.log 2 ≤ 3 / 4 := by linarith [Real.log_two_lt_d9]
      nlinarith

/-- **Scalar `HasSubgaussianMGF` from $\psi_2$ norm**: a centered a.e.-strongly-measurable
variable with $\|X\|_{\psi_2} \le K$ ($K \ge 0$) satisfies
`HasSubgaussianMGF X ⟨2 * K ^ 2, _⟩ μ`. -/
theorem hasSubgaussianMGF_of_memOrliczPsi_two {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : ℝ} (hK : 0 ≤ K) {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    (hmem : MemOrliczPsi 2 X μ) (hle : psiOrliczNorm 2 X μ ≤ K)
    (hmean : ∫ ω, X ω ∂μ = 0) :
    HasSubgaussianMGF X ⟨2 * K ^ 2, by positivity⟩ μ where
  integrable_exp_mul := integrable_exp_mul_of_memOrliczPsi_two hK hX hmem hle
  mgf_le t := by
    rw [mgf]
    refine (integral_exp_mul_le_exp_sq_of_memOrliczPsi_two hK hX hmem hle hmean t).trans_eq ?_
    change Real.exp (t ^ 2 * K ^ 2) = Real.exp ((2 * K ^ 2) * t ^ 2 / 2)
    congr 1; ring

/-- **Directional-mean $\psi_2$ criterion for `HasSubgaussianVectorMGF`**: if every unit-sphere
projection $\langle u, X \rangle$ is centered with $\psi_2$-norm at most $K$, then $X$ satisfies
`HasSubgaussianVectorMGF X 0 (Real.sqrt 2 * K) μ`. -/
theorem hasSubgaussianVectorMGF_of_psiOrliczNorm_inner {ι : Type*} [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℝ} (hK : 0 ≤ K)
    {X : Ω → EuclideanSpace ℝ ι} (hX : AEStronglyMeasurable X μ)
    (hmean : ∀ u : EuclideanSpace ℝ ι, ‖u‖ = 1 → ∫ ω, inner ℝ u (X ω) ∂μ = 0)
    (hdir : ∀ u : EuclideanSpace ℝ ι, ‖u‖ = 1 →
      MemOrliczPsi 2 (fun ω ↦ inner ℝ u (X ω)) μ ∧
        psiOrliczNorm 2 (fun ω ↦ inner ℝ u (X ω)) μ ≤ K) :
    HasSubgaussianVectorMGF X 0 (Real.sqrt 2 * K) μ := by
  rw [hasSubgaussianVectorMGF_iff_hasSubgaussianMGF]
  refine ⟨by positivity, fun α ↦ ?_⟩
  simp only [sub_zero]
  by_cases hα : α = 0
  · subst hα
    simp only [inner_zero_left, norm_zero, zero_pow two_ne_zero, zero_mul]
    refine ⟨by simp, fun t ↦ ?_⟩
    simp only [mgf, mul_zero, Real.exp_zero, integral_const, probReal_univ, one_smul,
      Real.one_le_exp_iff]
    exact div_nonneg (mul_nonneg (Nonneg.val_nonneg _) (sq_nonneg _)) zero_le_two
  · have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
    let u : EuclideanSpace ℝ ι := ‖α‖⁻¹ • α
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hα_pos.ne']
    obtain ⟨hmem_u, hle_u⟩ := hdir u hu_norm
    have hmeas_u : AEStronglyMeasurable (fun ω ↦ inner ℝ u (X ω)) μ :=
      (continuous_const.inner continuous_id).comp_aestronglyMeasurable hX
    have hsg_α := (hasSubgaussianMGF_of_memOrliczPsi_two hK hmeas_u hmem_u hle_u
      (hmean u hu_norm)).const_mul ‖α‖
    have hc_eq : (⟨‖α‖ ^ 2, sq_nonneg ‖α‖⟩ * ⟨2 * K ^ 2, by positivity⟩ : ℝ≥0) =
        ⟨‖α‖ ^ 2 * (Real.sqrt 2 * K) ^ 2, by positivity⟩ := by
      ext; change ‖α‖ ^ 2 * (2 * K ^ 2) = ‖α‖ ^ 2 * (Real.sqrt 2 * K) ^ 2
      rw [mul_pow, Real.sq_sqrt zero_le_two]
    rw [hc_eq] at hsg_α
    refine hsg_α.congr (.of_forall fun ω ↦ ?_)
    dsimp only [u]; rw [real_inner_smul_left, mul_inv_cancel_left₀ hα_pos.ne']

/-- **Vector $\psi_2$ criterion for `HasSubgaussianVectorMGF`**: if $X : \Omega \to
\mathrm{EuclideanSpace}\ \mathbb{R}\ \iota$ is centered ($\int X\,d\mu = 0$) and every
unit-vector projection $\langle u, X \rangle$ lies in $L^{\psi_2}(\mu)$ with norm at most $K$,
then `HasSubgaussianVectorMGF X 0 (Real.sqrt 2 * K) μ`. -/
theorem hasSubgaussianVectorMGF_of_psiOrliczNorm {ι : Type*} [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℝ} (hK : 0 ≤ K)
    {X : Ω → EuclideanSpace ℝ ι} (hX : AEStronglyMeasurable X μ)
    (hmean : ∫ ω, X ω ∂μ = 0)
    (hdir : ∀ u : EuclideanSpace ℝ ι, ‖u‖ = 1 →
      MemOrliczPsi 2 (fun ω ↦ inner ℝ u (X ω)) μ ∧
        psiOrliczNorm 2 (fun ω ↦ inner ℝ u (X ω)) μ ≤ K) :
    HasSubgaussianVectorMGF X 0 (Real.sqrt 2 * K) μ := by
  classical
  have hcoord_int : ∀ i : ι, Integrable (fun ω ↦ (X ω).ofLp i) μ := fun i ↦ by
    let e : EuclideanSpace ℝ ι := EuclideanSpace.single i (1 : ℝ)
    have he_norm : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
    have hmeas_e : AEStronglyMeasurable (fun ω ↦ inner ℝ e (X ω)) μ :=
      (continuous_const.inner continuous_id).comp_aestronglyMeasurable hX
    refine ((hdir e he_norm).1.integrable zero_lt_two hmeas_e).congr (.of_forall fun ω ↦ ?_)
    simp [e, EuclideanSpace.inner_single_left]
  have hX_int : Integrable X μ := by
    have hdecomp : X = fun ω ↦ ∑ i : ι, (X ω).ofLp i • EuclideanSpace.single i (1 : ℝ) := by
      ext ω j; simp [EuclideanSpace.single, Pi.single_apply]
    rw [hdecomp]
    have hsum_int : ∀ s : Finset ι,
        Integrable (fun ω ↦ ∑ i ∈ s, (X ω).ofLp i • EuclideanSpace.single i (1 : ℝ)) μ :=
      fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]; exact ((hcoord_int a).smul_const _).add ih
    exact hsum_int Finset.univ
  refine hasSubgaussianVectorMGF_of_psiOrliczNorm_inner hK hX (fun u _ ↦ ?_) hdir
  have hcomm := (innerSL ℝ u).integral_comp_comm hX_int
  simpa [innerSL_apply_apply, hmean] using hcomm

end VershyninMGF

/-! ### Jin et al. (2019) Lemma 1: Euclidean norm tail concentration -/

section NormTail

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma hasSubgaussianVectorMGF_unit_scale {ι : Type*} [Fintype ι] {μ : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} {σ : ℝ} (hσ : 0 < σ)
    (hX : HasSubgaussianVectorMGF X 0 (Real.sqrt 2 * σ) μ) :
    HasSubgaussianVectorMGF (fun ω ↦ (Real.sqrt 2 * σ)⁻¹ • X ω) 0 1 μ := by
  have hc : 0 < Real.sqrt 2 * σ := mul_pos (Real.sqrt_pos.mpr zero_lt_two) hσ
  have h1 : ‖(Real.sqrt 2 * σ)⁻¹‖₊ ^ 2 * NNReal.mk ((Real.sqrt 2 * σ) ^ 2) (sq_nonneg _) =
      NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1) := by
    ext
    simp only [NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hc), NNReal.coe_mk, one_pow]
    field_simp [hc.ne']
  exact ⟨zero_le_one,
    (h1 ▸ hX.2.const_smul (Real.sqrt 2 * σ)⁻¹).congr (.of_forall fun ω ↦ by simp)⟩

/-- **Jin et al. (2019) Lemma 1 (strict Euclidean norm tail bound)**: for a random vector
$X : \Omega \to \mathrm{EuclideanSpace}\ \mathbb{R}\ \iota$ ($\dim \ge 1$) satisfying
`HasSubgaussianVectorMGF X 0 (Real.sqrt 2 * σ) μ` with $\sigma \ge 0$ and $t \ge 0$,
$$\mu_{\mathbb{R}}\!\left(\left\{\|X\|_2 > \sqrt{|\iota|}\,t \sigma\right\}\right)
  \le 2 \exp\!\left(-\frac{t^2}{16}\right).$$ -/
theorem measureReal_norm_gt_le_of_hasSubgaussianVectorMGF {ι : Type*} [Fintype ι]
    (hι : 1 ≤ Fintype.card ι) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ ι} {σ t : ℝ} (hσ : 0 ≤ σ) (ht : 0 ≤ t)
    (hX : HasSubgaussianVectorMGF X 0 (Real.sqrt 2 * σ) μ) :
    μ.real {ω | Real.sqrt (Fintype.card ι : ℝ) * t * σ < ‖X ω‖} ≤
      2 * Real.exp (-t ^ 2 / 16) := by
  classical
  rcases hσ.eq_or_lt with rfl | hσpos
  · simp only [mul_zero] at hX ⊢
    have hae := hX.ae_eq_of_zero
    have hsub : {ω : Ω | 0 < ‖X ω‖} ⊆ {ω : Ω | X ω ≠ 0} := fun ω (hω : 0 < ‖X ω‖) h0 ↦ by
      simp [h0] at hω
    have hnull : μ {ω : Ω | X ω ≠ 0} = 0 := by rwa [← ae_iff]
    have hmr : μ.real {ω : Ω | X ω ≠ 0} = 0 := by simp [measureReal_def, hnull]
    exact ((measureReal_mono hsub).trans_eq hmr).trans (by positivity)
  by_cases hsmall : t ≤ Real.sqrt (16 * Real.log 2)
  · have hsq : t ^ 2 ≤ 16 * Real.log 2 := by
      have h := pow_le_pow_left₀ ht hsmall 2; rwa [Real.sq_sqrt (by positivity)] at h
    have hexp_ge : 1 / 2 ≤ Real.exp (-t ^ 2 / 16) := by
      rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
        rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div]]
      exact Real.exp_le_exp.mpr (by linarith)
    have hprob1 : μ.real {ω | Real.sqrt (Fintype.card ι : ℝ) * t * σ < ‖X ω‖} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    linarith
  · push Not at hsmall
    have ht_sq : 16 * Real.log 2 < t ^ 2 := by
      have hlt := pow_lt_pow_left₀ hsmall (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at hlt
    have ht3 : 3 < t := by have hlog : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9; nlinarith
    set d : ℝ := (Fintype.card ι : ℝ)
    have hd1 : 1 ≤ d := Nat.one_le_cast.mpr hι
    have hsqrt_d_le : Real.sqrt d ≤ d := by rw [Real.sqrt_le_left (by positivity)]; nlinarith
    let c : ℝ := Real.sqrt 2 * σ
    have hc : 0 < c := mul_pos (Real.sqrt_pos.mpr zero_lt_two) hσpos
    let Y : Ω → EuclideanSpace ℝ ι := fun ω ↦ c⁻¹ • X ω
    let u : ℝ := t ^ 2 / 16
    have hu : 0 ≤ u := by positivity
    have hquad :=
      (hasSubgaussianVectorMGF_unit_scale hσpos hX).measureReal_quadForm_gt_le_zero_one
        (1 : Matrix ι ι ℝ) hu
    have htr1 : ((1 : Matrix ι ι ℝ)ᵀ * (1 : Matrix ι ι ℝ)).trace = d := by
      simp [d, Matrix.trace_one]
    have htr2 : (((1 : Matrix ι ι ℝ)ᵀ * (1 : Matrix ι ι ℝ)) ^ 2).trace = d := by
      simp [d, Matrix.trace_one]
    have hnorm1 : ‖(1 : Matrix ι ι ℝ)ᵀ * (1 : Matrix ι ι ℝ)‖ ≤ 1 := by
      simpa using (Matrix.l2_opNorm_one_le : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1)
    have hrhs_le : ((1 : Matrix ι ι ℝ)ᵀ * (1 : Matrix ι ι ℝ)).trace +
        2 * Real.sqrt ((((1 : Matrix ι ι ℝ)ᵀ * (1 : Matrix ι ι ℝ)) ^ 2).trace * u) +
        2 * ‖(1 : Matrix ι ι ℝ)ᵀ * (1 : Matrix ι ι ℝ)‖ * u ≤ d * t ^ 2 / 2 := by
      rw [htr1, htr2]
      have hsqrt_u : Real.sqrt (d * u) = Real.sqrt d * t / 4 := by
        rw [show d * u = d * (t / 4) ^ 2 by dsimp only [u]; ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
      have hmul_norm : 2 * ‖(1 : Matrix ι ι ℝ)ᵀ * (1 : Matrix ι ι ℝ)‖ * u ≤ 2 * u :=
        mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hnorm1 zero_le_two).trans_eq (mul_one 2)) hu
      have h2u : 2 * u = t ^ 2 / 8 := by dsimp only [u]; ring
      have h9 : 9 ≤ t ^ 2 := by nlinarith
      have ht_sq_div : t ≤ t ^ 2 / 3 := by nlinarith
      have hd_t1 : d ≤ d * t ^ 2 / 9 := by nlinarith
      have hd_t2 : Real.sqrt d * t / 2 ≤ d * t ^ 2 / 6 := by nlinarith
      have hd_t3 : t ^ 2 / 8 ≤ d * t ^ 2 / 8 := by nlinarith
      linarith
    have hsub : {ω : Ω | Real.sqrt d * t * σ < ‖X ω‖} ⊆
        {ω : Ω | ‖WithLp.toLp 2 ((1 : Matrix ι ι ℝ) *ᵥ (Y ω).ofLp)‖ ^ 2 >
          ((1 : Matrix ι ι ℝ)ᵀ * (1 : Matrix ι ι ℝ)).trace +
            2 * Real.sqrt ((((1 : Matrix ι ι ℝ)ᵀ * (1 : Matrix ι ι ℝ)) ^ 2).trace * u) +
            2 * ‖(1 : Matrix ι ι ℝ)ᵀ * (1 : Matrix ι ι ℝ)‖ * u} := fun ω hω ↦ by
      have hnorm_Y : ‖WithLp.toLp 2 ((1 : Matrix ι ι ℝ) *ᵥ (Y ω).ofLp)‖ = c⁻¹ * ‖X ω‖ := by
        simp only [Matrix.one_mulVec, WithLp.toLp_ofLp, Y, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hc)]
      rw [Set.mem_ofPred_eq, hnorm_Y]
      have hlt_sq : d * t ^ 2 * σ ^ 2 < ‖X ω‖ ^ 2 := by
        have h1 := pow_lt_pow_left₀ (Set.mem_ofPred.mp hω) (by positivity) two_ne_zero
        rwa [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h1
      have hc2 : c ^ 2 = 2 * σ ^ 2 := by
        dsimp only [c]; rw [mul_pow, Real.sq_sqrt zero_le_two]
      have hY_gt : d * t ^ 2 / 2 < (c⁻¹ * ‖X ω‖) ^ 2 := by
        rw [mul_pow, inv_pow, hc2, inv_mul_eq_div, lt_div_iff₀ (by positivity)]
        linarith
      exact hrhs_le.trans_lt hY_gt
    have hexp_eq : Real.exp (-u) = Real.exp (-t ^ 2 / 16) := by dsimp only [u]; ring_nf
    have hexp_pos : 0 < Real.exp (-t ^ 2 / 16) := Real.exp_pos _
    have hstep := (measureReal_mono hsub).trans hquad
    rw [hexp_eq] at hstep; linarith

/-- **Jin et al. (2019) Lemma 1 (non-strict Euclidean norm tail bound)**: for a random vector
$X : \Omega \to \mathrm{EuclideanSpace}\ \mathbb{R}\ \iota$ ($\dim \ge 1$) satisfying
`HasSubgaussianVectorMGF X 0 (Real.sqrt 2 * σ) μ` with $\sigma > 0$ and $t \ge 0$,
$$\mu_{\mathbb{R}}\!\left(\left\{\|X\|_2 \ge \sqrt{|\iota|}\,t \sigma\right\}\right)
  \le 2 \exp\!\left(-\frac{t^2}{16}\right).$$ -/
theorem measureReal_norm_ge_le_of_hasSubgaussianVectorMGF {ι : Type*} [Fintype ι]
    (hι : 1 ≤ Fintype.card ι) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ ι} {σ t : ℝ} (hσ : 0 < σ) (ht : 0 ≤ t)
    (hX : HasSubgaussianVectorMGF X 0 (Real.sqrt 2 * σ) μ) :
    μ.real {ω | Real.sqrt (Fintype.card ι : ℝ) * t * σ ≤ ‖X ω‖} ≤
      2 * Real.exp (-t ^ 2 / 16) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · have hprob1 : μ.real {ω | Real.sqrt (Fintype.card ι : ℝ) * 0 * σ ≤ ‖X ω‖} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hexp1 : Real.exp (-0 ^ 2 / 16) = 1 := by norm_num
    linarith
  · have hseq : ∀ n : ℕ,
        μ.real {ω | Real.sqrt (Fintype.card ι : ℝ) * t * σ ≤ ‖X ω‖} ≤
          2 * Real.exp (-(t * ((n : ℝ) / ((n : ℝ) + 1))) ^ 2 / 16) := fun n ↦ by
      let tn : ℝ := t * ((n : ℝ) / ((n : ℝ) + 1))
      have htn_lt : tn < t :=
        mul_lt_of_lt_one_right ht_pos ((div_lt_one (by positivity)).mpr (lt_add_one _))
      have hsqrt_pos : 0 < Real.sqrt (Fintype.card ι : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hι))
      have hsub : {ω : Ω | Real.sqrt (Fintype.card ι : ℝ) * t * σ ≤ ‖X ω‖} ⊆
          {ω : Ω | Real.sqrt (Fintype.card ι : ℝ) * tn * σ < ‖X ω‖} := fun ω hω ↦
        (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left htn_lt hsqrt_pos) hσ).trans_le hω
      exact (measureReal_mono hsub).trans
        (measureReal_norm_gt_le_of_hasSubgaussianVectorMGF hι hσ.le (by positivity) hX)
    have htend_ratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      have heq : (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) =
          fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1) := funext fun n ↦ by
        have hne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]; ring
      rw [heq]
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
    have htend : Tendsto (fun n : ℕ ↦
        2 * Real.exp (-(t * ((n : ℝ) / ((n : ℝ) + 1))) ^ 2 / 16))
        atTop (𝓝 (2 * Real.exp (-t ^ 2 / 16))) := by
      have htn : Tendsto (fun n : ℕ ↦ t * ((n : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 t) := by
        simpa [mul_one] using (tendsto_const_nhds (x := t)).mul htend_ratio
      exact (Real.continuous_exp.continuousAt.tendsto.comp
        ((htn.pow 2).neg.div_const 16)).const_mul 2
    exact ge_of_tendsto htend (Eventually.of_forall hseq)

end NormTail

/-! ### Rademacher sharpness witness and non-centered counterexample -/

section Witnesses

/-- **Rademacher sharpness witness**: under `TauCeti.Probability.rademacherMeasure`, `id`
satisfies `MemOrliczPsi 2` with norm $K = 1 / \sqrt{\log 2}$, achieves exact equality in the
second-moment bound $\int x^2\,d\mu = (\log 2)\,K^2 = 1$, and satisfies the centered MGF bound
$\int \exp(t x)\,d\mu \le \exp(t^2 K^2)$ and `HasSubgaussianMGF`. -/
theorem rademacher_orliczSubgaussianMGF_witness :
    let μ := TauCeti.Probability.rademacherMeasure
    let K : ℝ := 1 / Real.sqrt (Real.log 2)
    MemOrliczPsi 2 (id : ℝ → ℝ) μ ∧ psiOrliczNorm 2 (id : ℝ → ℝ) μ = K ∧
      ∫ x : ℝ, (id x) ^ 2 ∂μ = Real.log 2 * K ^ 2 ∧
      (∀ t : ℝ, ∫ x : ℝ, Real.exp (t * id x) ∂μ ≤ Real.exp (t ^ 2 * K ^ 2)) ∧
      HasSubgaussianMGF (id : ℝ → ℝ) ⟨2 * K ^ 2, by positivity⟩ μ := by
  intro μ K
  obtain ⟨hmem, hnorm_rpow⟩ := memOrliczPsi_id_rademacherMeasure zero_lt_two
  have hnorm : psiOrliczNorm 2 (id : ℝ → ℝ) μ = K := by
    dsimp only [K]; rw [hnorm_rpow, Real.sqrt_eq_rpow]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsq_eq : ∫ x : ℝ, (id x) ^ 2 ∂μ = Real.log 2 * K ^ 2 := by
    have hm2 := TauCeti.Probability.integral_pow_rademacherMeasure 2
    have hK2 : Real.log 2 * K ^ 2 = 1 := by
      dsimp only [K]; rw [div_pow, one_pow, Real.sq_sqrt hlog2.le]; field_simp [hlog2.ne']
    dsimp only [id_eq]; exact hm2.trans hK2.symm
  have hmean : ∫ x : ℝ, (id : ℝ → ℝ) x ∂μ = 0 := TauCeti.Probability.integral_id_rademacherMeasure
  refine ⟨hmem, hnorm, hsq_eq,
    integral_exp_mul_le_exp_sq_of_memOrliczPsi_two (by positivity)
      aestronglyMeasurable_id hmem hnorm.le hmean,
    hasSubgaussianMGF_of_memOrliczPsi_two (by positivity)
      aestronglyMeasurable_id hmem hnorm.le hmean⟩

/-- **Necessity of centering in `integral_exp_mul_le_exp_sq_of_memOrliczPsi_two`**: on the
nontrivial probability space `(ℝ, rademacherMeasure)`, the non-centered variable $X(x) = x + 1$
satisfies `MemOrliczPsi 2 X μ` and $\int X\,d\mu = 1 \ne 0$, yet violates
$\int \exp(t X)\,d\mu \le \exp(t^2 \|X\|_{\psi_2}^2)$ at $t = 1 / 8$. -/
theorem exists_nontrivial_not_integral_exp_mul_le_exp_sq_of_memOrliczPsi_two :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : Ω → ℝ) (t : ℝ),
      AEStronglyMeasurable X μ ∧ MemOrliczPsi 2 X μ ∧ ∫ ω, X ω ∂μ ≠ 0 ∧
        Real.exp (t ^ 2 * (psiOrliczNorm 2 X μ) ^ 2) < ∫ ω, Real.exp (t * X ω) ∂μ := by
  let μ := TauCeti.Probability.rademacherMeasure
  let X : ℝ → ℝ := fun x ↦ x + 1
  have hX_meas : AEStronglyMeasurable X μ := (measurable_id.add_const 1).aestronglyMeasurable
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let c₀ : ℝ := 2 / Real.sqrt (Real.log 3)
  have hc₀_pos : 0 < c₀ := div_pos two_pos (Real.sqrt_pos.mpr hlog3)
  let c₀NN : ℝ≥0 := ⟨c₀, hc₀_pos.le⟩
  have hmod : ∫⁻ x, ENNReal.ofReal (psiOrlicz 2 (|X x| / (c₀NN : ℝ))) ∂μ ≤ 1 := by
    change ∫⁻ x, ENNReal.ofReal (psiOrlicz 2 (|X x| / c₀)) ∂μ ≤ 1
    dsimp only [μ]
    rw [TauCeti.Probability.rademacherMeasure_eq, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
    have hXneg : psiOrlicz 2 (|X (-1)| / c₀) = 0 := by simp [X, psiOrlicz_zero zero_lt_two]
    have hXpos : psiOrlicz 2 (|X 1| / c₀) = 2 := by
      have harg : |X 1| / c₀ = Real.sqrt (Real.log 3) := by
        dsimp only [X, c₀]; rw [show (1 : ℝ) + 1 = 2 by norm_num, abs_of_pos two_pos]; field_simp
      rw [harg, psiOrlicz_def, Real.rpow_two, Real.sq_sqrt hlog3.le, Real.exp_log (by norm_num)]
      norm_num
    simp [hXneg, hXpos, ENNReal.smul_def]
  have hnorm_le_coe : eOrliczPsiNorm 2 X μ ≤ (c₀NN : ℝ≥0∞) :=
    (eOrliczPsiNorm_le_coe_iff zero_lt_two hX_meas (by exact_mod_cast hc₀_pos)).mpr hmod
  have hmem : MemOrliczPsi 2 X μ := ne_top_of_le_ne_top ENNReal.coe_ne_top hnorm_le_coe
  have hnorm_le : psiOrliczNorm 2 X μ ≤ c₀ := by
    rw [psiOrliczNorm_def]
    rw [← ENNReal.ofReal_coe_nnreal] at hnorm_le_coe
    exact ENNReal.toReal_le_of_le_ofReal hc₀_pos.le hnorm_le_coe
  have hc₀_sq : c₀ ^ 2 < 4 := by
    have hlog3_gt1 : 1 < Real.log 3 := by linarith [Real.log_three_gt_d9]
    dsimp only [c₀]; rw [div_pow, Real.sq_sqrt hlog3.le, div_lt_iff₀ hlog3]; linarith
  have hnorm_sq : (psiOrliczNorm 2 X μ) ^ 2 < 4 :=
    (pow_le_pow_left₀ (psiOrliczNorm_nonneg 2 X μ) hnorm_le 2).trans_lt hc₀_sq
  have hmean_ne : ∫ x : ℝ, X x ∂μ ≠ 0 := by
    rw [TauCeti.Probability.integral_rademacherMeasure]; dsimp only [X]; norm_num
  refine ⟨ℝ, inferInstance, inferInstance, μ, inferInstance, X, (1 / 8 : ℝ), hX_meas, hmem,
    hmean_ne, ?_⟩
  have hexp_lt :
      Real.exp ((1 / 8 : ℝ) ^ 2 * (psiOrliczNorm 2 X μ) ^ 2) < Real.exp (1 / 8 : ℝ) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hint_ge : Real.exp (1 / 8 : ℝ) ≤ ∫ x : ℝ, Real.exp ((1 / 8 : ℝ) * X x) ∂μ := by
    rw [TauCeti.Probability.integral_rademacherMeasure]
    dsimp only [X]
    have h1 : Real.exp (1 / 8 : ℝ) * Real.exp (-(1 / 8 : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    have h2 : Real.exp (1 / 8 : ℝ) * Real.exp (1 / 8 : ℝ) =
        Real.exp (1 / 8 * (1 + 1 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    have hcosh : 1 ≤ Real.cosh (1 / 8 : ℝ) := by
      rw [Real.cosh_eq]
      linarith [Real.add_one_le_exp (1 / 8 : ℝ), Real.add_one_le_exp (-(1 / 8 : ℝ))]
    have heq : (1 / 2 : ℝ) • Real.exp (1 / 8 * (-1 + 1)) +
        (1 / 2 : ℝ) • Real.exp (1 / 8 * (1 + 1)) =
        Real.exp (1 / 8 : ℝ) * Real.cosh (1 / 8 : ℝ) := by
      rw [Real.cosh_eq, smul_eq_mul, smul_eq_mul]
      linarith [show (1 / 8 : ℝ) * (-1 + 1) = 0 by ring, Real.exp_zero]
    rw [heq]; exact le_mul_of_one_le_right (Real.exp_pos _).le hcosh
  exact hexp_lt.trans_le hint_ge

end Witnesses

end ProbabilityTheory

end
