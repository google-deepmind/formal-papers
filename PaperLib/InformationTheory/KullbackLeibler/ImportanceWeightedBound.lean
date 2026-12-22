module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.StrongLaw

/-!
# Evidence Lower Bound and Multi-Sample Importance-Weighted Variational Bounds

Given a proposal probability measure $\mu$ on a measurable space $\Omega$ and an almost everywhere
strictly positive integrable importance weight $w : \Omega \to \mathbb{R}$, the normalizing constant
$Z = \int_\Omega w(\omega)\,d\mu(\omega)$ is strictly positive and $\log Z$ admits a monotone family
of multi-sample variational lower bounds indexed by the sample count $A \ge 1$ (Burda, Grosse, and
Salakhutdinov). Drawing $u = (u_0, \dots, u_{A-1}) \sim \mu^{\otimes A}$, the empirical importance
average $\bar{w}_A(u) = \frac{1}{A}\sum_{a=0}^{A-1} w(u_a)$ defines
$\mathcal{L}_A(\mu, w) = \int_{\Omega^A} \log \bar{w}_A(u)\,d\mu^{\otimes A}(u)$, reducing at
$A = 1$ to the single-sample evidence lower bound $\int_\Omega \log w(\omega)\,d\mu(\omega)$.

This module develops the theory of $\mathcal{L}_1$ and $\mathcal{L}_A$ on arbitrary measurable
spaces under standard Lean axioms, without boundedness or topological hypotheses on $\Omega$:
exact Kullback--Leibler variational gap identity and tightness characterization at $A = 1$,
integrability and Jensen upper bound for $A \ge 1$, leave-one-out monotonicity in $A$, strong-law
asymptotic consistency $\mathcal{L}_A(\mu, w) \to \log Z$ as $A \to \infty$, and strict-gap
non-vacuity witnesses on `Bool` under `uniformBoolMeasure`.

## Main declarations

* `InformationTheory.elboBound`, `InformationTheory.iwaeSampleAvg`, `InformationTheory.iwaeBound`,
  `InformationTheory.iwaeBound_zero`, `InformationTheory.iwaeBound_one`: single-sample and
  $A$-sample importance-weighted variational objectives and boundary evaluations.
* `InformationTheory.klDiv_withDensity_eq_ofReal`,
  `InformationTheory.elboBound_eq_log_integral_sub_klDiv`,
  `InformationTheory.elboBound_le_log_integral`, `InformationTheory.elboBound_eq_log_integral_iff`:
  single-sample KL gap identity, upper bound, and tightness characterization.
* `InformationTheory.integrable_iwaeSampleAvg`, `InformationTheory.integral_iwaeSampleAvg`,
  `InformationTheory.integrable_log_iwaeSampleAvg`, `InformationTheory.iwaeBound_le_log_integral`,
  `InformationTheory.iwaeBound_eq_log_integral_iff`: multi-sample integrability, upper bound, and
  tightness characterization.
* `InformationTheory.iwaeSampleAvg_eq_sum_succAbove_div`, `InformationTheory.iwaeBound_le_succ`,
  `InformationTheory.iwaeBound_mono`: leave-one-out identity and monotonicity in sample count.
* `InformationTheory.tendsto_iwaeBound_atTop`: convergence
  $\mathcal{L}_A(\mu, w) \to \log \int w\,d\mu$ as $A \to \infty$.
* `InformationTheory.elboBound_uniformBoolMeasure_three_one`,
  `InformationTheory.iwaeBound_two_uniformBoolMeasure_three_one`,
  `InformationTheory.iwaeBound_one_lt_two_uniformBoolMeasure`,
  `InformationTheory.iwaeBound_two_lt_log_integral_uniformBoolMeasure`: strict-gap witnesses on
  `Bool`.

## References

* Ari Pakman, Amin Nejatbakhsh, Dar Gilboa, Abdullah Makkeh, Luca Mazzucato, et al., *Estimating
  the Unique Information of Continuous Variables*, arXiv:2102.00218 (2021) (source licensed
  under CC BY 4.0).
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace InformationTheory

section Definitions

variable {Ω : Type*}

/-- Empirical importance weight average $\frac{1}{A}\sum_{a=0}^{A-1} w(u_a)$ over an $A$-tuple of
samples `u : Fin A → Ω`. -/
noncomputable def iwaeSampleAvg (w : Ω → ℝ) {A : ℕ} (u : Fin A → Ω) : ℝ :=
  (∑ a : Fin A, w (u a)) / (A : ℝ)

/-- Unapplied definitional unfolding of `iwaeSampleAvg`. -/
theorem iwaeSampleAvg_def (w : Ω → ℝ) (A : ℕ) :
    iwaeSampleAvg w (A := A) = fun u : Fin A → Ω ↦ (∑ a : Fin A, w (u a)) / (A : ℝ) := by rfl

/-- Pointwise application formula for `iwaeSampleAvg`. -/
@[simp, grind =]
theorem iwaeSampleAvg_apply (w : Ω → ℝ) {A : ℕ} (u : Fin A → Ω) :
    iwaeSampleAvg w u = (∑ a : Fin A, w (u a)) / (A : ℝ) := by rfl

variable [MeasurableSpace Ω]

/-- Single-sample evidence lower bound $\int_\Omega \log w(\omega)\,d\mu(\omega)$ associated with a
measure `μ` and an importance weight function `w : Ω → ℝ`. -/
noncomputable def elboBound (μ : Measure Ω) (w : Ω → ℝ) : ℝ :=
  ∫ ω, Real.log (w ω) ∂μ

/-- Definitional unfolding of `elboBound` as the Bochner integral of `ω ↦ Real.log (w ω)`. -/
theorem elboBound_def (μ : Measure Ω) (w : Ω → ℝ) :
    elboBound μ w = ∫ ω, Real.log (w ω) ∂μ := by rfl

/-- Multi-sample importance-weighted variational bound
$\int_{\Omega^A} \log\!\left(\frac{1}{A}\sum_{a=0}^{A-1} w(u_a)\right) d\mu^{\otimes A}(u)$. -/
noncomputable def iwaeBound (μ : Measure Ω) (w : Ω → ℝ) (A : ℕ) : ℝ :=
  ∫ u : Fin A → Ω, Real.log (iwaeSampleAvg w u) ∂(Measure.pi fun _ : Fin A ↦ μ)

/-- Definitional unfolding of `iwaeBound` as an integral over `Measure.pi (fun _ : Fin A ↦ μ)`. -/
theorem iwaeBound_def (μ : Measure Ω) (w : Ω → ℝ) (A : ℕ) :
    iwaeBound μ w A =
      ∫ u : Fin A → Ω, Real.log (iwaeSampleAvg w u) ∂(Measure.pi fun _ : Fin A ↦ μ) := by rfl

/-- At `A = 0`, the empty sample average vanishes and `iwaeBound μ w 0 = 0`. -/
@[simp, grind =]
theorem iwaeBound_zero (μ : Measure Ω) (w : Ω → ℝ) : iwaeBound μ w 0 = 0 := by
  simp [iwaeBound_def]

/-- At `A = 1`, the multi-sample importance-weighted bound coincides with `elboBound μ w`. -/
@[simp, grind =]
theorem iwaeBound_one (μ : Measure Ω) (w : Ω → ℝ) :
    iwaeBound μ w 1 = elboBound μ w := by
  rw [iwaeBound_def, elboBound_def]
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ Ω)
  have hmp := measurePreserving_piUnique (fun _ : Fin 1 ↦ μ)
  have heq : (fun u : Fin 1 → Ω ↦ Real.log (iwaeSampleAvg w u)) = fun u ↦ Real.log (w (e u)) := by
    ext u; simp [e, MeasurableEquiv.piUnique_apply]
  rw [heq]
  exact hmp.integral_comp e.measurableEmbedding fun ω ↦ Real.log (w ω)

end Definitions

section SingleSampleKLGap

private lemma integral_comp_of_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → ℝ}
    (hf : MeasurePreserving f μ ν) (hg : Integrable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  have hg' : AEStronglyMeasurable g (μ.map f) := by rw [hf.map_eq]; exact hg.1
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hg']

private lemma integral_pos_of_ae_pos {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {g : α → ℝ} (hg_pos : ∀ᵐ y ∂ν, 0 < g y) (hg_int : Integrable g ν) :
    0 < ∫ y, g y ∂ν := by
  rw [integral_pos_iff_support_of_nonneg_ae (hg_pos.mono fun _ h ↦ h.le) hg_int]
  have hfull : (0 : ℝ≥0∞) < ν {y | 0 < g y} := by
    rw [measure_congr (ae_eq_univ.mpr hg_pos), measure_univ]; norm_num
  have hsub : {y | 0 < g y} ⊆ Function.support g := fun _ hy ↦ ne_of_gt hy
  exact hfull.trans_le (measure_mono hsub)

private lemma integral_log_le_log_integral_of_ae_pos {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {g : α → ℝ} (hg_pos : ∀ᵐ y ∂ν, 0 < g y)
    (hg_int : Integrable g ν) (hlog_int : Integrable (fun y ↦ Real.log (g y)) ν) :
    ∫ y, Real.log (g y) ∂ν ≤ Real.log (∫ y, g y ∂ν) := by
  set Z := ∫ y, g y ∂ν
  have hZ : 0 < Z := integral_pos_of_ae_pos hg_pos hg_int
  have hae : ∀ᵐ y ∂ν, Real.log (g y) - Real.log Z ≤ g y / Z - 1 :=
    hg_pos.mono fun y hy ↦ by
      rw [← Real.log_div hy.ne' hZ.ne']; exact Real.log_le_sub_one_of_pos (div_pos hy hZ)
  have hint := integral_mono_ae (hlog_int.sub (integrable_const (Real.log Z)))
    ((hg_int.div_const Z).sub (integrable_const 1)) hae
  rw [integral_sub' hlog_int (integrable_const _),
    integral_sub' (hg_int.div_const Z) (integrable_const 1), integral_div] at hint
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, Z, div_self hZ.ne',
    sub_self] at hint
  linarith

private lemma integral_log_eq_log_integral_iff_of_ae_pos {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {g : α → ℝ} (hg_pos : ∀ᵐ y ∂ν, 0 < g y)
    (hg_int : Integrable g ν) (hlog_int : Integrable (fun y ↦ Real.log (g y)) ν) :
    ∫ y, Real.log (g y) ∂ν = Real.log (∫ y, g y ∂ν) ↔ g =ᵐ[ν] fun _ ↦ ∫ y', g y' ∂ν := by
  set Z := ∫ y', g y' ∂ν
  have hZ : 0 < Z := integral_pos_of_ae_pos hg_pos hg_int
  refine ⟨fun heq ↦ ?_, fun hconst ↦ ?_⟩
  · let d : α → ℝ :=
      ((fun y ↦ g y / Z) - fun _ ↦ 1) - ((fun y ↦ Real.log (g y)) - fun _ ↦ Real.log Z)
    have hd_nonneg : 0 ≤ᵐ[ν] d := hg_pos.mono fun y hy ↦ by
      simp only [Pi.zero_apply, Pi.sub_apply, d, sub_nonneg, ← Real.log_div hy.ne' hZ.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hy hZ)
    have hd_int : Integrable d ν :=
      ((hg_int.div_const Z).sub (integrable_const 1)).sub
        (hlog_int.sub (integrable_const (Real.log Z)))
    have hd_zero : ∫ y, d y ∂ν = 0 := by
      dsimp only [d]
      rw [integral_sub' ((hg_int.div_const Z).sub (integrable_const 1))
        (hlog_int.sub (integrable_const (Real.log Z))),
        integral_sub' (hg_int.div_const Z) (integrable_const 1),
        integral_sub' hlog_int (integrable_const (Real.log Z)), integral_div]
      simp [Z, hZ.ne', heq]
    filter_upwards [hg_pos, (integral_eq_zero_iff_of_nonneg_ae hd_nonneg hd_int).mp hd_zero]
      with y hy hdy
    have hlog_eq : Real.log (g y / Z) = g y / Z - 1 := by
      rw [Real.log_div hy.ne' hZ.ne']; simp only [d, Pi.sub_apply, Pi.zero_apply] at hdy; linarith
    by_contra hne
    exact (Real.log_lt_sub_one_of_pos (div_pos hy hZ)
      (fun h1 ↦ hne ((div_eq_one_iff_eq hZ.ne').mp h1))).ne hlog_eq
  · rw [integral_congr_ae (hconst.mono fun _ hy ↦ congrArg Real.log hy), integral_const]; simp [Z]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w : Ω → ℝ}

private lemma tilted_log_eq_withDensity (hw_pos : ∀ᵐ ω ∂μ, 0 < w ω) :
    μ.tilted (fun ω ↦ Real.log (w ω)) =
      μ.withDensity (fun ω ↦ ENNReal.ofReal (w ω / ∫ ω', w ω' ∂μ)) := by
  have hexp : (fun ω ↦ Real.exp (Real.log (w ω))) =ᵐ[μ] w := hw_pos.mono fun _ ↦ Real.exp_log
  rw [Measure.tilted, integral_congr_ae hexp]
  exact withDensity_congr_ae (hexp.mono fun _ hω ↦ by dsimp only at hω ⊢; rw [hω])

variable [IsProbabilityMeasure μ]

/-- **Single-sample variational lower bound**: for a probability measure `μ` and an almost
everywhere positive weight `w` with `w` and `Real.log ∘ w` integrable,
`elboBound μ w ≤ Real.log (∫ ω, w ω ∂μ)`. -/
theorem elboBound_le_log_integral (hw_pos : ∀ᵐ ω ∂μ, 0 < w ω) (hw_int : Integrable w μ)
    (hlog_int : Integrable (fun ω ↦ Real.log (w ω)) μ) :
    elboBound μ w ≤ Real.log (∫ ω, w ω ∂μ) := by
  rw [elboBound_def]; exact integral_log_le_log_integral_of_ae_pos hw_pos hw_int hlog_int

/-- **Exact KL divergence formula for the normalized importance density**: the Kullback--Leibler
divergence from `μ` to `μ.withDensity (fun ω ↦ ENNReal.ofReal (w ω / ∫ ω', w ω' ∂μ))` equals
`ENNReal.ofReal (Real.log (∫ ω, w ω ∂μ) - elboBound μ w)`. -/
theorem klDiv_withDensity_eq_ofReal (hw_pos : ∀ᵐ ω ∂μ, 0 < w ω) (hw_int : Integrable w μ)
    (hlog_int : Integrable (fun ω ↦ Real.log (w ω)) μ) :
    klDiv μ (μ.withDensity fun ω ↦ ENNReal.ofReal (w ω / ∫ ω', w ω' ∂μ)) =
      ENNReal.ofReal (Real.log (∫ ω, w ω ∂μ) - elboBound μ w) := by
  set f : Ω → ℝ := fun ω ↦ Real.log (w ω)
  have hexp_ae : (fun ω ↦ Real.exp (f ω)) =ᵐ[μ] w := hw_pos.mono fun _ ↦ Real.exp_log
  have hexp_int : Integrable (fun ω ↦ Real.exp (f ω)) μ := hw_int.congr hexp_ae.symm
  have hprob_ν : IsProbabilityMeasure (μ.tilted f) := isProbabilityMeasure_tilted hexp_int
  have hac : μ ≪ μ.tilted f := by
    rw [Measure.tilted]
    refine withDensity_absolutelyContinuous' (hexp_int.1.aemeasurable.div_const _).ennreal_ofReal ?_
    exact Filter.Eventually.of_forall fun _ ↦
      (ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) (integral_exp_pos hexp_int))).ne'
  have hself_int : Integrable (llr μ μ) μ :=
    (integrable_congr (llr_self μ)).mpr (integrable_zero _ _ μ)
  have hllr_int := integrable_llr_tilted_right .rfl hlog_int hself_int hexp_int
  rw [← tilted_log_eq_withDensity hw_pos, klDiv_of_ac_of_integrable hac hllr_int]
  have h_int_llr : ∫ ω, llr μ (μ.tilted f) ω ∂μ = Real.log (∫ ω, w ω ∂μ) - elboBound μ w := by
    rw [integral_llr_tilted_right .rfl hlog_int hexp_int hself_int,
      integral_congr_ae (llr_self μ), integral_congr_ae hexp_ae, elboBound_def]
    simp; ring
  simp [h_int_llr]

/-- **Single-sample KL variational gap identity**: the evidence lower bound equals the
log-normalizing constant minus the real-valued Kullback--Leibler divergence from `μ` to the
normalized target `μ.withDensity (fun ω ↦ ENNReal.ofReal (w ω / ∫ ω', w ω' ∂μ))`. -/
theorem elboBound_eq_log_integral_sub_klDiv (hw_pos : ∀ᵐ ω ∂μ, 0 < w ω)
    (hw_int : Integrable w μ) (hlog_int : Integrable (fun ω ↦ Real.log (w ω)) μ) :
    elboBound μ w =
      Real.log (∫ ω, w ω ∂μ) -
        (klDiv μ (μ.withDensity fun ω ↦ ENNReal.ofReal (w ω / ∫ ω', w ω' ∂μ))).toReal := by
  rw [klDiv_withDensity_eq_ofReal hw_pos hw_int hlog_int,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (elboBound_le_log_integral hw_pos hw_int hlog_int))]
  ring

/-- **Equality characterization for the single-sample variational bound**: `elboBound μ w` equals
`Real.log (∫ ω, w ω ∂μ)` if and only if `w` is `μ`-a.e. constant equal to `∫ ω', w ω' ∂μ`. -/
theorem elboBound_eq_log_integral_iff (hw_pos : ∀ᵐ ω ∂μ, 0 < w ω) (hw_int : Integrable w μ)
    (hlog_int : Integrable (fun ω ↦ Real.log (w ω)) μ) :
    elboBound μ w = Real.log (∫ ω, w ω ∂μ) ↔ w =ᵐ[μ] fun _ ↦ ∫ ω', w ω' ∂μ := by
  rw [elboBound_def]; exact integral_log_eq_log_integral_iff_of_ae_pos hw_pos hw_int hlog_int

end SingleSampleKLGap

section MultiSampleUpperBound

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {w : Ω → ℝ} {A : ℕ}

private lemma ae_all_pos_pi (hw_pos : ∀ᵐ ω ∂μ, 0 < w ω) :
    ∀ᵐ u ∂(Measure.pi fun _ : Fin A ↦ μ), ∀ a : Fin A, 0 < w (u a) :=
  ae_all_iff.mpr fun a ↦
    (measurePreserving_eval (fun _ : Fin A ↦ μ) a).quasiMeasurePreserving.ae hw_pos

private lemma ae_iwaeSampleAvg_pos (hA : 0 < A) (hw_pos : ∀ᵐ ω ∂μ, 0 < w ω) :
    ∀ᵐ u ∂(Measure.pi fun _ : Fin A ↦ μ), 0 < iwaeSampleAvg w u := by
  have : Nonempty (Fin A) := Fin.pos_iff_nonempty.mp hA
  filter_upwards [ae_all_pos_pi hw_pos] with u hu
  exact div_pos (Finset.sum_pos (fun a _ ↦ hu a) Finset.univ_nonempty) (Nat.cast_pos.mpr hA)

private lemma concave_log_avg_fin {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, 0 < x i) :
    (∑ i : Fin n, Real.log (x i)) / (n : ℝ) ≤ Real.log ((∑ i : Fin n, x i) / (n : ℝ)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set m := (∑ i : Fin n, x i) / (n : ℝ)
  have hm_pos : 0 < m := div_pos (Finset.sum_pos (fun i _ ↦ hx i) Finset.univ_nonempty) hn_pos
  have hsum : ∑ i : Fin n, (Real.log (x i) - Real.log m) ≤ ∑ i : Fin n, (x i / m - 1) :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [← Real.log_div (hx i).ne' hm_pos.ne']
      exact Real.log_le_sub_one_of_pos (div_pos (hx i) hm_pos)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.sum_div] at hsum
  have hsum_m : (∑ i : Fin n, x i) / m = (n : ℝ) := by
    rw [(div_mul_cancel₀ (∑ i : Fin n, x i) hn_pos.ne').symm, mul_div_cancel_left₀ _ hm_pos.ne']
  rw [hsum_m, sub_self, sub_nonpos, mul_comm (n : ℝ) (Real.log m)] at hsum
  exact (div_le_iff₀ hn_pos).mpr hsum

/-- The empirical $A$-sample importance weight average `iwaeSampleAvg w` is integrable under
`Measure.pi (fun _ : Fin A ↦ μ)` whenever `w` is integrable under `μ`. -/
theorem integrable_iwaeSampleAvg (hw_int : Integrable w μ) :
    Integrable (iwaeSampleAvg w (A := A)) (Measure.pi fun _ : Fin A ↦ μ) := by
  rw [iwaeSampleAvg_def]
  exact (integrable_finsetSum Finset.univ fun a _ ↦
    (measurePreserving_eval (fun _ : Fin A ↦ μ) a).integrable_comp_of_integrable hw_int).div_const _

/-- For `0 < A`, the expectation of `iwaeSampleAvg w` under `Measure.pi (fun _ : Fin A ↦ μ)` equals
`∫ ω, w ω ∂μ`. -/
theorem integral_iwaeSampleAvg (hA : 0 < A) (hw_int : Integrable w μ) :
    ∫ u : Fin A → Ω, iwaeSampleAvg w u ∂(Measure.pi fun _ : Fin A ↦ μ) = ∫ ω, w ω ∂μ := by
  have hA_ne : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
  simp_rw [iwaeSampleAvg_apply, integral_div]
  rw [integral_finsetSum Finset.univ (f := fun a (u : Fin A → Ω) ↦ w (u a)) fun a _ ↦
    (measurePreserving_eval (fun _ : Fin A ↦ μ) a).integrable_comp_of_integrable hw_int]
  have hcoord : ∀ a : Fin A,
      ∫ u : Fin A → Ω, w (u a) ∂(Measure.pi fun _ : Fin A ↦ μ) = ∫ ω, w ω ∂μ := fun a ↦
    integral_comp_of_measurePreserving (measurePreserving_eval (fun _ : Fin A ↦ μ) a) hw_int
  simp [hcoord, hA_ne]

/-- **Integrability of the multi-sample log-average**: for `0 < A`, if `0 < w` `μ`-a.e. and both
`w` and `Real.log ∘ w` are integrable under `μ`, then `u ↦ Real.log (iwaeSampleAvg w u)` is
integrable under `Measure.pi (fun _ : Fin A ↦ μ)` without boundedness assumptions on `w`. -/
theorem integrable_log_iwaeSampleAvg (hA : 0 < A) (hw_pos : ∀ᵐ ω ∂μ, 0 < w ω)
    (hw_int : Integrable w μ) (hlog_int : Integrable (fun ω ↦ Real.log (w ω)) μ) :
    Integrable (fun u : Fin A → Ω ↦ Real.log (iwaeSampleAvg w u))
      (Measure.pi fun _ : Fin A ↦ μ) := by
  let μA := Measure.pi fun _ : Fin A ↦ μ
  have h_avg_int : Integrable (iwaeSampleAvg w (A := A)) μA := integrable_iwaeSampleAvg hw_int
  let L : (Fin A → Ω) → ℝ := fun u ↦ (∑ a : Fin A, Real.log (w (u a))) / (A : ℝ)
  let U : (Fin A → Ω) → ℝ := fun u ↦ iwaeSampleAvg w u - 1
  have hL_int : Integrable L μA :=
    (integrable_finsetSum Finset.univ fun a _ ↦
      (measurePreserving_eval (fun _ : Fin A ↦ μ) a).integrable_comp_of_integrable
        hlog_int).div_const (A : ℝ)
  have hU_int : Integrable U μA := h_avg_int.sub (integrable_const 1)
  refine (hL_int.norm.add hU_int.norm).mono'
    (Real.measurable_log.comp_aemeasurable h_avg_int.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [ae_all_pos_pi hw_pos, ae_iwaeSampleAvg_pos hA hw_pos] with u hu havg_pos
  have hlow : L u ≤ Real.log (iwaeSampleAvg w u) := concave_log_avg_fin hA hu
  have hhigh : Real.log (iwaeSampleAvg w u) ≤ U u := Real.log_le_sub_one_of_pos havg_pos
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le (L u), abs_nonneg (U u)],
    by linarith [le_abs_self (U u), abs_nonneg (L u)]⟩

/-- **Multi-sample variational upper bound**: for every `0 < A`,
`iwaeBound μ w A ≤ Real.log (∫ ω, w ω ∂μ)`. -/
theorem iwaeBound_le_log_integral (hA : 0 < A) (hw_pos : ∀ᵐ ω ∂μ, 0 < w ω)
    (hw_int : Integrable w μ) (hlog_int : Integrable (fun ω ↦ Real.log (w ω)) μ) :
    iwaeBound μ w A ≤ Real.log (∫ ω, w ω ∂μ) := by
  rw [iwaeBound_def, ← integral_iwaeSampleAvg hA hw_int]
  exact integral_log_le_log_integral_of_ae_pos
    (ae_iwaeSampleAvg_pos hA hw_pos) (integrable_iwaeSampleAvg hw_int)
    (integrable_log_iwaeSampleAvg hA hw_pos hw_int hlog_int)

/-- **Equality characterization for the multi-sample variational bound**: for `0 < A`,
`iwaeBound μ w A = Real.log (∫ ω, w ω ∂μ)` holds if and only if `iwaeSampleAvg w` is almost
everywhere constant equal to `∫ ω, w ω ∂μ` under $\mu^{\otimes A}$. -/
theorem iwaeBound_eq_log_integral_iff (hA : 0 < A) (hw_pos : ∀ᵐ ω ∂μ, 0 < w ω)
    (hw_int : Integrable w μ) (hlog_int : Integrable (fun ω ↦ Real.log (w ω)) μ) :
    iwaeBound μ w A = Real.log (∫ ω, w ω ∂μ) ↔
      iwaeSampleAvg w (A := A) =ᵐ[Measure.pi fun _ : Fin A ↦ μ] fun _ ↦ ∫ ω, w ω ∂μ := by
  rw [iwaeBound_def, ← integral_iwaeSampleAvg hA hw_int]
  exact integral_log_eq_log_integral_iff_of_ae_pos
    (ae_iwaeSampleAvg_pos hA hw_pos) (integrable_iwaeSampleAvg hw_int)
    (integrable_log_iwaeSampleAvg hA hw_pos hw_int hlog_int)

end MultiSampleUpperBound

section SampleMonotonicity

variable {Ω : Type*} {w : Ω → ℝ}

/-- **Leave-one-out algebraic identity**: for `0 < A` and `u : Fin (A + 1) → Ω`, `iwaeSampleAvg w u`
equals the uniform average over `i : Fin (A + 1)` of `iwaeSampleAvg w (u ∘ i.succAbove)`. -/
theorem iwaeSampleAvg_eq_sum_succAbove_div {A : ℕ} (hA : 0 < A) (u : Fin (A + 1) → Ω) :
    iwaeSampleAvg w u =
      (∑ i : Fin (A + 1), iwaeSampleAvg w (u ∘ i.succAbove)) / (A + 1 : ℝ) := by
  have hA_ne : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
  have hsum : ∑ i : Fin (A + 1), ∑ j : Fin A, w (u (i.succAbove j)) =
      (A : ℝ) * ∑ k : Fin (A + 1), w (u k) := by
    have hstep : ∀ i : Fin (A + 1),
        ∑ j : Fin A, w (u (i.succAbove j)) = (∑ k : Fin (A + 1), w (u k)) - w (u i) := fun i ↦ by
      linarith [Fin.sum_univ_succAbove (fun k : Fin (A + 1) ↦ w (u k)) i]
    simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  simp only [iwaeSampleAvg_apply, Function.comp_apply, ← Finset.sum_div, hsum, Nat.cast_add,
    Nat.cast_one, mul_div_cancel_left₀ _ hA_ne]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma measurePreserving_comp_succAbove {A : ℕ} (i : Fin (A + 1)) :
    MeasurePreserving (fun u : Fin (A + 1) → Ω ↦ u ∘ i.succAbove)
      (Measure.pi fun _ : Fin (A + 1) ↦ μ) (Measure.pi fun _ : Fin A ↦ μ) where
  measurable := Measurable.of_eval fun j ↦ measurable_pi_apply (i.succAbove j)
  map_eq := by
    have hfun : (fun u : Fin (A + 1) → Ω ↦ u ∘ i.succAbove) = i.removeNth := by ext u j; rfl
    rw [hfun]; exact map_removeNth_pi (fun _ : Fin (A + 1) ↦ μ) i

/-- **One-step monotonicity of the importance-weighted bound**: for every `0 < A`,
`iwaeBound μ w A ≤ iwaeBound μ w (A + 1)`. -/
theorem iwaeBound_le_succ {A : ℕ} (hA : 0 < A) (hw_pos : ∀ᵐ ω ∂μ, 0 < w ω)
    (hw_int : Integrable w μ) (hlog_int : Integrable (fun ω ↦ Real.log (w ω)) μ) :
    iwaeBound μ w A ≤ iwaeBound μ w (A + 1) := by
  let μA := Measure.pi fun _ : Fin A ↦ μ
  let μSucc := Measure.pi fun _ : Fin (A + 1) ↦ μ
  have hpos_succ : 0 < A + 1 := Nat.succ_pos A
  have hlogA_int := integrable_log_iwaeSampleAvg hA hw_pos hw_int hlog_int
  have hlogSucc_int := integrable_log_iwaeSampleAvg hpos_succ hw_pos hw_int hlog_int
  have hterm_int : ∀ i : Fin (A + 1),
      Integrable (fun u : Fin (A + 1) → Ω ↦ Real.log (iwaeSampleAvg w (u ∘ i.succAbove))) μSucc :=
    fun i ↦ (measurePreserving_comp_succAbove (μ := μ) i).integrable_comp_of_integrable hlogA_int
  have hterm_eq : ∀ i : Fin (A + 1),
      ∫ u : Fin (A + 1) → Ω, Real.log (iwaeSampleAvg w (u ∘ i.succAbove)) ∂μSucc =
        iwaeBound μ w A := fun i ↦ by
    rw [iwaeBound_def]
    exact integral_comp_of_measurePreserving (measurePreserving_comp_succAbove (μ := μ) i) hlogA_int
  have h_ae_le : ∀ᵐ u ∂μSucc,
      (∑ i : Fin (A + 1), Real.log (iwaeSampleAvg w (u ∘ i.succAbove))) / (A + 1 : ℝ) ≤
        Real.log (iwaeSampleAvg w u) := by
    have : Nonempty (Fin A) := Fin.pos_iff_nonempty.mp hA
    filter_upwards [ae_all_pos_pi (A := A + 1) hw_pos] with u hu
    have hsub_pos : ∀ i : Fin (A + 1), 0 < iwaeSampleAvg w (u ∘ i.succAbove) := fun i ↦
      div_pos (Finset.sum_pos (fun j _ ↦ hu (i.succAbove j)) Finset.univ_nonempty)
        (Nat.cast_pos.mpr hA)
    rw [iwaeSampleAvg_eq_sum_succAbove_div hA u]
    simpa only [Nat.cast_add, Nat.cast_one] using concave_log_avg_fin hpos_succ hsub_pos
  have hint_le := integral_mono_ae
    ((integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i).div_const (A + 1 : ℝ))
    hlogSucc_int h_ae_le
  have hlhs : ∫ u : Fin (A + 1) → Ω,
      (∑ i : Fin (A + 1), Real.log (iwaeSampleAvg w (u ∘ i.succAbove))) / (A + 1 : ℝ) ∂μSucc =
        iwaeBound μ w A := by
    rw [integral_div, integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
    simp only [hterm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    exact mul_div_cancel_left₀ _ (by positivity)
  rwa [hlhs, ← iwaeBound_def] at hint_le

/-- **Monotonicity of the importance-weighted bound**: for all `1 ≤ A ≤ B`,
`iwaeBound μ w A ≤ iwaeBound μ w B`. -/
theorem iwaeBound_mono {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) (hw_pos : ∀ᵐ ω ∂μ, 0 < w ω)
    (hw_int : Integrable w μ) (hlog_int : Integrable (fun ω ↦ Real.log (w ω)) μ) :
    iwaeBound μ w A ≤ iwaeBound μ w B := by
  induction B, hAB using Nat.le_induction with
  | base => exact le_rfl
  | succ k hAk ih =>
    exact ih.trans (iwaeBound_le_succ
      (lt_of_lt_of_le Nat.zero_lt_one (hA.trans hAk)) hw_pos hw_int hlog_int)

end SampleMonotonicity

section AsymptoticConsistency

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {w : Ω → ℝ}

private abbrev prefixProj (A : ℕ) (ω : ℕ → Ω) : Fin A → Ω := fun a ↦ ω a.val

private lemma measurePreserving_prefixProj (A : ℕ) :
    MeasurePreserving (prefixProj (Ω := Ω) A)
      (Measure.infinitePi fun _ : ℕ ↦ μ) (Measure.pi fun _ : Fin A ↦ μ) := by
  have hm : Measurable (prefixProj (Ω := Ω) A) :=
    Measurable.of_eval fun a : Fin A ↦ measurable_pi_apply a.val
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hm (.univ_pi hs)]
  let t : ℕ → Set Ω := fun i ↦ if h : i < A then s ⟨i, h⟩ else Set.univ
  have hpre : prefixProj A ⁻¹' Set.univ.pi s = Set.pi (Finset.range A) t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Finset.mem_coe,
      Finset.mem_range, prefixProj, t]
    exact ⟨fun h i hi ↦ by simp [hi, h ⟨i, hi⟩], fun h a ↦ by simpa [a.isLt] using h a.val a.isLt⟩
  have ht_meas : ∀ i ∈ Finset.range A, MeasurableSet (t i) := fun i hi ↦ by
    simp [t, Finset.mem_range.mp hi, hs]
  rw [hpre, Measure.infinitePi_pi (μ := fun _ : ℕ ↦ μ) ht_meas,
    ← Fin.prod_univ_eq_prod_range (fun i ↦ μ (t i)) A]
  exact Finset.prod_congr rfl fun a _ ↦ by simp [t, a.isLt]

private noncomputable def prefixJensenGap (w : Ω → ℝ) (k : ℕ) (ω : ℕ → Ω) : ℝ :=
  Real.log ((∑ i ∈ Finset.range (k + 1), w (ω i)) / (k + 1 : ℝ)) -
    (∑ i ∈ Finset.range (k + 1), Real.log (w (ω i))) / (k + 1 : ℝ)

private lemma prefixJensenGap_integrable_and_integral (hw_pos : ∀ᵐ ω ∂μ, 0 < w ω)
    (hw_int : Integrable w μ) (hlog_int : Integrable (fun ω ↦ Real.log (w ω)) μ) (k : ℕ) :
    Integrable (prefixJensenGap w k) (Measure.infinitePi fun _ : ℕ ↦ μ) ∧
      (0 ≤ᵐ[Measure.infinitePi fun _ : ℕ ↦ μ] prefixJensenGap w k) ∧
      ∫ ω, prefixJensenGap w k ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ) =
        iwaeBound μ w (k + 1) - elboBound μ w := by
  let P : Measure (ℕ → Ω) := Measure.infinitePi fun _ : ℕ ↦ μ
  have hpos_k : 0 < k + 1 := Nat.succ_pos k
  have hlog_k := integrable_log_iwaeSampleAvg hpos_k hw_pos hw_int hlog_int
  have h1 : Integrable (fun ω : ℕ → Ω ↦ Real.log (iwaeSampleAvg w (prefixProj (k + 1) ω))) P :=
    (measurePreserving_prefixProj (μ := μ) (k + 1)).integrable_comp_of_integrable hlog_k
  have h2 : ∀ i : ℕ, Integrable (fun ω : ℕ → Ω ↦ Real.log (w (ω i))) P := fun i ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i).integrable_comp_of_integrable hlog_int
  have heq : ∀ ω : ℕ → Ω,
      Real.log ((∑ i ∈ Finset.range (k + 1), w (ω i)) / (k + 1 : ℝ)) =
        Real.log (iwaeSampleAvg w (prefixProj (k + 1) ω)) := fun ω ↦ by
    rw [iwaeSampleAvg_apply, Fin.sum_univ_eq_sum_range (fun i ↦ w (ω i)) (k + 1),
      Nat.cast_add, Nat.cast_one]
  have hgap_eq : prefixJensenGap w k = fun ω ↦
      Real.log (iwaeSampleAvg w (prefixProj (k + 1) ω)) -
        (∑ i ∈ Finset.range (k + 1), Real.log (w (ω i))) / (k + 1 : ℝ) :=
    funext fun ω ↦ by rw [prefixJensenGap, heq]
  refine ⟨?_, ?_, ?_⟩
  · rw [hgap_eq]
    exact h1.sub ((integrable_finsetSum _ fun i _ ↦ h2 i).div_const _)
  · have h_all_pos : ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < w (ω n) :=
      ae_all_iff.mpr fun n ↦
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) n).quasiMeasurePreserving.ae hw_pos
    filter_upwards [h_all_pos] with ω hω
    have hsw := (Fin.sum_univ_eq_sum_range (fun i ↦ w (ω i)) (k + 1)).symm
    have hsl := (Fin.sum_univ_eq_sum_range (fun i ↦ Real.log (w (ω i))) (k + 1)).symm
    simp only [Pi.zero_apply, prefixJensenGap, hsw, hsl, sub_nonneg]
    simpa only [Nat.cast_add, Nat.cast_one] using
      concave_log_avg_fin hpos_k (fun a : Fin (k + 1) ↦ hω a.val)
  · simp_rw [congrFun hgap_eq]
    rw [integral_sub h1 ((integrable_finsetSum _ fun i _ ↦ h2 i).div_const _),
      integral_comp_of_measurePreserving (measurePreserving_prefixProj (μ := μ) (k + 1)) hlog_k,
      ← iwaeBound_def, integral_div,
      integral_finsetSum _ (f := fun i (ω : ℕ → Ω) ↦ Real.log (w (ω i))) fun i _ ↦ h2 i]
    have hcoord : ∀ i : ℕ, ∫ ω : ℕ → Ω, Real.log (w (ω i)) ∂P = elboBound μ w := fun i ↦ by
      rw [elboBound_def]
      exact integral_comp_of_measurePreserving
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i) hlog_int
    simp only [hcoord, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one, mul_div_cancel_left₀ _ (by positivity : (k + 1 : ℝ) ≠ 0)]

/-- **Asymptotic consistency of the importance-weighted bound**: as `A → ∞`, `iwaeBound μ w A`
converges to `Real.log (∫ ω, w ω ∂μ)`. -/
theorem tendsto_iwaeBound_atTop (hw_pos : ∀ᵐ ω ∂μ, 0 < w ω) (hw_int : Integrable w μ)
    (hlog_int : Integrable (fun ω ↦ Real.log (w ω)) μ) :
    Tendsto (iwaeBound μ w) atTop (𝓝 (Real.log (∫ ω, w ω ∂μ))) := by
  let P : Measure (ℕ → Ω) := Measure.infinitePi fun _ : ℕ ↦ μ
  have hZ_pos : 0 < ∫ ω, w ω ∂μ := integral_pos_of_ae_pos hw_pos hw_int
  have hmono : Monotone fun k : ℕ ↦ iwaeBound μ w (k + 1) := fun _ _ hij ↦
    iwaeBound_mono (by omega) (by omega) hw_pos hw_int hlog_int
  have hbdd : BddAbove (Set.range fun k : ℕ ↦ iwaeBound μ w (k + 1)) :=
    ⟨Real.log (∫ ω, w ω ∂μ), by
      rintro _ ⟨k, rfl⟩; exact iwaeBound_le_log_integral (Nat.succ_pos k) hw_pos hw_int hlog_int⟩
  set L := ⨆ k : ℕ, iwaeBound μ w (k + 1)
  have htend_L : Tendsto (fun k : ℕ ↦ iwaeBound μ w (k + 1)) atTop (𝓝 L) :=
    tendsto_atTop_ciSup hmono hbdd
  have hL_le : L ≤ Real.log (∫ ω, w ω ∂μ) :=
    ciSup_le fun k ↦ iwaeBound_le_log_integral (Nat.succ_pos k) hw_pos hw_int hlog_int
  have hprops := prefixJensenGap_integrable_and_integral hw_pos hw_int hlog_int
  have hY_tendsto : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ ENNReal.ofReal (prefixJensenGap w k ω)) atTop
      (𝓝 (ENNReal.ofReal (Real.log (∫ x, w x ∂μ) - elboBound μ w))) := by
    filter_upwards [TauCeti.Probability.strong_law_ae_infinitePi μ hw_int,
      TauCeti.Probability.strong_law_ae_infinitePi μ hlog_int] with ω hω_w hω_log
    have hw_s : Tendsto (fun k : ℕ ↦ (∑ i ∈ Finset.range (k + 1), w (ω i)) / (k + 1 : ℝ))
        atTop (𝓝 (∫ x, w x ∂μ)) := by
      simpa only [Function.comp_def, smul_eq_mul, div_eq_inv_mul, Nat.cast_add, Nat.cast_one]
        using hω_w.comp (tendsto_add_atTop_nat 1)
    have hl_s : Tendsto (fun k : ℕ ↦ (∑ i ∈ Finset.range (k + 1), Real.log (w (ω i))) / (k + 1 : ℝ))
        atTop (𝓝 (elboBound μ w)) := by
      rw [elboBound_def]
      simpa only [Function.comp_def, smul_eq_mul, div_eq_inv_mul, Nat.cast_add, Nat.cast_one]
        using hω_log.comp (tendsto_add_atTop_nat 1)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((Real.continuousAt_log hZ_pos.ne').tendsto.comp hw_s).sub hl_s)
  have hfatou := lintegral_liminf_le' (u := atTop)
    (f := fun k ω ↦ ENNReal.ofReal (prefixJensenGap w k ω))
    (fun k ↦ (hprops k).1.1.aemeasurable.ennreal_ofReal)
  have hlhs : ∫⁻ ω, liminf (fun k : ℕ ↦ ENNReal.ofReal (prefixJensenGap w k ω)) atTop ∂P =
      ENNReal.ofReal (Real.log (∫ x, w x ∂μ) - elboBound μ w) := by
    rw [lintegral_congr_ae (hY_tendsto.mono fun _ h ↦ h.liminf_eq), lintegral_const,
      measure_univ, mul_one]
  have hrhs : liminf (fun k : ℕ ↦ ∫⁻ ω, ENNReal.ofReal (prefixJensenGap w k ω) ∂P) atTop =
      ENNReal.ofReal (L - elboBound μ w) := by
    have hlin : (fun k : ℕ ↦ ∫⁻ ω, ENNReal.ofReal (prefixJensenGap w k ω) ∂P) =
        fun k : ℕ ↦ ENNReal.ofReal (iwaeBound μ w (k + 1) - elboBound μ w) := by
      ext k; rw [← ofReal_integral_eq_lintegral_ofReal (hprops k).1 (hprops k).2.1, (hprops k).2.2]
    rw [hlin]
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (htend_L.sub tendsto_const_nhds)).liminf_eq
  rw [hlhs, hrhs] at hfatou
  have h1_le_L : elboBound μ w ≤ L := by rw [← iwaeBound_one μ w]; exact le_ciSup hbdd (0 : ℕ)
  have hreal_le := (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hfatou
  have hL_eq : L = Real.log (∫ ω, w ω ∂μ) := by linarith
  rw [hL_eq] at htend_L
  exact (tendsto_add_atTop_iff_nat 1).mp htend_L

end AsymptoticConsistency

section StrictGapWitness

private lemma integral_uniformBoolMeasure (g : Bool → ℝ) :
    ∫ b, g b ∂uniformBoolMeasure = (g false + g true) / 2 := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp only [measureReal_def, uniformBoolMeasure_singleton, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private lemma log_three_lt_two_mul_log_two : Real.log 3 < 2 * Real.log 2 := by
  have h4 : (2 : ℝ) * Real.log 2 = Real.log 4 := by
    have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow]; norm_num
  rw [h4]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Concrete single-sample evaluation on `Bool`: under `uniformBoolMeasure`, the importance weight
`b ↦ if b then 3 else 1` has `elboBound` equal to `Real.log 3 / 2`. -/
theorem elboBound_uniformBoolMeasure_three_one :
    elboBound uniformBoolMeasure (fun b : Bool ↦ if b then (3 : ℝ) else 1) =
      Real.log 3 / 2 := by
  rw [elboBound_def, integral_uniformBoolMeasure]; simp

/-- Concrete two-sample evaluation on `Bool`: under `uniformBoolMeasure`, the importance weight
`b ↦ if b then 3 else 1` has two-sample objective `(2 * Real.log 2 + Real.log 3) / 4`. -/
theorem iwaeBound_two_uniformBoolMeasure_three_one :
    iwaeBound uniformBoolMeasure (fun b : Bool ↦ if b then (3 : ℝ) else 1) 2 =
      (2 * Real.log 2 + Real.log 3) / 4 := by
  let w : Bool → ℝ := fun b ↦ if b then 3 else 1
  change iwaeBound uniformBoolMeasure w 2 = (2 * Real.log 2 + Real.log 3) / 4
  rw [iwaeBound_def]
  let e := MeasurableEquiv.finTwoArrow (α := Bool)
  have hmp := measurePreserving_finTwoArrow uniformBoolMeasure
  let F : Bool × Bool → ℝ := fun p ↦ Real.log ((w p.1 + w p.2) / 2)
  have heq : (fun u : Fin 2 → Bool ↦ Real.log (iwaeSampleAvg w u)) = fun u ↦ F (e u) := by
    ext u; simp [F, e, Fin.sum_univ_two]
  rw [heq, hmp.integral_comp e.measurableEmbedding F, integral_prod F Integrable.of_finite]
  simp_rw [F, integral_uniformBoolMeasure]
  norm_num [w, Real.log_one]; ring

/-- **Strict one-to-two sample tightening witness**: for `w b = if b then 3 else 1` under
`uniformBoolMeasure`, `iwaeBound uniformBoolMeasure w 1 < iwaeBound uniformBoolMeasure w 2`. -/
theorem iwaeBound_one_lt_two_uniformBoolMeasure :
    iwaeBound uniformBoolMeasure (fun b : Bool ↦ if b then (3 : ℝ) else 1) 1 <
      iwaeBound uniformBoolMeasure (fun b : Bool ↦ if b then (3 : ℝ) else 1) 2 := by
  rw [iwaeBound_one, elboBound_uniformBoolMeasure_three_one,
    iwaeBound_two_uniformBoolMeasure_three_one]
  linarith [log_three_lt_two_mul_log_two]

/-- **Strict finite-sample variational gap witness**: for `w b = if b then 3 else 1` under
`uniformBoolMeasure`, `iwaeBound uniformBoolMeasure w 2 < Real.log (∫ b, w b ∂uniformBoolMeasure)`.
-/
theorem iwaeBound_two_lt_log_integral_uniformBoolMeasure :
    iwaeBound uniformBoolMeasure (fun b : Bool ↦ if b then (3 : ℝ) else 1) 2 <
      Real.log (∫ b, (if b then (3 : ℝ) else 1) ∂uniformBoolMeasure) := by
  rw [iwaeBound_two_uniformBoolMeasure_three_one, integral_uniformBoolMeasure]
  have hmean : ((if false then (3 : ℝ) else 1) + (if true then (3 : ℝ) else 1)) / 2 = 2 := by
    norm_num
  rw [hmean]
  linarith [log_three_lt_two_mul_log_two]

end StrictGapWitness

end InformationTheory
