module

public import PaperLib.Probability.Moments.Cumulant

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Holomorphic Cumulant-Generating Functions and Power-Series Expansions

This module defines the complex cumulant-generating function
`ProbabilityTheory.complexCGF X μ z = Complex.log (complexMGF X μ z)` via the principal branch of
the complex logarithm, proves its local holomorphy and unconditional cumulant Taylor expansion on an
open disk around the origin whenever `0 ∈ interior (integrableExpSet X μ)`, deduces real power
series and sharp cubic `=O[𝓝 0]` remainders for both the Legendre–Bregman combination
`t * deriv (cgf X μ) t - cgf X μ t` and the scaled Rényi-type combination
`1 / (q - 1) * cgf X μ (q * t) - q / (q - 1) * cgf X μ t` (`q ≠ 1`), and establishes the contrasting
global quadratic Gaussian benchmark against the finite `π / 2` holomorphy and convergence radius of
the symmetric Rademacher law.

## Main declarations

- `ProbabilityTheory.complexCGF`: the complex cumulant-generating function
  `Complex.log (complexMGF X μ z)`, together with `ProbabilityTheory.complexCGF_def`,
  `ProbabilityTheory.complexCGF_zero_measure`, `ProbabilityTheory.complexCGF_zero`,
  `ProbabilityTheory.complexMGF_ofReal_mem_slitPlane`, `ProbabilityTheory.complexCGF_ofReal`,
  `ProbabilityTheory.complexCGF_congr_ae`, `ProbabilityTheory.complexCGF_id_map`, and
  `ProbabilityTheory.complexCGF_congr_identDistrib`.
- `ProbabilityTheory.zero_mem_interior_integrableExpSet_of_Ioo_subset`,
  `ProbabilityTheory.analyticAt_complexCGF_zero`,
  `ProbabilityTheory.iteratedDeriv_complexCGF_ofReal`,
  `ProbabilityTheory.iteratedDeriv_complexCGF_zero`,
  `ProbabilityTheory.exists_ball_re_complexMGF_pos`,
  `ProbabilityTheory.exists_ball_differentiableOn_hasSum_complexCGF`,
  `ProbabilityTheory.exists_ball_differentiableOn_hasSum_complexCGF_of_Ioo_subset`: local slit-plane
  positivity, holomorphy, identification of complex derivatives at `0` with `cumulant X n μ`, and
  unconditional convergence of `∑ (κₙ / n!) zⁿ` on `Metric.ball 0 ε`.
- `ProbabilityTheory.exists_Ioo_hasSum_cgf_and_deriv`,
  `ProbabilityTheory.exists_Ioo_hasSum_bregman_cgf`, `ProbabilityTheory.hasSum_bregman_cgf_tail`,
  `ProbabilityTheory.exists_Ioo_hasSum_bregman_cgf_tail`,
  `ProbabilityTheory.isBigO_bregman_cgf_sub_quad`,
  `ProbabilityTheory.exists_Ioo_hasSum_renyi_cgf`, `ProbabilityTheory.hasSum_renyi_cgf_tail`,
  `ProbabilityTheory.exists_Ioo_hasSum_renyi_cgf_tail`,
  `ProbabilityTheory.isBigO_renyi_cgf_sub_quad`: real power-series expansions for `cgf`,
  `deriv cgf`, the Bregman divergence combination, and the scaled Rényi combination together with
  cubic `O(t³)` remainder bounds at `0`.
- `ProbabilityTheory.hasSum_cumulant_gaussianReal`,
  `ProbabilityTheory.hasSum_cumulant_id_gaussianReal`,
  `ProbabilityTheory.complexCGF_gaussianReal_of_im_mem_Ioc`,
  `ProbabilityTheory.complexCGF_id_gaussianReal_of_im_mem_Ioc`,
  `ProbabilityTheory.complexCGF_id_gaussianReal_zero_mul_I`,
  `ProbabilityTheory.complexMGF_id_rademacherMeasure`,
  `ProbabilityTheory.re_complexMGF_id_rademacherMeasure_pos`,
  `ProbabilityTheory.differentiableOn_complexCGF_id_rademacherMeasure_ball`,
  `ProbabilityTheory.hasSum_complexCGF_id_rademacherMeasure`,
  `ProbabilityTheory.complexMGF_id_rademacherMeasure_pi_div_two_mul_I`,
  `ProbabilityTheory.not_exists_differentiableOn_ball_eventuallyEq_complexCGF_rademacher`,
  `ProbabilityTheory.radius_cumulant_rademacherMeasure`,
  `ProbabilityTheory.not_summable_cumulant_rademacherMeasure_of_pi_div_two_lt_norm`: Gaussian and
  Rademacher benchmarks contrasting entire quadratic behavior with the imaginary zero at `i π / 2`
  and exact convergence radius `π / 2`.

## References

* Carles Domingo-Enrich, Aram-Alexandre Pooladian, *An Explicit Expansion of the
  Kullback-Leibler Divergence along its Fisher-Rao Gradient Flow*, arXiv:2302.12229 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Asymptotics Complex Filter MeasureTheory Real TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Complex cumulant-generating function and congruence API -/

section BasicAPI

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}

/-- The complex cumulant-generating function $K_{X,\mu}(z) = \log M_{X,\mu}(z)$ of a real-valued
random variable $X : \Omega \to \mathbb{R}$ with respect to $\mu$, defined via the principal complex
logarithm `Complex.log` applied to `complexMGF X μ z`. -/
noncomputable def complexCGF (X : Ω → ℝ) (μ : Measure Ω) (z : ℂ) : ℂ :=
  Complex.log (complexMGF X μ z)

/-- Definitional unfolding of `ProbabilityTheory.complexCGF` as `Complex.log (complexMGF X μ z)`. -/
theorem complexCGF_def (X : Ω → ℝ) (μ : Measure Ω) (z : ℂ) :
    complexCGF X μ z = Complex.log (complexMGF X μ z) := rfl

/-- With respect to the zero measure, `complexCGF X 0` vanishes identically. -/
@[simp, grind =]
theorem complexCGF_zero_measure (X : Ω → ℝ) (z : ℂ) :
    complexCGF X (0 : Measure Ω) z = 0 := by
  simp [complexCGF, complexMGF]

/-- Under a zero or probability measure, `complexCGF X μ 0 = 0`. -/
@[simp, grind =]
theorem complexCGF_zero (X : Ω → ℝ) (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ] :
    complexCGF X μ 0 = 0 := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hμ
  · simp
  · simp [complexCGF, complexMGF]

/-- For a nonzero measure $\mu$ and any real parameter $t$ with $e^{t X} \in L^1(\mu)$, the complex
moment-generating function at $(t : \mathbb{C})$ lies in `Complex.slitPlane`. -/
theorem complexMGF_ofReal_mem_slitPlane {X : Ω → ℝ} {μ : Measure Ω} [NeZero μ] {t : ℝ}
    (ht : Integrable (fun ω ↦ Real.exp (t * X ω)) μ) :
    complexMGF X μ (t : ℂ) ∈ Complex.slitPlane := by
  rw [complexMGF_ofReal, Complex.ofReal_mem_slitPlane]
  exact mgf_pos' (NeZero.ne μ) ht

/-- Along the real axis inside the exponential-integrability domain of a nonzero measure $\mu$,
`complexCGF X μ (t : ℂ)` coincides with the real cumulant-generating function `(cgf X μ t : ℂ)`. -/
theorem complexCGF_ofReal {X : Ω → ℝ} {μ : Measure Ω} [NeZero μ] {t : ℝ}
    (ht : Integrable (fun ω ↦ Real.exp (t * X ω)) μ) :
    complexCGF X μ (t : ℂ) = (cgf X μ t : ℂ) := by
  rw [complexCGF_def, complexMGF_ofReal, cgf,
    ← Complex.ofReal_log (mgf_pos' (NeZero.ne μ) ht).le]

/-- Almost-everywhere equal random variables have identical complex cumulant-generating
functions. -/
theorem complexCGF_congr_ae {X Y : Ω → ℝ} {μ : Measure Ω} (hXY : X =ᵐ[μ] Y) :
    complexCGF X μ = complexCGF Y μ := by
  ext z
  rw [complexCGF_def, complexCGF_def, complexMGF, complexMGF]
  congr 1
  refine integral_congr_ae (hXY.mono fun ω hω ↦ ?_)
  simp [hω]

/-- The complex cumulant-generating function of an almost-everywhere measurable random variable $X$
coincides with that of `id` under the pushforward measure $\mu.\mathrm{map}\,X$. -/
theorem complexCGF_id_map {X : Ω → ℝ} {μ : Measure Ω} (hX : AEMeasurable X μ) :
    complexCGF id (μ.map X) = complexCGF X μ := by
  ext z
  rw [complexCGF_def, complexCGF_def, ← complexMGF_id_map hX]

/-- Identically distributed real random variables have equal complex cumulant-generating
functions. -/
theorem complexCGF_congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} {μ : Measure Ω} {ν : Measure Ω'}
    (hXY : IdentDistrib X Y μ ν) :
    complexCGF X μ = complexCGF Y ν := by
  rw [← complexCGF_id_map hXY.aemeasurable_fst, ← complexCGF_id_map hXY.aemeasurable_snd,
    hXY.map_eq]

end BasicAPI

/-! ### Local holomorphy and complex cumulant power series -/

section ComplexSeries

private lemma hasSum_iteratedDeriv_of_differentiableOn_ball {f : ℂ → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) {z : ℂ} (hz : z ∈ Metric.ball 0 R) :
    HasSum (fun n : ℕ ↦ iteratedDeriv n f 0 / (n.factorial : ℂ) * z ^ n) (f z) := by
  have hzR : ‖z‖ < R := by simpa using hz
  have hnorm : 0 ≤ ‖z‖ := norm_nonneg z
  let r : ℝ := (‖z‖ + R) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hzr : ‖z‖ < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  let ρ : ℝ≥0 := ⟨r, hr0.le⟩
  have hρ : 0 < ρ := hr0
  have hsub : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) R :=
    Metric.closedBall_subset_ball hrR
  have hfp := (hf.mono hsub).hasFPowerSeriesOnBall hρ
  have hzeball : z ∈ Metric.eball (0 : ℂ) ρ := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]
    exact hzr
  have hsum := hfp.hasSum_iteratedFDeriv hzeball
  rw [zero_add] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const, Finset.card_fin]
  simp only [smul_eq_mul]
  ring

section DomainHelper

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}

/-- If a symmetric open interval $(-\varepsilon_0, \varepsilon_0)$ with $\varepsilon_0 > 0$ is
contained in `integrableExpSet X μ`, then $0$ belongs to `interior (integrableExpSet X μ)`. -/
theorem zero_mem_interior_integrableExpSet_of_Ioo_subset {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hsub : Set.Ioo (-ε₀) ε₀ ⊆ integrableExpSet X μ) :
    0 ∈ interior (integrableExpSet X μ) :=
  interior_maximal hsub isOpen_Ioo ⟨neg_lt_zero.mpr hε₀, hε₀⟩

end DomainHelper

section ProbComplexSeries

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}

private lemma analyticAt_complexCGF_ofReal {t : ℝ} (ht : t ∈ interior (integrableExpSet X μ)) :
    AnalyticAt ℂ (complexCGF X μ) (t : ℂ) := by
  have hre : ((t : ℂ)).re ∈ interior (integrableExpSet X μ) := by simpa using ht
  exact (analyticAt_complexMGF hre).clog (complexMGF_ofReal_mem_slitPlane (interior_subset ht))

/-- When $0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$ on a probability space, `complexCGF X μ` is
complex-analytic at $0$. -/
theorem analyticAt_complexCGF_zero (hX : 0 ∈ interior (integrableExpSet X μ)) :
    AnalyticAt ℂ (complexCGF X μ) 0 := by
  simpa using analyticAt_complexCGF_ofReal hX

/-- At every point $t \in \mathrm{int}(\mathcal{D}_{X,\mu})$ on a probability space, the $n$-th
complex derivative of `complexCGF X μ` at $(t : \mathbb{C})$ agrees with the $n$-th real derivative
of `cgf X μ` at $t$. -/
theorem iteratedDeriv_complexCGF_ofReal {t : ℝ} (ht : t ∈ interior (integrableExpSet X μ))
    (n : ℕ) :
    iteratedDeriv n (complexCGF X μ) (t : ℂ) = Complex.ofReal (iteratedDeriv n (cgf X μ) t) := by
  induction n generalizing t with
  | zero =>
    simpa using complexCGF_ofReal (interior_subset ht)
  | succ n ih =>
    let S : Set ℂ :=
      {z : ℂ | z.re ∈ interior (integrableExpSet X μ)} ∩
        complexMGF X μ ⁻¹' Complex.slitPlane
    have hS_ana : AnalyticOnNhd ℂ (complexCGF X μ) S :=
      (analyticOnNhd_complexMGF.mono Set.inter_subset_left).clog fun _ hz ↦ hz.2
    have htS : (t : ℂ) ∈ S :=
      ⟨by simpa using ht, complexMGF_ofReal_mem_slitPlane (interior_subset ht)⟩
    have hdiffC : DifferentiableAt ℂ (iteratedDeriv n (complexCGF X μ)) (t : ℂ) := by
      rw [iteratedDeriv_eq_iterate]
      exact (hS_ana.iterated_deriv n (t : ℂ) htS).differentiableAt
    have hdiffR : DifferentiableAt ℝ (iteratedDeriv n (cgf X μ)) t := by
      rw [iteratedDeriv_eq_iterate]
      exact ((analyticOnNhd_cgf (X := X) (μ := μ)).iterated_deriv n t ht).differentiableAt
    have hdC : HasDerivAt (fun s : ℝ ↦ iteratedDeriv n (complexCGF X μ) (s : ℂ))
        (deriv (iteratedDeriv n (complexCGF X μ)) (t : ℂ)) t :=
      hdiffC.hasDerivAt.comp_ofReal
    have hev : (fun s : ℝ ↦ iteratedDeriv n (complexCGF X μ) (s : ℂ)) =ᶠ[𝓝 t]
        fun s : ℝ ↦ Complex.ofReal (iteratedDeriv n (cgf X μ) s) := by
      filter_upwards [isOpen_interior.eventually_mem ht] with s hs using ih hs
    have hdR : HasDerivAt (fun s : ℝ ↦ Complex.ofReal (iteratedDeriv n (cgf X μ) s))
        (Complex.ofReal (deriv (iteratedDeriv n (cgf X μ)) t)) t :=
      hdiffR.hasDerivAt.ofReal_comp
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    exact (hdC.congr_of_eventuallyEq hev.symm).unique hdR

/-- On a probability space with $0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$, the $n$-th complex
derivative of `complexCGF X μ` at $0$ equals `(cumulant X n μ : ℂ)`. -/
theorem iteratedDeriv_complexCGF_zero (hX : 0 ∈ interior (integrableExpSet X μ)) (n : ℕ) :
    iteratedDeriv n (complexCGF X μ) 0 = (cumulant X n μ : ℂ) := by
  simpa [cumulant_def] using iteratedDeriv_complexCGF_ofReal hX n

/-- On a probability space with $0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$, there exists an open
disk `Metric.ball (0 : ℂ) ε` ($\varepsilon > 0$) on which `z.re ∈ interior (integrableExpSet X μ)`
and `0 < (complexMGF X μ z).re`. -/
theorem exists_ball_re_complexMGF_pos (hX : 0 ∈ interior (integrableExpSet X μ)) :
    ∃ ε > 0, ∀ z ∈ Metric.ball (0 : ℂ) ε,
      z.re ∈ interior (integrableExpSet X μ) ∧ 0 < (complexMGF X μ z).re := by
  have h0re : (0 : ℂ).re ∈ interior (integrableExpSet X μ) := by simpa using hX
  have hstrip : ∀ᶠ z : ℂ in 𝓝 0, z.re ∈ interior (integrableExpSet X μ) :=
    (isOpen_interior.preimage Complex.continuous_re).eventually_mem h0re
  have hcont : ContinuousAt (fun z : ℂ ↦ (complexMGF X μ z).re) 0 :=
    Complex.continuous_re.continuousAt.comp (analyticAt_complexMGF h0re).continuousAt
  have hpos0 : 0 < (complexMGF X μ 0).re := by
    rw [← Complex.ofReal_zero, re_complexMGF_ofReal]
    simp
  have hre_pos : ∀ᶠ z : ℂ in 𝓝 0, 0 < (complexMGF X μ z).re :=
    hcont.eventually (isOpen_Ioi.mem_nhds hpos0)
  exact Metric.eventually_nhds_iff_ball.mp (hstrip.and hre_pos)

/-- **Holomorphy and cumulant power-series expansion of `complexCGF`**: on a probability space, if
$0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$, then there exists $\varepsilon > 0$ such that on
`Metric.ball (0 : ℂ) ε`, `z.re ∈ interior (integrableExpSet X μ)`, `complexMGF X μ z` lies in
`Complex.slitPlane`, `complexCGF X μ` is holomorphic and complex-analytic, and the cumulant power
series $\sum_{n=1}^\infty \frac{\kappa_n(X; \mu)}{n!} z^n$ sums unconditionally to
`complexCGF X μ z`. -/
theorem exists_ball_differentiableOn_hasSum_complexCGF
    (hX : 0 ∈ interior (integrableExpSet X μ)) :
    ∃ ε > 0,
      (∀ z ∈ Metric.ball (0 : ℂ) ε,
        z.re ∈ interior (integrableExpSet X μ) ∧ complexMGF X μ z ∈ Complex.slitPlane) ∧
      DifferentiableOn ℂ (complexCGF X μ) (Metric.ball (0 : ℂ) ε) ∧
      AnalyticOnNhd ℂ (complexCGF X μ) (Metric.ball (0 : ℂ) ε) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) ε,
        HasSum (fun n : ℕ ↦ (cumulant X (n + 1) μ : ℂ) / ((n + 1).factorial : ℂ) * z ^ (n + 1))
          (complexCGF X μ z) := by
  obtain ⟨ε, hε, hball⟩ := exists_ball_re_complexMGF_pos hX
  have hslit : ∀ z ∈ Metric.ball (0 : ℂ) ε,
      z.re ∈ interior (integrableExpSet X μ) ∧ complexMGF X μ z ∈ Complex.slitPlane :=
    fun z hz ↦ ⟨(hball z hz).1, Complex.mem_slitPlane_iff.mpr (Or.inl (hball z hz).2)⟩
  have hana : AnalyticOnNhd ℂ (complexCGF X μ) (Metric.ball (0 : ℂ) ε) :=
    (analyticOnNhd_complexMGF.mono fun z hz ↦ (hslit z hz).1).clog fun z hz ↦ (hslit z hz).2
  have hdiff : DifferentiableOn ℂ (complexCGF X μ) (Metric.ball (0 : ℂ) ε) :=
    hana.differentiableOn
  refine ⟨ε, hε, hslit, hdiff, hana, fun z hz ↦ ?_⟩
  have hsum0 := hasSum_iteratedDeriv_of_differentiableOn_ball hdiff hz
  simp_rw [iteratedDeriv_complexCGF_zero hX] at hsum0
  simpa using (hasSum_nat_add_iff' 1).mpr hsum0

/-- Symmetric-interval variant of `ProbabilityTheory.exists_ball_differentiableOn_hasSum_complexCGF`
assuming $(-\varepsilon_0, \varepsilon_0) \subseteq \mathcal{D}_{X,\mu}$ for some
$\varepsilon_0 > 0$. -/
theorem exists_ball_differentiableOn_hasSum_complexCGF_of_Ioo_subset
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hsub : Set.Ioo (-ε₀) ε₀ ⊆ integrableExpSet X μ) :
    ∃ ε > 0,
      (∀ z ∈ Metric.ball (0 : ℂ) ε,
        z.re ∈ interior (integrableExpSet X μ) ∧ complexMGF X μ z ∈ Complex.slitPlane) ∧
      DifferentiableOn ℂ (complexCGF X μ) (Metric.ball (0 : ℂ) ε) ∧
      AnalyticOnNhd ℂ (complexCGF X μ) (Metric.ball (0 : ℂ) ε) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) ε,
        HasSum (fun n : ℕ ↦ (cumulant X (n + 1) μ : ℂ) / ((n + 1).factorial : ℂ) * z ^ (n + 1))
          (complexCGF X μ z) :=
  exists_ball_differentiableOn_hasSum_complexCGF
    (zero_mem_interior_integrableExpSet_of_Ioo_subset hε₀ hsub)

end ProbComplexSeries

end ComplexSeries

/-! ### Real cumulant series and Bregman–Rényi expansions -/

section RealBregmanRenyi

private lemma isBigO_pow_three_of_Ioo_hasSum {c : ℕ → ℝ} {g : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hsum : ∀ t ∈ Set.Ioo (-ε) ε, HasSum (fun n : ℕ ↦ c n * t ^ (n + 3)) (g t)) :
    g =O[𝓝 0] (fun t : ℝ ↦ t ^ 3) := by
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hr_mem : r ∈ Set.Ioo (-ε) ε := ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  have hsr3 : Summable (fun n : ℕ ↦ |c n| * r ^ (n + 3)) := by
    simpa [abs_mul, abs_of_pos hr] using (hsum r hr_mem).summable.norm
  have hsr : Summable (fun n : ℕ ↦ |c n| * r ^ n) := by
    refine (hsr3.mul_right (r ^ 3)⁻¹).congr fun n ↦ ?_
    have hr3 : r ^ 3 ≠ 0 := pow_ne_zero 3 hr.ne'
    rw [pow_add, ← mul_assoc]
    exact mul_inv_cancel_right₀ hr3 (|c n| * r ^ n)
  refine IsBigO.of_bound (∑' n : ℕ, |c n| * r ^ n) ?_
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr) hr] with t ht
  have ht_abs : |t| ≤ r := (abs_lt.mpr ht).le
  have ht_mem : t ∈ Set.Ioo (-ε) ε :=
    ⟨lt_trans (by dsimp [r]; linarith) ht.1, lt_trans ht.2 (by dsimp [r]; linarith)⟩
  have hterm_le : ∀ n : ℕ, ‖c n * t ^ (n + 3)‖ ≤ (|c n| * r ^ n) * ‖t ^ 3‖ := by
    intro n
    rw [Real.norm_eq_abs, Real.norm_eq_abs, pow_add, ← mul_assoc, abs_mul, abs_mul, abs_pow]
    gcongr
  have hsum_t : Summable (fun n : ℕ ↦ ‖c n * t ^ (n + 3)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (hsr.mul_right ‖t ^ 3‖)
  rw [← (hsum t ht_mem).tsum_eq]
  calc
    ‖∑' n : ℕ, c n * t ^ (n + 3)‖
      ≤ ∑' n : ℕ, ‖c n * t ^ (n + 3)‖ := norm_tsum_le_tsum_norm hsum_t
    _ ≤ ∑' n : ℕ, (|c n| * r ^ n) * ‖t ^ 3‖ :=
        hsum_t.tsum_le_tsum hterm_le (hsr.mul_right ‖t ^ 3‖)
    _ = (∑' n : ℕ, |c n| * r ^ n) * ‖t ^ 3‖ := tsum_mul_right

section TailSplits

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}

/-- Isolating the quadratic $n = 2$ term from the Bregman cumulant power series produces the
$n \ge 3$ tail series for $t K'_{X,\mu}(t) - K_{X,\mu}(t) - \frac{1}{2}\kappa_2(X; \mu) t^2$. -/
theorem hasSum_bregman_cgf_tail {t : ℝ}
    (h : HasSum
      (fun n : ℕ ↦ cumulant X (n + 2) μ / (((n + 2) * n.factorial : ℕ) : ℝ) * t ^ (n + 2))
      (t * deriv (cgf X μ) t - cgf X μ t)) :
    HasSum
      (fun n : ℕ ↦
        cumulant X (n + 3) μ / (((n + 3) * (n + 1).factorial : ℕ) : ℝ) * t ^ (n + 3))
      (t * deriv (cgf X μ) t - cgf X μ t - cumulant X 2 μ / 2 * t ^ 2) := by
  have h1 := (hasSum_nat_add_iff' 1).mpr h
  rw [Finset.sum_range_one] at h1
  simp only [zero_add, Nat.factorial_zero, mul_one, Nat.cast_ofNat] at h1
  refine h1.congr_fun fun n ↦ ?_
  have hn : n + 1 + 2 = n + 3 := by omega
  rw [hn]

/-- Isolating the quadratic $n = 2$ term from the scaled Rényi cumulant power series ($q \ne 1$)
produces the $n \ge 3$ tail series for
$\frac{1}{q - 1} K_{X,\mu}(q t) - \frac{q}{q - 1} K_{X,\mu}(t) -
\frac{q}{2}\kappa_2(X; \mu) t^2$. -/
theorem hasSum_renyi_cgf_tail {q t : ℝ} (hq : q ≠ 1)
    (h : HasSum
      (fun n : ℕ ↦
        (q ^ (n + 2) - q) / (q - 1) * (cumulant X (n + 2) μ / ((n + 2).factorial : ℝ)) *
          t ^ (n + 2))
      (1 / (q - 1) * cgf X μ (q * t) - q / (q - 1) * cgf X μ t)) :
    HasSum
      (fun n : ℕ ↦
        (q ^ (n + 3) - q) / (q - 1) * (cumulant X (n + 3) μ / ((n + 3).factorial : ℝ)) *
          t ^ (n + 3))
      (1 / (q - 1) * cgf X μ (q * t) - q / (q - 1) * cgf X μ t -
        q * cumulant X 2 μ / 2 * t ^ 2) := by
  have h1 := (hasSum_nat_add_iff' 1).mpr h
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  have h0 :
      (∑ i ∈ Finset.range 1,
        (q ^ (i + 2) - q) / (q - 1) * (cumulant X (i + 2) μ / ((i + 2).factorial : ℝ)) *
          t ^ (i + 2)) =
        q * cumulant X 2 μ / 2 * t ^ 2 := by
    rw [Finset.sum_range_one]
    have hfac2 : ((0 + 2).factorial : ℝ) = 2 := by norm_num
    simp only [zero_add, hfac2]
    field_simp
  rw [h0] at h1
  refine h1.congr_fun fun n ↦ ?_
  rw [show n + 1 + 2 = n + 3 by omega]

end TailSplits

section ProbRealSeries

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}

/-- **Real cumulant power series for `cgf` and `deriv cgf`**: on a probability space with
$0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$, there exists $\varepsilon > 0$ with
$(-\varepsilon, \varepsilon) \subseteq \mathrm{int}(\mathcal{D}_{X,\mu})$ on which both `cgf X μ`
and `deriv (cgf X μ)` are given by their unconditionally convergent cumulant series. -/
theorem exists_Ioo_hasSum_cgf_and_deriv (hX : 0 ∈ interior (integrableExpSet X μ)) :
    ∃ ε > 0, Set.Ioo (-ε) ε ⊆ interior (integrableExpSet X μ) ∧
      ∀ t ∈ Set.Ioo (-ε) ε,
        HasSum (fun n : ℕ ↦ cumulant X (n + 1) μ / ((n + 1).factorial : ℝ) * t ^ (n + 1))
          (cgf X μ t) ∧
        HasSum (fun n : ℕ ↦ cumulant X (n + 1) μ / (n.factorial : ℝ) * t ^ n)
          (deriv (cgf X μ) t) := by
  obtain ⟨ε, hε, hslit, _, hana, hsumK⟩ := exists_ball_differentiableOn_hasSum_complexCGF hX
  have hsub : Set.Ioo (-ε) ε ⊆ interior (integrableExpSet X μ) := by
    intro t ht
    have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
      simpa [Complex.norm_real] using abs_lt.mpr ht
    simpa using (hslit (t : ℂ) ht_ball).1
  have hdiff_deriv : DifferentiableOn ℂ (deriv (complexCGF X μ)) (Metric.ball (0 : ℂ) ε) :=
    (hana.iterated_deriv 1).differentiableOn
  refine ⟨ε, hε, hsub, fun t ht ↦ ?_⟩
  have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
    simpa [Complex.norm_real] using abs_lt.mpr ht
  have ht_int : t ∈ interior (integrableExpSet X μ) := hsub ht
  constructor
  · have hc := hsumK (t : ℂ) ht_ball
    rw [complexCGF_ofReal (interior_subset ht_int)] at hc
    exact Complex.hasSum_ofReal.mp (by simpa using hc)
  · have hc' := hasSum_iteratedDeriv_of_differentiableOn_ball hdiff_deriv ht_ball
    have hderiv_eq : deriv (complexCGF X μ) (t : ℂ) = Complex.ofReal (deriv (cgf X μ) t) := by
      simpa using iteratedDeriv_complexCGF_ofReal ht_int 1
    rw [hderiv_eq] at hc'
    have hcoeff : ∀ n : ℕ,
        iteratedDeriv n (deriv (complexCGF X μ)) 0 = (cumulant X (n + 1) μ : ℂ) := by
      intro n
      rw [← iteratedDeriv_succ', iteratedDeriv_complexCGF_zero hX (n + 1)]
    simp_rw [hcoeff] at hc'
    exact Complex.hasSum_ofReal.mp (by simpa using hc')

/-- **Bregman cumulant power-series expansion**: on a probability space with
$0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$, there exists $\varepsilon > 0$ with
$(-\varepsilon, \varepsilon) \subseteq \mathrm{int}(\mathcal{D}_{X,\mu})$ such that
$t K'_{X,\mu}(t) - K_{X,\mu}(t) = \sum_{n=2}^\infty \frac{\kappa_n(X; \mu)}{n (n - 2)!} t^n$ for
every $t \in (-\varepsilon, \varepsilon)$. -/
theorem exists_Ioo_hasSum_bregman_cgf (hX : 0 ∈ interior (integrableExpSet X μ)) :
    ∃ ε > 0, Set.Ioo (-ε) ε ⊆ interior (integrableExpSet X μ) ∧
      ∀ t ∈ Set.Ioo (-ε) ε,
        HasSum
          (fun n : ℕ ↦ cumulant X (n + 2) μ / (((n + 2) * n.factorial : ℕ) : ℝ) * t ^ (n + 2))
          (t * deriv (cgf X μ) t - cgf X μ t) := by
  obtain ⟨ε, hε, hsub, hboth⟩ := exists_Ioo_hasSum_cgf_and_deriv hX
  refine ⟨ε, hε, hsub, fun t ht ↦ ?_⟩
  obtain ⟨hK, hK'⟩ := hboth t ht
  have hcomb := ((hK'.mul_left t).sub hK)
  have hshift := (hasSum_nat_add_iff' 1).mpr hcomb
  have h0 :
      (∑ i ∈ Finset.range 1,
        (t * (cumulant X (i + 1) μ / (i.factorial : ℝ) * t ^ i) -
          cumulant X (i + 1) μ / ((i + 1).factorial : ℝ) * t ^ (i + 1))) = 0 := by
    rw [Finset.sum_range_one]
    simp [Nat.factorial]
    ring
  rw [h0, sub_zero] at hshift
  refine hshift.congr_fun fun n ↦ ?_
  have hfac1 : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac2 : ((n + 2).factorial : ℝ) = ((n + 2 : ℝ) * (n + 1 : ℝ) * (n.factorial : ℝ)) := by
    rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n]
    push_cast
    ring
  have hfac0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hn2 : (n + 2 : ℝ) ≠ 0 := by positivity
  rw [hfac2, Nat.factorial_succ n]
  push_cast
  field_simp
  ring

/-- **Bregman $n \ge 3$ tail expansion**: there exists $\varepsilon > 0$ with
$(-\varepsilon, \varepsilon) \subseteq \mathrm{int}(\mathcal{D}_{X,\mu})$ on which subtracting the
quadratic variance term $\frac{1}{2}\kappa_2(X; \mu) t^2$ leaves the $n \ge 3$ cumulant tail. -/
theorem exists_Ioo_hasSum_bregman_cgf_tail (hX : 0 ∈ interior (integrableExpSet X μ)) :
    ∃ ε > 0, Set.Ioo (-ε) ε ⊆ interior (integrableExpSet X μ) ∧
      ∀ t ∈ Set.Ioo (-ε) ε,
        HasSum
          (fun n : ℕ ↦
            cumulant X (n + 3) μ / (((n + 3) * (n + 1).factorial : ℕ) : ℝ) * t ^ (n + 3))
          (t * deriv (cgf X μ) t - cgf X μ t - cumulant X 2 μ / 2 * t ^ 2) := by
  obtain ⟨ε, hε, hsub, hsum⟩ := exists_Ioo_hasSum_bregman_cgf hX
  exact ⟨ε, hε, hsub, fun t ht ↦ hasSum_bregman_cgf_tail (hsum t ht)⟩

/-- **Cubic remainder bound for the Bregman CGF combination**: on a probability space with
$0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$,
$t K'_{X,\mu}(t) - K_{X,\mu}(t) - \frac{1}{2}\kappa_2(X; \mu) t^2 = O(t^3)$ as $t \to 0$. -/
theorem isBigO_bregman_cgf_sub_quad (hX : 0 ∈ interior (integrableExpSet X μ)) :
    (fun t : ℝ ↦ t * deriv (cgf X μ) t - cgf X μ t - cumulant X 2 μ / 2 * t ^ 2)
      =O[𝓝 0] (fun t : ℝ ↦ t ^ 3) := by
  obtain ⟨ε, hε, _, htail⟩ := exists_Ioo_hasSum_bregman_cgf_tail hX
  exact isBigO_pow_three_of_Ioo_hasSum hε htail

/-- **Scaled Rényi cumulant power-series expansion**: for $q \ne 1$ on a probability space with
$0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$, there exists $\delta > 0$ such that for all
$t \in (-\delta, \delta)$, both $t$ and $q t$ lie in $\mathrm{int}(\mathcal{D}_{X,\mu})$ and
$\frac{1}{q - 1} K_{X,\mu}(q t) - \frac{q}{q - 1} K_{X,\mu}(t) =
\sum_{n=2}^\infty \frac{q^n - q}{q - 1} \frac{\kappa_n(X; \mu)}{n!} t^n$. -/
theorem exists_Ioo_hasSum_renyi_cgf (hX : 0 ∈ interior (integrableExpSet X μ))
    {q : ℝ} (hq : q ≠ 1) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo (-δ) δ,
      t ∈ interior (integrableExpSet X μ) ∧
      q * t ∈ interior (integrableExpSet X μ) ∧
      HasSum (fun n : ℕ ↦
          (q ^ (n + 2) - q) / (q - 1) * (cumulant X (n + 2) μ / ((n + 2).factorial : ℝ)) *
            t ^ (n + 2))
        (1 / (q - 1) * cgf X μ (q * t) - q / (q - 1) * cgf X μ t) := by
  obtain ⟨ε, hε, hsub, hboth⟩ := exists_Ioo_hasSum_cgf_and_deriv hX
  have hq_pos : 0 < |q| + 1 := by positivity
  let δ : ℝ := ε / (|q| + 1)
  have hδ : 0 < δ := div_pos hε hq_pos
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have ht_abs : |t| < δ := abs_lt.mpr ht
  have hδ_le : δ ≤ ε := div_le_self hε.le (by linarith [abs_nonneg q])
  have ht_ε : t ∈ Set.Ioo (-ε) ε := abs_lt.mp (ht_abs.trans_le hδ_le)
  have hqt_abs : |q * t| < ε := by
    rw [abs_mul]
    calc
      |q| * |t| ≤ (|q| + 1) * |t| := by gcongr; linarith
      _ < (|q| + 1) * δ := by gcongr
      _ = ε := mul_div_cancel₀ ε hq_pos.ne'
  have hqt_ε : q * t ∈ Set.Ioo (-ε) ε := abs_lt.mp hqt_abs
  refine ⟨hsub ht_ε, hsub hqt_ε, ?_⟩
  have hKqt := (hboth (q * t) hqt_ε).1
  have hKt := (hboth t ht_ε).1
  have hcomb := (hKqt.mul_left (1 / (q - 1))).sub (hKt.mul_left (q / (q - 1)))
  have hshift := (hasSum_nat_add_iff' 1).mpr hcomb
  have h0 :
      (∑ i ∈ Finset.range 1,
        (1 / (q - 1) * (cumulant X (i + 1) μ / ((i + 1).factorial : ℝ) * (q * t) ^ (i + 1)) -
          q / (q - 1) * (cumulant X (i + 1) μ / ((i + 1).factorial : ℝ) * t ^ (i + 1)))) = 0 := by
    rw [Finset.sum_range_one]
    simp [Nat.factorial]
    field_simp
    ring
  rw [h0, sub_zero] at hshift
  refine hshift.congr_fun fun n ↦ ?_
  have hfac : ((n + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [mul_pow]
  field_simp

/-- **Scaled Rényi $n \ge 3$ tail expansion**: for $q \ne 1$ on a probability space with
$0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$, there exists $\delta > 0$ such that on
$(-\delta, \delta)$ both $t$ and $q t$ lie in $\mathrm{int}(\mathcal{D}_{X,\mu})$ and subtracting
$\frac{q}{2}\kappa_2(X; \mu) t^2$ leaves the $n \ge 3$ Rényi cumulant tail. -/
theorem exists_Ioo_hasSum_renyi_cgf_tail (hX : 0 ∈ interior (integrableExpSet X μ))
    {q : ℝ} (hq : q ≠ 1) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo (-δ) δ,
      t ∈ interior (integrableExpSet X μ) ∧
      q * t ∈ interior (integrableExpSet X μ) ∧
      HasSum (fun n : ℕ ↦
          (q ^ (n + 3) - q) / (q - 1) * (cumulant X (n + 3) μ / ((n + 3).factorial : ℝ)) *
            t ^ (n + 3))
        (1 / (q - 1) * cgf X μ (q * t) - q / (q - 1) * cgf X μ t -
          q * cumulant X 2 μ / 2 * t ^ 2) := by
  obtain ⟨δ, hδ, hren⟩ := exists_Ioo_hasSum_renyi_cgf hX hq
  exact ⟨δ, hδ, fun t ht ↦
    ⟨(hren t ht).1, (hren t ht).2.1, hasSum_renyi_cgf_tail hq (hren t ht).2.2⟩⟩

/-- **Cubic remainder bound for the scaled Rényi CGF combination**: for $q \ne 1$ on a probability
space with $0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$,
$\frac{1}{q - 1} K_{X,\mu}(q t) - \frac{q}{q - 1} K_{X,\mu}(t) - \frac{q}{2}\kappa_2(X; \mu) t^2 =
O_q(t^3)$ as $t \to 0$. -/
theorem isBigO_renyi_cgf_sub_quad (hX : 0 ∈ interior (integrableExpSet X μ))
    {q : ℝ} (hq : q ≠ 1) :
    (fun t : ℝ ↦
      1 / (q - 1) * cgf X μ (q * t) - q / (q - 1) * cgf X μ t -
        q * cumulant X 2 μ / 2 * t ^ 2)
      =O[𝓝 0] (fun t : ℝ ↦ t ^ 3) := by
  obtain ⟨δ, hδ, htail⟩ := exists_Ioo_hasSum_renyi_cgf_tail hX hq
  exact isBigO_pow_three_of_Ioo_hasSum hδ fun t ht ↦ (htail t ht).2.2

end ProbRealSeries

end RealBregmanRenyi

/-! ### Gaussian and Rademacher holomorphy benchmarks -/

section GaussianAndRademacher

section Gaussian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0}

/-- For a real Gaussian random variable $X \sim \mathcal{N}(m, v)$, the cumulant power series sums
unconditionally on all of $\mathbb{C}$ to the quadratic polynomial $m z + \frac{1}{2} v z^2$. -/
theorem hasSum_cumulant_gaussianReal (hX : HasLaw X (gaussianReal m v) μ) (z : ℂ) :
    HasSum (fun n : ℕ ↦ (cumulant X (n + 1) μ : ℂ) / ((n + 1).factorial : ℂ) * z ^ (n + 1))
      ((m : ℂ) * z + (v : ℂ) / 2 * z ^ 2) := by
  have hzero : HasSum
      (fun n : ℕ ↦ (cumulant X (n + 3) μ : ℂ) / ((n + 3).factorial : ℂ) * z ^ (n + 3)) 0 := by
    convert hasSum_zero with n
    rw [cumulant_gaussianReal_of_three_le hX (by omega)]
    simp
  refine (hasSum_nat_add_iff' 2).mp ?_
  convert hzero using 1
  rw [Finset.sum_range_succ, Finset.sum_range_one, cumulant_gaussianReal_one hX,
    cumulant_gaussianReal_two hX]
  norm_num [Nat.factorial]

/-- Specialization of `ProbabilityTheory.hasSum_cumulant_gaussianReal` to `id` under
`gaussianReal m v`. -/
theorem hasSum_cumulant_id_gaussianReal (m : ℝ) (v : ℝ≥0) (z : ℂ) :
    HasSum
      (fun n : ℕ ↦
        (cumulant id (n + 1) (gaussianReal m v) : ℂ) / ((n + 1).factorial : ℂ) * z ^ (n + 1))
      ((m : ℂ) * z + (v : ℂ) / 2 * z ^ 2) :=
  hasSum_cumulant_gaussianReal HasLaw.id z

/-- Whenever $-\pi < \mathrm{Im}(m z + \frac{1}{2} v z^2) \le \pi$, the principal-branch complex
cumulant-generating function of $X \sim \mathcal{N}(m, v)$ equals $m z + \frac{1}{2} v z^2$. -/
theorem complexCGF_gaussianReal_of_im_mem_Ioc (hX : HasLaw X (gaussianReal m v) μ) {z : ℂ}
    (h₁ : -Real.pi < ((m : ℂ) * z + (v : ℂ) / 2 * z ^ 2).im)
    (h₂ : ((m : ℂ) * z + (v : ℂ) / 2 * z ^ 2).im ≤ Real.pi) :
    complexCGF X μ z = (m : ℂ) * z + (v : ℂ) / 2 * z ^ 2 := by
  rw [complexCGF_def, complexMGF_gaussianReal hX]
  have hexp : z * (m : ℂ) + (v : ℂ) * z ^ 2 / 2 = (m : ℂ) * z + (v : ℂ) / 2 * z ^ 2 := by ring
  rw [hexp, Complex.log_exp h₁ h₂]

/-- Principal-branch quadratic evaluation of `complexCGF id (gaussianReal m v)`. -/
theorem complexCGF_id_gaussianReal_of_im_mem_Ioc (m : ℝ) (v : ℝ≥0) {z : ℂ}
    (h₁ : -Real.pi < ((m : ℂ) * z + (v : ℂ) / 2 * z ^ 2).im)
    (h₂ : ((m : ℂ) * z + (v : ℂ) / 2 * z ^ 2).im ≤ Real.pi) :
    complexCGF id (gaussianReal m v) z = (m : ℂ) * z + (v : ℂ) / 2 * z ^ 2 :=
  complexCGF_gaussianReal_of_im_mem_Ioc HasLaw.id h₁ h₂

/-- For a centered Gaussian law $\mathcal{N}(0, v)$, `complexCGF` evaluates along the entire
imaginary axis $z = i t$ ($t \in \mathbb{R}$) to $-\frac{1}{2} v t^2$. -/
@[simp]
theorem complexCGF_id_gaussianReal_zero_mul_I (v : ℝ≥0) (t : ℝ) :
    complexCGF id (gaussianReal 0 v) (t * Complex.I) = -((v : ℂ) / 2 * (t : ℂ) ^ 2) := by
  have him : (((0 : ℝ) : ℂ) * (t * Complex.I) + (v : ℂ) / 2 * (t * Complex.I) ^ 2).im = 0 := by
    have hreal :
        ((0 : ℝ) : ℂ) * (t * Complex.I) + (v : ℂ) / 2 * (t * Complex.I) ^ 2 =
          ((-((v : ℝ) / 2 * t ^ 2) : ℝ) : ℂ) := by
      push_cast
      ring_nf
      simp only [Complex.I_sq]
      ring
    rw [hreal, Complex.ofReal_im]
  rw [complexCGF_id_gaussianReal_of_im_mem_Ioc 0 v (by rw [him]; linarith [Real.pi_pos])
    (by rw [him]; exact Real.pi_pos.le)]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

end Gaussian

section Rademacher

/-- The complex moment-generating function of `id` under the symmetric Rademacher measure equals
`Complex.cosh z` on all of $\mathbb{C}$. -/
@[simp]
theorem complexMGF_id_rademacherMeasure (z : ℂ) :
    complexMGF id rademacherMeasure z = Complex.cosh z := by
  rw [complexMGF, integral_rademacherMeasure, Complex.cosh]
  simp only [id_eq, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one]
  push_cast
  ring

/-- On the open horizontal strip $|\mathrm{Im}(z)| < \pi / 2$, the complex moment-generating
function of the symmetric Rademacher measure has strictly positive real part. -/
theorem re_complexMGF_id_rademacherMeasure_pos {z : ℂ} (hz : |z.im| < Real.pi / 2) :
    0 < (complexMGF id rademacherMeasure z).re := by
  rw [complexMGF_id_rademacherMeasure, ← Complex.re_add_im z, Complex.cosh_add,
    Complex.cosh_mul_I, Complex.sinh_mul_I]
  have hre :
      (Complex.cosh z.re * Complex.cos z.im +
        Complex.sinh z.re * (Complex.sin z.im * Complex.I)).re =
        Real.cosh z.re * Real.cos z.im := by
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  rw [hre]
  have hcos : 0 < Real.cos z.im :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hz).1], (abs_lt.mp hz).2⟩
  exact mul_pos (Real.cosh_pos z.re) hcos

/-- The complex cumulant-generating function of the symmetric Rademacher measure is holomorphic on
the open disk `Metric.ball (0 : ℂ) (Real.pi / 2)`. -/
theorem differentiableOn_complexCGF_id_rademacherMeasure_ball :
    DifferentiableOn ℂ (complexCGF id rademacherMeasure)
      (Metric.ball (0 : ℂ) (Real.pi / 2)) := by
  refine ((analyticOnNhd_complexMGF.mono fun _ _ ↦ by simp).clog fun z hz ↦ ?_).differentiableOn
  have him : |z.im| < Real.pi / 2 := (Complex.abs_im_le_norm z).trans_lt (by simpa using hz)
  exact Complex.mem_slitPlane_iff.mpr (Or.inl (re_complexMGF_id_rademacherMeasure_pos him))

/-- On the open disk `Metric.ball (0 : ℂ) (Real.pi / 2)`, the Rademacher cumulant power series sums
unconditionally to `complexCGF id rademacherMeasure z`. -/
theorem hasSum_complexCGF_id_rademacherMeasure {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (Real.pi / 2)) :
    HasSum
      (fun n : ℕ ↦
        (cumulant id (n + 1) rademacherMeasure : ℂ) / ((n + 1).factorial : ℂ) * z ^ (n + 1))
      (complexCGF id rademacherMeasure z) := by
  have hsum0 := hasSum_iteratedDeriv_of_differentiableOn_ball
    differentiableOn_complexCGF_id_rademacherMeasure_ball hz
  simp_rw [iteratedDeriv_complexCGF_zero zero_mem_interior_integrableExpSet_rademacherMeasure]
    at hsum0
  simpa using (hasSum_nat_add_iff' 1).mpr hsum0

/-- At $z = i\pi / 2$, the complex moment-generating function of the symmetric Rademacher measure
vanishes identically, obstructing logarithmic continuation beyond radius $\pi / 2$ despite
`integrableExpSet id rademacherMeasure = Set.univ`. -/
theorem complexMGF_id_rademacherMeasure_pi_div_two_mul_I :
    complexMGF id rademacherMeasure (Real.pi / 2 * Complex.I) = 0 := by
  have hcast : (Real.pi / 2 * Complex.I : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hcast, complexMGF_id_mul_I, charFun_rademacherMeasure, Real.cos_pi_div_two,
    Complex.ofReal_zero]

/-- **Sharp holomorphy obstruction for the Rademacher CGF**: for every $R > \pi / 2$, no function
complex-differentiable on `Metric.ball (0 : ℂ) R` agrees with `complexCGF id rademacherMeasure` on
a neighborhood of $0$. -/
theorem not_exists_differentiableOn_ball_eventuallyEq_complexCGF_rademacher {R : ℝ}
    (hR : Real.pi / 2 < R) :
    ¬ ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball (0 : ℂ) R) ∧
      L =ᶠ[𝓝 0] complexCGF id rademacherMeasure := by
  rintro ⟨L, hLdiff, hLeq⟩
  have hR_pos : 0 < R := lt_trans (half_pos Real.pi_pos) hR
  have hL_ana : AnalyticOnNhd ℂ L (Metric.ball (0 : ℂ) R) :=
    hLdiff.analyticOnNhd Metric.isOpen_ball
  have hexpL_ana : AnalyticOnNhd ℂ (fun z ↦ Complex.exp (L z)) (Metric.ball (0 : ℂ) R) :=
    fun z hz ↦ (hL_ana z hz).cexp
  have hM_ana : AnalyticOnNhd ℂ (complexMGF id rademacherMeasure) (Metric.ball (0 : ℂ) R) :=
    analyticOnNhd_complexMGF.mono fun _ _ ↦ by simp
  have hev_exp : (fun z ↦ Complex.exp (L z)) =ᶠ[𝓝 0] complexMGF id rademacherMeasure := by
    have hball_nhds : Metric.ball (0 : ℂ) (Real.pi / 2) ∈ 𝓝 (0 : ℂ) :=
      Metric.ball_mem_nhds 0 (half_pos Real.pi_pos)
    filter_upwards [hLeq, hball_nhds] with z hzL hz_ball
    have him : |z.im| < Real.pi / 2 :=
      (Complex.abs_im_le_norm z).trans_lt (by simpa using hz_ball)
    have hne : complexMGF id rademacherMeasure z ≠ 0 :=
      Complex.slitPlane_ne_zero
        (Complex.mem_slitPlane_iff.mpr (Or.inl (re_complexMGF_id_rademacherMeasure_pos him)))
    rw [hzL, complexCGF_def, Complex.exp_log hne]
  have heqOn := hexpL_ana.eqOn_of_preconnected_of_eventuallyEq hM_ana
    (convex_ball (0 : ℂ) R).isPreconnected (Metric.mem_ball_self hR_pos) hev_exp
  have hz₀_mem : (Real.pi / 2 * Complex.I : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_I, mul_one, norm_div,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
    exact hR
  have hval := heqOn hz₀_mem
  rw [complexMGF_id_rademacherMeasure_pi_div_two_mul_I] at hval
  exact Complex.exp_ne_zero (L (Real.pi / 2 * Complex.I)) hval

/-- **Exact Cauchy–Hadamard radius of the Rademacher cumulant series**: the formal power series with
coefficients $\kappa_n(\mathrm{id}; \rho) / n!$ has radius of convergence equal to $\pi / 2$. -/
theorem radius_cumulant_rademacherMeasure :
    (FormalMultilinearSeries.ofScalars ℂ
      (fun n : ℕ ↦ (cumulant id n rademacherMeasure : ℂ) / (n.factorial : ℂ))).radius =
      ENNReal.ofReal (Real.pi / 2) := by
  let c : ℕ → ℂ := fun n ↦ (cumulant id n rademacherMeasure : ℂ) / (n.factorial : ℂ)
  let p := FormalMultilinearSeries.ofScalars ℂ c
  apply le_antisymm
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨R, -, hR_pi, hR_rad⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
    have hR_pos : 0 < R := lt_trans (half_pos Real.pi_pos) (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (half_pos Real.pi_pos).le |>.mp hR_pi)
    have hpi_lt_R : Real.pi / 2 < R :=
      (ENNReal.ofReal_lt_ofReal_iff hR_pos).mp hR_pi
    have hrad_pos : 0 < p.radius := lt_trans (ENNReal.ofReal_pos.mpr hR_pos) hR_rad
    have hball_sub : Metric.ball (0 : ℂ) R ⊆ Metric.eball (0 : ℂ) p.radius := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      rw [Metric.mem_eball, edist_zero_right]
      have hz_lt : ENNReal.ofReal ‖z‖ < ENNReal.ofReal R :=
        (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr hz
      rw [← ofReal_norm]
      exact hz_lt.trans hR_rad
    have hLdiff : DifferentiableOn ℂ p.sum (Metric.ball (0 : ℂ) R) :=
      (p.hasFPowerSeriesOnBall hrad_pos).differentiableOn.mono hball_sub
    have hLeq : p.sum =ᶠ[𝓝 0] complexCGF id rademacherMeasure := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (half_pos Real.pi_pos)] with z hz
      have h1 := hasSum_complexCGF_id_rademacherMeasure hz
      have h0 : HasSum (fun n : ℕ ↦ c n * z ^ n) (complexCGF id rademacherMeasure z) := by
        refine (hasSum_nat_add_iff' 1).mp ?_
        simpa [c] using h1
      have hpz : HasSum (fun n : ℕ ↦ p n fun _ ↦ z) (p.sum z) := by
        have hzeball : z ∈ Metric.eball (0 : ℂ) p.radius := by
          have hzR : z ∈ Metric.ball (0 : ℂ) R := Metric.ball_subset_ball hpi_lt_R.le hz
          exact hball_sub hzR
        simpa using (p.hasFPowerSeriesOnBall hrad_pos).hasSum hzeball
      have hpz' : HasSum (fun n : ℕ ↦ c n * z ^ n) (p.sum z) := by
        refine hpz.congr_fun fun n ↦ ?_
        simp [p, smul_eq_mul, mul_comm]
      exact hpz'.unique h0
    exact not_exists_differentiableOn_ball_eventuallyEq_complexCGF_rademacher hpi_lt_R
      ⟨p.sum, hLdiff, hLeq⟩
  · refine ENNReal.le_of_forall_nnreal_lt fun r hr_lt ↦ ?_
    let x : ℝ := r
    have hx_nonneg : 0 ≤ x := r.val_nonneg
    have hr_real : x < Real.pi / 2 := by
      exact (ENNReal.ofReal_lt_ofReal_iff (half_pos Real.pi_pos)).mp
        (by simpa [x, ENNReal.ofReal_coe_nnreal] using hr_lt)
    have hr_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) (Real.pi / 2) := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx_nonneg]
      exact hr_real
    have h1 := hasSum_complexCGF_id_rademacherMeasure hr_ball
    have h0 : HasSum (fun n : ℕ ↦ c n * (x : ℂ) ^ n)
        (complexCGF id rademacherMeasure x) := by
      refine (hasSum_nat_add_iff' 1).mp ?_
      simpa [c] using h1
    have hsum_norm : Summable (fun n : ℕ ↦ ‖p n‖ * (r : ℝ) ^ n) := by
      refine h0.summable.norm.congr fun n ↦ ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx_nonneg,
        FormalMultilinearSeries.ofScalars_norm]
    exact p.le_radius_of_summable hsum_norm

/-- Outside the closed disk of radius $\pi / 2$, the Rademacher cumulant power series fails to be
summable at every $z \in \mathbb{C}$ with $\|z\| > \pi / 2$. -/
theorem not_summable_cumulant_rademacherMeasure_of_pi_div_two_lt_norm {z : ℂ}
    (hz : Real.pi / 2 < ‖z‖) :
    ¬ Summable (fun n : ℕ ↦
      (cumulant id (n + 1) rademacherMeasure : ℂ) / ((n + 1).factorial : ℂ) * z ^ (n + 1)) := by
  intro hsum1
  let c : ℕ → ℂ := fun n ↦ (cumulant id n rademacherMeasure : ℂ) / (n.factorial : ℂ)
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hsum0 : Summable (fun n : ℕ ↦ c n * z ^ n) :=
    (summable_nat_add_iff 1).mp hsum1
  have htend : Tendsto (fun n : ℕ ↦ ‖p n‖ * (‖z‖₊ : ℝ) ^ n) atTop (𝓝 0) := by
    have hnorm := tendsto_norm_zero.comp hsum0.tendsto_atTop_zero
    refine hnorm.congr fun n ↦ ?_
    rw [Function.comp_apply, norm_mul, norm_pow, FormalMultilinearSeries.ofScalars_norm,
      coe_nnNorm]
  have hle : (‖z‖₊ : ℝ≥0∞) ≤ p.radius := p.le_radius_of_tendsto htend
  have hrad : p.radius = ENNReal.ofReal (Real.pi / 2) := radius_cumulant_rademacherMeasure
  rw [hrad, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at hle
  have hlt : ENNReal.ofReal (Real.pi / 2) < ENNReal.ofReal ‖z‖ :=
    (ENNReal.ofReal_lt_ofReal_iff (lt_trans (half_pos Real.pi_pos) hz)).mpr hz
  exact not_le_of_gt hlt hle

end Rademacher

end GaussianAndRademacher

end ProbabilityTheory
