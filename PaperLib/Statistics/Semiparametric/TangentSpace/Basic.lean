module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Zero-Mean $L^2$ Subspaces and Differentiability in Quadratic Mean

This module develops the Hilbert-space geometry of zero-mean square-integrable functions and
differentiability in quadratic mean (DQM) of one-dimensional probability submodels at a reference
law `P`:

- The zero-mean subspace `zeroMeanL2 P` of `Lp ℝ 2 P` for a finite measure `P`, its identification
  as the orthogonal complement of the constant-one indicator, closedness, completeness, and
  explicit orthogonal projection `starProjection_zeroMeanL2_apply` and variance decomposition
  `norm_starProjection_zeroMeanL2_sq` when `P` is a probability measure.
- The squared quadratic-mean remainder `dqmRemainderSq`, its invariance under any dominating
  `σ`-finite reference measure (`dqmRemainderSq_eq_integral_of_ac`), and differentiability in
  quadratic mean (`HasDQMScoreAt`, `HasModelDQMScoreAt`) along with score uniqueness, asymptotic
  negligibility of singular mass, and the zero-mean score identity.

## Main declarations

- `MeasureTheory.zeroMeanL2`: the closed subspace `{g : Lp ℝ 2 P | ∫ x, g x ∂P = 0}` of zero-mean
  `L²(P)` functions, with `starProjection_zeroMeanL2_apply` and `norm_starProjection_zeroMeanL2_sq`.
- `MeasureTheory.dqmRemainderSq`: the quadratic-mean Hellinger remainder integral, with dominated
  reference-measure invariance `dqmRemainderSq_eq_integral_of_ac`.
- `MeasureTheory.HasDQMScoreAt`, `MeasureTheory.HasModelDQMScoreAt`: differentiability in quadratic
  mean of a curve of laws at `P` (unconstrained and within a statistical model `M`).
-/

@[expose] public section

open Filter
open scoped ENNReal Topology InnerProductSpace

namespace MeasureTheory

section ZeroMeanL2

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The submodule $L^2_0(P) = \{g \in L^2(P) : \int g\,\mathrm{d}P = 0\}$ of real square-integrable
functions with zero integral under a finite measure $P$. -/
noncomputable def zeroMeanL2 (P : Measure 𝒳) [IsFiniteMeasure P] : Submodule ℝ (Lp ℝ 2 P) where
  carrier := {g : Lp ℝ 2 P | ∫ x, g x ∂P = 0}
  zero_mem' := by
    change ∫ x, (0 : Lp ℝ 2 P) x ∂P = 0
    rw [integral_congr_ae (Lp.coeFn_zero ℝ 2 P)]
    simp
  add_mem' {f g} hf hg := by
    change ∫ x, (f + g) x ∂P = 0
    rw [integral_congr_ae (Lp.coeFn_add f g)]
    change ∫ x, (f x + g x) ∂P = 0
    rw [integral_add ((Lp.memLp f).integrable one_le_two) ((Lp.memLp g).integrable one_le_two),
      hf, hg, add_zero]
  smul_mem' c {f} hf := by
    change ∫ x, (c • f) x ∂P = 0
    rw [integral_congr_ae (Lp.coeFn_smul c f)]
    change ∫ x, c • f x ∂P = 0
    rw [integral_smul, hf, smul_zero]

/-- Underlying set characterization of `zeroMeanL2 P`. -/
lemma zeroMeanL2_def (P : Measure 𝒳) [IsFiniteMeasure P] :
    (zeroMeanL2 P : Set (Lp ℝ 2 P)) = {g : Lp ℝ 2 P | ∫ x, g x ∂P = 0} :=
  rfl

/-- An element $g \in L^2(P)$ belongs to `zeroMeanL2 P` if and only if $\int g\,\mathrm{d}P = 0$. -/
@[simp, grind =]
theorem mem_zeroMeanL2_iff {P : Measure 𝒳} [IsFiniteMeasure P] {g : Lp ℝ 2 P} :
    g ∈ zeroMeanL2 P ↔ ∫ x, g x ∂P = 0 :=
  Iff.rfl

/-- For a finite measure $P$, `zeroMeanL2 P` coincides with the orthogonal complement of the
one-dimensional span of the constant-one element of $L^2(P)$. -/
theorem zeroMeanL2_eq_orthogonal_span_one (P : Measure 𝒳) [IsFiniteMeasure P] :
    zeroMeanL2 P =
      (Submodule.span ℝ
        {indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P Set.univ) (1 : ℝ)})ᗮ := by
  ext g
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, L2.inner_indicatorConstLp_one,
    setIntegral_univ, mem_zeroMeanL2_iff]

/-- The zero-mean subspace `zeroMeanL2 P` is closed in $L^2(P)$. -/
theorem isClosed_zeroMeanL2 (P : Measure 𝒳) [IsFiniteMeasure P] :
    IsClosed (zeroMeanL2 P : Set (Lp ℝ 2 P)) := by
  rw [zeroMeanL2_eq_orthogonal_span_one]
  exact Submodule.isClosed_orthogonal _

/-- As a closed subspace of $L^2(P)$, `zeroMeanL2 P` is complete. -/
instance instCompleteSpaceZeroMeanL2 (P : Measure 𝒳) [IsFiniteMeasure P] :
    CompleteSpace (zeroMeanL2 P) :=
  (isClosed_zeroMeanL2 P).completeSpace_coe

/-- The closed Hilbert subspace `zeroMeanL2 P` admits an orthogonal projection. -/
instance instHasOrthogonalProjectionZeroMeanL2 (P : Measure 𝒳) [IsFiniteMeasure P] :
    (zeroMeanL2 P).HasOrthogonalProjection :=
  inferInstance

/-- Under a probability measure $P$, the orthogonal projection of $f \in L^2(P)$ onto `zeroMeanL2 P`
centers $f$ by subtracting its expectation times the constant-one element. -/
theorem starProjection_zeroMeanL2_apply (P : Measure 𝒳) [IsProbabilityMeasure P]
    (f : Lp ℝ 2 P) :
    (zeroMeanL2 P).starProjection f =
      f - (∫ x, f x ∂P) •
        indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P Set.univ) (1 : ℝ) := by
  set u := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P Set.univ) (1 : ℝ)
  set c := ∫ x, f x ∂P
  have hu_int : ∫ x, u x ∂P = 1 := by
    have h := L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
      (μ := P) MeasurableSet.univ MeasurableSet.univ
    rw [L2.inner_indicatorConstLp_one, setIntegral_univ, Set.univ_inter, probReal_univ] at h
    exact h
  have hv_mem : f - c • u ∈ zeroMeanL2 P := by
    rw [mem_zeroMeanL2_iff, integral_congr_ae (Lp.coeFn_sub f (c • u))]
    change ∫ x, (f x - (c • u) x) ∂P = 0
    rw [integral_sub ((Lp.memLp f).integrable one_le_two)
      ((Lp.memLp (c • u)).integrable one_le_two), integral_congr_ae (Lp.coeFn_smul c u)]
    change c - ∫ x, c • u x ∂P = 0
    rw [integral_smul, hu_int, smul_eq_mul, mul_one, sub_self]
  have hz_orth : c • u ∈ (zeroMeanL2 P)ᗮ := by
    rw [zeroMeanL2_eq_orthogonal_span_one]
    exact Submodule.smul_mem _ c
      (Submodule.le_orthogonal_orthogonal _ (Submodule.subset_span rfl))
  exact Submodule.eq_starProjection_of_mem_orthogonal' hv_mem hz_orth
    (sub_add_cancel f (c • u)).symm

/-- Variance decomposition in $L^2(P)$ under a probability measure $P$: the squared norm of the
orthogonal projection of $f$ onto `zeroMeanL2 P` equals
$\|f\|_{L^2(P)}^2 - (\int f\,\mathrm{d}P)^2$. -/
theorem norm_starProjection_zeroMeanL2_sq (P : Measure 𝒳) [IsProbabilityMeasure P]
    (f : Lp ℝ 2 P) :
    ‖(zeroMeanL2 P).starProjection f‖ ^ 2 = ‖f‖ ^ 2 - (∫ x, f x ∂P) ^ 2 := by
  set u := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P Set.univ) (1 : ℝ)
  set c := ∫ x, f x ∂P
  set v := (zeroMeanL2 P).starProjection f
  have hv_eq : v = f - c • u := starProjection_zeroMeanL2_apply P f
  have hf_eq : f = v + c • u := by rw [hv_eq, sub_add_cancel]
  have hz_orth : c • u ∈ (zeroMeanL2 P)ᗮ := by
    rw [zeroMeanL2_eq_orthogonal_span_one]
    exact Submodule.smul_mem _ c
      (Submodule.le_orthogonal_orthogonal _ (Submodule.subset_span rfl))
  have h_inner : ⟪v, c • u⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem _ f) hz_orth
  have h_norm_u : ‖u‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one MeasurableSet.univ MeasurableSet.univ,
      Set.univ_inter, probReal_univ]
  have h_pyth : ‖f‖ ^ 2 = ‖v‖ ^ 2 + ‖c • u‖ ^ 2 := by
    rw [hf_eq]
    simp_rw [sq]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero v (c • u) h_inner
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, h_norm_u, mul_one] at h_pyth
  linarith

end ZeroMeanL2

section DQMScore

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Squared quadratic-mean (Hellinger) remainder between measures $P$ and $Q$ at step
$t \in \mathbb{R}$ and candidate score $g \in L^2(P)$, evaluated with respect to $P + Q$:
$\int (\sqrt{\mathrm{d}Q/\mathrm{d}(P+Q)} - \sqrt{\mathrm{d}P/\mathrm{d}(P+Q)}
- \frac{t}{2} g \sqrt{\mathrm{d}P/\mathrm{d}(P+Q)})^2\,\mathrm{d}(P+Q)$. -/
noncomputable def dqmRemainderSq (P Q : Measure 𝒳) (t : ℝ) (g : Lp ℝ 2 P) : ℝ :=
  ∫ x, (√((Q.rnDeriv (P + Q) x).toReal) - √((P.rnDeriv (P + Q) x).toReal) -
    (t / 2) * g x * √((P.rnDeriv (P + Q) x).toReal)) ^ 2 ∂(P + Q)

/-- Definitional unfolding of `dqmRemainderSq`. -/
lemma dqmRemainderSq_def (P Q : Measure 𝒳) (t : ℝ) (g : Lp ℝ 2 P) :
    dqmRemainderSq P Q t g =
      ∫ x, (√((Q.rnDeriv (P + Q) x).toReal) - √((P.rnDeriv (P + Q) x).toReal) -
        (t / 2) * g x * √((P.rnDeriv (P + Q) x).toReal)) ^ 2 ∂(P + Q) :=
  rfl

/-- The squared quadratic-mean remainder is always nonnegative. -/
theorem dqmRemainderSq_nonneg (P Q : Measure 𝒳) (t : ℝ) (g : Lp ℝ 2 P) :
    0 ≤ dqmRemainderSq P Q t g :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- At $Q = P$ and $t = 0$, the squared quadratic-mean remainder vanishes. -/
@[simp]
theorem dqmRemainderSq_self_zero (P : Measure 𝒳) (g : Lp ℝ 2 P) :
    dqmRemainderSq P P 0 g = 0 := by
  rw [dqmRemainderSq_def]
  have hzero : ∀ x : 𝒳,
      (√((P.rnDeriv (P + P) x).toReal) - √((P.rnDeriv (P + P) x).toReal) -
        ((0 : ℝ) / 2) * g x * √((P.rnDeriv (P + P) x).toReal)) ^ 2 = 0 := by
    intro x
    ring
  simp_rw [hzero, integral_zero]

private lemma ac_add_left (P Q : Measure 𝒳) : P ≪ P + Q :=
  Measure.AbsolutelyContinuous.rfl.add_right Q

private lemma ac_add_right (P Q : Measure 𝒳) : Q ≪ P + Q :=
  add_comm Q P ▸ Measure.AbsolutelyContinuous.rfl.add_right P

private lemma norm_sq_eq_integral_sq {P : Measure 𝒳} (f : Lp ℝ 2 P) :
    ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- For finite measures $P$ and $Q$, the squared quadratic-mean remainder integrand in
`dqmRemainderSq P Q t g` is integrable with respect to $P + Q$. -/
theorem integrable_dqmIntegrand (P Q : Measure 𝒳) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (t : ℝ) (g : Lp ℝ 2 P) :
    Integrable
      (fun x ↦ (√((Q.rnDeriv (P + Q) x).toReal) - √((P.rnDeriv (P + Q) x).toReal) -
        (t / 2) * g x * √((P.rnDeriv (P + Q) x).toReal)) ^ 2)
      (P + Q) := by
  let μ := P + Q
  have hPμ : P ≪ μ := ac_add_left P Q
  have hP_int : Integrable (fun x ↦ (P.rnDeriv μ x).toReal) μ :=
    integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top P Set.univ))
  have hQ_int : Integrable (fun x ↦ (Q.rnDeriv μ x).toReal) μ :=
    integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top Q Set.univ))
  have hgP_int : Integrable (fun x ↦ (P.rnDeriv μ x).toReal * g x ^ 2) μ :=
    (integrable_toReal_rnDeriv_mul_iff hPμ).mpr (Lp.memLp g).integrable_sq
  have h_dom : Integrable
      (fun x ↦ 3 * (Q.rnDeriv μ x).toReal + 3 * (P.rnDeriv μ x).toReal +
        (3 * (t / 2) ^ 2) * ((P.rnDeriv μ x).toReal * g x ^ 2)) μ :=
    ((hQ_int.const_mul 3).add (hP_int.const_mul 3)).add (hgP_int.const_mul (3 * (t / 2) ^ 2))
  refine h_dom.mono' ?_ (ae_of_all _ fun x ↦ ?_)
  · have hg_meas : Measurable (g : 𝒳 → ℝ) := g.val.measurable
    have hp_meas : Measurable (fun x ↦ √((P.rnDeriv μ x).toReal)) :=
      Real.continuous_sqrt.measurable.comp (Measure.measurable_rnDeriv P μ).ennreal_toReal
    have hq_meas : Measurable (fun x ↦ √((Q.rnDeriv μ x).toReal)) :=
      Real.continuous_sqrt.measurable.comp (Measure.measurable_rnDeriv Q μ).ennreal_toReal
    exact (((hq_meas.sub hp_meas).sub
      ((measurable_const.mul hg_meas).mul hp_meas)).pow_const 2).aestronglyMeasurable
  · set q := √((Q.rnDeriv μ x).toReal)
    set p := √((P.rnDeriv μ x).toReal)
    set c := (t / 2) * g x * p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hq2 : q ^ 2 = (Q.rnDeriv μ x).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
    have hp2 : p ^ 2 = (P.rnDeriv μ x).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
    have hc2 : c ^ 2 = (t / 2) ^ 2 * ((P.rnDeriv μ x).toReal * g x ^ 2) := by
      calc c ^ 2 = (t / 2) ^ 2 * g x ^ 2 * p ^ 2 := by ring
        _ = (t / 2) ^ 2 * ((P.rnDeriv μ x).toReal * g x ^ 2) := by rw [hp2]; ring
    nlinarith [sq_nonneg (q + p), sq_nonneg (q + c), sq_nonneg (p - c), hq2, hp2, hc2]

/-- Dominated reference-measure invariance of `dqmRemainderSq`: for any $\sigma$-finite measure
$\nu$ dominating finite measures $P$ and $Q$, `dqmRemainderSq P Q t g` equals the quadratic-mean
remainder integral computed with respect to $\nu$-densities. -/
theorem dqmRemainderSq_eq_integral_of_ac {P Q : Measure 𝒳} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {ν : Measure 𝒳} [SigmaFinite ν] (hP : P ≪ ν) (hQ : Q ≪ ν) (t : ℝ) (g : Lp ℝ 2 P) :
    dqmRemainderSq P Q t g =
      ∫ x, (√((Q.rnDeriv ν x).toReal) - √((P.rnDeriv ν x).toReal) -
        (t / 2) * g x * √((P.rnDeriv ν x).toReal)) ^ 2 ∂ν := by
  let μ := P + Q
  have hμν : μ ≪ ν := hP.add_left hQ
  have hPμ : P ≪ μ := ac_add_left P Q
  have hQμ : Q ≪ μ := ac_add_right P Q
  rw [dqmRemainderSq_def]
  change ∫ x, (√((Q.rnDeriv μ x).toReal) - √((P.rnDeriv μ x).toReal) -
    (t / 2) * g x * √((P.rnDeriv μ x).toReal)) ^ 2 ∂μ = _
  rw [← integral_toReal_rnDeriv_mul hμν]
  refine integral_congr_ae ?_
  have hP_chain : P.rnDeriv μ * μ.rnDeriv ν =ᵐ[ν] P.rnDeriv ν :=
    Measure.rnDeriv_mul_rnDeriv hPμ
  have hQ_chain : Q.rnDeriv μ * μ.rnDeriv ν =ᵐ[ν] Q.rnDeriv ν :=
    Measure.rnDeriv_mul_rnDeriv hQμ
  have hP_lt : ∀ᵐ x ∂ν, μ.rnDeriv ν x ≠ 0 → P.rnDeriv μ x < ⊤ :=
    Measure.ae_rnDeriv_ne_zero_imp_of_ae ν (Measure.rnDeriv_lt_top P μ)
  have hQ_lt : ∀ᵐ x ∂ν, μ.rnDeriv ν x ≠ 0 → Q.rnDeriv μ x < ⊤ :=
    Measure.ae_rnDeriv_ne_zero_imp_of_ae ν (Measure.rnDeriv_lt_top Q μ)
  filter_upwards [hP_chain, hQ_chain, Measure.rnDeriv_lt_top μ ν, hP_lt, hQ_lt] with
    x hPx hQx _ _ _
  simp only [Pi.mul_apply] at hPx hQx
  by_cases h0 : μ.rnDeriv ν x = 0
  · rw [h0, mul_zero] at hPx hQx
    simp [h0, ← hPx, ← hQx]
  · have hP_toReal : (P.rnDeriv ν x).toReal = (P.rnDeriv μ x).toReal * (μ.rnDeriv ν x).toReal := by
      rw [← hPx, ENNReal.toReal_mul]
    have hQ_toReal : (Q.rnDeriv ν x).toReal = (Q.rnDeriv μ x).toReal * (μ.rnDeriv ν x).toReal := by
      rw [← hQx, ENNReal.toReal_mul]
    rw [hP_toReal, hQ_toReal, Real.sqrt_mul ENNReal.toReal_nonneg,
      Real.sqrt_mul ENNReal.toReal_nonneg]
    set r := √((μ.rnDeriv ν x).toReal)
    have hr2 : r ^ 2 = (μ.rnDeriv ν x).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
    calc (μ.rnDeriv ν x).toReal *
          (√((Q.rnDeriv μ x).toReal) - √((P.rnDeriv μ x).toReal) -
            (t / 2) * g x * √((P.rnDeriv μ x).toReal)) ^ 2
        = r ^ 2 *
          (√((Q.rnDeriv μ x).toReal) - √((P.rnDeriv μ x).toReal) -
            (t / 2) * g x * √((P.rnDeriv μ x).toReal)) ^ 2 := by rw [hr2]
      _ = (√((Q.rnDeriv μ x).toReal) * r - √((P.rnDeriv μ x).toReal) * r -
            (t / 2) * g x * (√((P.rnDeriv μ x).toReal) * r)) ^ 2 := by ring

/-- Differentiability in quadratic mean (DQM) of a one-parameter path `P_path : ℝ → Measure 𝒳`
at $t = 0$ with base probability measure $P$ and score $g \in L^2(P)$: $P_0 = P$, $P_t$ is a
probability measure in a neighborhood of $0$, and $t^{-2}\,\mathrm{dqmRemainderSq}(P,P_t,t,g)
\to 0$ as $t \to 0$ with $t \neq 0$. -/
@[nolint unusedArguments]
def HasDQMScoreAt (P_path : ℝ → Measure 𝒳) (P : Measure 𝒳) [IsProbabilityMeasure P]
    (g : Lp ℝ 2 P) : Prop :=
  P_path 0 = P ∧
    (∀ᶠ t in 𝓝 0, IsProbabilityMeasure (P_path t)) ∧
    Tendsto (fun t ↦ t⁻¹ ^ 2 * dqmRemainderSq P (P_path t) t g) (𝓝[≠] 0) (𝓝 0)

/-- Definitional equality for `HasDQMScoreAt`. -/
lemma hasDQMScoreAt_def (P_path : ℝ → Measure 𝒳) (P : Measure 𝒳) [IsProbabilityMeasure P]
    (g : Lp ℝ 2 P) :
    HasDQMScoreAt P_path P g =
      (P_path 0 = P ∧
        (∀ᶠ t in 𝓝 0, IsProbabilityMeasure (P_path t)) ∧
        Tendsto (fun t ↦ t⁻¹ ^ 2 * dqmRemainderSq P (P_path t) t g) (𝓝[≠] 0) (𝓝 0)) :=
  rfl

/-- Unfolding equivalence for `HasDQMScoreAt`. -/
@[simp, grind =]
theorem hasDQMScoreAt_iff {P_path : ℝ → Measure 𝒳} {P : Measure 𝒳} [IsProbabilityMeasure P]
    {g : Lp ℝ 2 P} :
    HasDQMScoreAt P_path P g ↔
      P_path 0 = P ∧
        (∀ᶠ t in 𝓝 0, IsProbabilityMeasure (P_path t)) ∧
        Tendsto (fun t ↦ t⁻¹ ^ 2 * dqmRemainderSq P (P_path t) t g) (𝓝[≠] 0) (𝓝 0) :=
  Iff.rfl

private lemma dqmRemainderSq_smul (P Q : Measure 𝒳) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (s c : ℝ) (g : Lp ℝ 2 P) :
    dqmRemainderSq P Q s (c • g) = dqmRemainderSq P Q (c * s) g := by
  let μ := P + Q
  rw [dqmRemainderSq_def, dqmRemainderSq_def]
  refine integral_congr_ae ?_
  have hsmul : ∀ᵐ x ∂μ, P.rnDeriv μ x ≠ 0 → (c • g) x = c * g x :=
    Measure.ae_rnDeriv_ne_zero_imp_of_ae μ (Lp.coeFn_smul c g)
  filter_upwards [hsmul] with x hx
  by_cases h0 : P.rnDeriv μ x = 0
  · change (√((Q.rnDeriv μ x).toReal) - √((P.rnDeriv μ x).toReal) -
        (s / 2) * (c • g) x * √((P.rnDeriv μ x).toReal)) ^ 2 =
      (√((Q.rnDeriv μ x).toReal) - √((P.rnDeriv μ x).toReal) -
        (c * s / 2) * g x * √((P.rnDeriv μ x).toReal)) ^ 2
    simp [h0]
  · have hcx : (c • g) x = c * g x := hx h0
    change (√((Q.rnDeriv μ x).toReal) - √((P.rnDeriv μ x).toReal) -
        (s / 2) * (c • g) x * √((P.rnDeriv μ x).toReal)) ^ 2 =
      (√((Q.rnDeriv μ x).toReal) - √((P.rnDeriv μ x).toReal) -
        (c * s / 2) * g x * √((P.rnDeriv μ x).toReal)) ^ 2
    rw [hcx]
    ring

/-- The constant path $t \mapsto P$ is differentiable in quadratic mean at $P$ with score $0$. -/
theorem HasDQMScoreAt.const (P : Measure 𝒳) [IsProbabilityMeasure P] :
    HasDQMScoreAt (fun _ ↦ P) P 0 := by
  refine ⟨rfl, Eventually.of_forall fun _ ↦ inferInstance, ?_⟩
  have hzero : ∀ t : ℝ, t⁻¹ ^ 2 * dqmRemainderSq P P t 0 = 0 := by
    intro t
    have h0 : dqmRemainderSq P P t 0 = dqmRemainderSq P P (0 * t) 0 := by
      simpa using dqmRemainderSq_smul P P t 0 (0 : Lp ℝ 2 P)
    rw [h0, zero_mul, dqmRemainderSq_self_zero, mul_zero]
  simp_rw [hzero]
  exact tendsto_const_nhds

/-- Linear reparametrization of a DQM path: if $t \mapsto P_t$ has DQM score $g$ at $P$, then
$s \mapsto P_{cs}$ has DQM score $c g$ at $P$ for every $c \in \mathbb{R}$. -/
theorem HasDQMScoreAt.reparam {P_path : ℝ → Measure 𝒳} {P : Measure 𝒳} [IsProbabilityMeasure P]
    {g : Lp ℝ 2 P} (h : HasDQMScoreAt P_path P g) (c : ℝ) :
    HasDQMScoreAt (fun s ↦ P_path (c * s)) P (c • g) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_mul, zero_smul, h.1]
    exact HasDQMScoreAt.const P
  · obtain ⟨h0, hprob, hlim⟩ := h
    have hcont : Continuous (fun s : ℝ ↦ c * s) := continuous_const.mul continuous_id
    have hlim_nhds0 : Tendsto (fun s : ℝ ↦ c * s) (𝓝 0) (𝓝 0) := by
      simpa using hcont.tendsto 0
    have hprob' : ∀ᶠ s in 𝓝 0, IsProbabilityMeasure (P_path (c * s)) :=
      hlim_nhds0.eventually hprob
    refine ⟨by simp [h0], hprob', ?_⟩
    have hmap : Tendsto (fun s : ℝ ↦ c * s) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_nhdsWithin_of_tendsto_nhds hlim_nhds0)
        (eventually_nhdsWithin_of_forall fun s hs ↦ mul_ne_zero hc hs)
    have hcomp : Tendsto
        (fun s ↦ c ^ 2 * ((c * s)⁻¹ ^ 2 * dqmRemainderSq P (P_path (c * s)) (c * s) g))
        (𝓝[≠] 0) (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using (hlim.comp hmap).const_mul (c ^ 2)
    refine hcomp.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hprob', self_mem_nhdsWithin] with s hs_prob hs_ne
    have : IsProbabilityMeasure (P_path (c * s)) := hs_prob
    have hs0 : s ≠ 0 := hs_ne
    rw [dqmRemainderSq_smul P (P_path (c * s)) s c g]
    field_simp [hc, hs0]

/-- Uniqueness of the DQM score in $L^2(P)$: any two DQM scores of the same path at $P$ are
equal. -/
theorem HasDQMScoreAt.unique {P_path : ℝ → Measure 𝒳} {P : Measure 𝒳} [IsProbabilityMeasure P]
    {g₁ g₂ : Lp ℝ 2 P} (h₁ : HasDQMScoreAt P_path P g₁) (h₂ : HasDQMScoreAt P_path P g₂) :
    g₁ = g₂ := by
  have hbound : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      ‖g₁ - g₂‖ ^ 2 ≤
        8 * (t⁻¹ ^ 2 * dqmRemainderSq P (P_path t) t g₁) +
          8 * (t⁻¹ ^ 2 * dqmRemainderSq P (P_path t) t g₂) := by
    filter_upwards [nhdsWithin_le_nhds h₁.2.1, self_mem_nhdsWithin] with t ht_prob ht_ne
    have : IsProbabilityMeasure (P_path t) := ht_prob
    let Q := P_path t
    let μ := P + Q
    have hPμ : P ≪ μ := ac_add_left P Q
    have hdiff_int : Integrable (fun x ↦ (P.rnDeriv μ x).toReal * (g₁ - g₂) x ^ 2) μ :=
      (integrable_toReal_rnDeriv_mul_iff hPμ).mpr (Lp.memLp (g₁ - g₂)).integrable_sq
    have hsub_ae : ∀ᵐ x ∂μ, P.rnDeriv μ x ≠ 0 → (g₁ - g₂) x = g₁ x - g₂ x :=
      Measure.ae_rnDeriv_ne_zero_imp_of_ae μ (Lp.coeFn_sub g₁ g₂)
    let f₁ : 𝒳 → ℝ := fun x ↦
      2 * (√((Q.rnDeriv μ x).toReal) - √((P.rnDeriv μ x).toReal) -
        (t / 2) * g₁ x * √((P.rnDeriv μ x).toReal)) ^ 2
    let f₂ : 𝒳 → ℝ := fun x ↦
      2 * (√((Q.rnDeriv μ x).toReal) - √((P.rnDeriv μ x).toReal) -
        (t / 2) * g₂ x * √((P.rnDeriv μ x).toReal)) ^ 2
    have hp_ineq : ∀ᵐ x ∂μ,
        (t ^ 2 / 4) * ((P.rnDeriv μ x).toReal * (g₁ - g₂) x ^ 2) ≤ f₁ x + f₂ x := by
      filter_upwards [hsub_ae] with x hx
      dsimp only [f₁, f₂]
      by_cases h0 : P.rnDeriv μ x = 0
      · have h0r : (P.rnDeriv μ x).toReal = 0 := by simp [h0]
        rw [h0r, zero_mul, mul_zero]
        positivity
      · rw [hx h0]
        set q := √((Q.rnDeriv μ x).toReal)
        set p := √((P.rnDeriv μ x).toReal)
        set r₁ := q - p - (t / 2) * g₁ x * p
        set r₂ := q - p - (t / 2) * g₂ x * p
        have hp2 : p ^ 2 = (P.rnDeriv μ x).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
        have hr_diff : r₂ - r₁ = (t / 2) * (g₁ x - g₂ x) * p := by dsimp [r₁, r₂]; ring
        have h_lhs : (t ^ 2 / 4) * ((P.rnDeriv μ x).toReal * (g₁ x - g₂ x) ^ 2) =
            (r₂ - r₁) ^ 2 := by rw [hr_diff, ← hp2]; ring
        rw [h_lhs]
        nlinarith [sq_nonneg (r₁ + r₂)]
    have hint₁ : Integrable f₁ μ := (integrable_dqmIntegrand P Q t g₁).const_mul 2
    have hint₂ : Integrable f₂ μ := (integrable_dqmIntegrand P Q t g₂).const_mul 2
    have hint_le : ∫ x, (t ^ 2 / 4) * ((P.rnDeriv μ x).toReal * (g₁ - g₂) x ^ 2) ∂μ ≤
        ∫ x, (f₁ x + f₂ x) ∂μ :=
      integral_mono_ae (hdiff_int.const_mul (t ^ 2 / 4)) (hint₁.add hint₂) hp_ineq
    rw [integral_const_mul, integral_toReal_rnDeriv_mul hPμ, ← norm_sq_eq_integral_sq,
      integral_add hint₁ hint₂] at hint_le
    have hf₁_int : ∫ x, f₁ x ∂μ = 2 * dqmRemainderSq P Q t g₁ := integral_const_mul 2 _
    have hf₂_int : ∫ x, f₂ x ∂μ = 2 * dqmRemainderSq P Q t g₂ := integral_const_mul 2 _
    rw [hf₁_int, hf₂_int] at hint_le
    have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ 4 * t⁻¹ ^ 2)
    have ht0 : t ≠ 0 := ht_ne
    have hcancel : (4 * t⁻¹ ^ 2) * ((t ^ 2 / 4) * ‖g₁ - g₂‖ ^ 2) = ‖g₁ - g₂‖ ^ 2 := by
      field_simp [ht0]
    linarith
  have hlim_rhs : Tendsto
      (fun t ↦ 8 * (t⁻¹ ^ 2 * dqmRemainderSq P (P_path t) t g₁) +
        8 * (t⁻¹ ^ 2 * dqmRemainderSq P (P_path t) t g₂))
      (𝓝[≠] 0) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (h₁.2.2.const_mul 8).add (h₂.2.2.const_mul 8)
  have hle0 : ‖g₁ - g₂‖ ^ 2 ≤ 0 := ge_of_tendsto hlim_rhs hbound
  have hnorm0 : ‖g₁ - g₂‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Under DQM differentiability at $P$, the $P_t$-mass of the singular set where the Radon–Nikodym
derivative $\mathrm{d}P/\mathrm{d}(P + P_t)$ vanishes is $o(t^2)$ as $t \to 0$. -/
theorem HasDQMScoreAt.tendsto_singular_mass {P_path : ℝ → Measure 𝒳} {P : Measure 𝒳}
    [IsProbabilityMeasure P] {g : Lp ℝ 2 P} (h : HasDQMScoreAt P_path P g) :
    Tendsto
      (fun t ↦ t⁻¹ ^ 2 * (P_path t).real {x | (P.rnDeriv (P + P_path t) x).toReal = 0})
      (𝓝[≠] 0) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.2.2 ?_ ?_
  · exact Eventually.of_forall fun t ↦ mul_nonneg (sq_nonneg _) measureReal_nonneg
  · filter_upwards [nhdsWithin_le_nhds h.2.1] with t ht_prob
    have : IsProbabilityMeasure (P_path t) := ht_prob
    let Q := P_path t
    let μ := P + Q
    let S : Set 𝒳 := {x | (P.rnDeriv μ x).toReal = 0}
    have hS : MeasurableSet S :=
      measurableSet_eq_fun (Measure.measurable_rnDeriv P μ).ennreal_toReal measurable_const
    have hQμ : Q ≪ μ := ac_add_right P Q
    have hQ_int : Integrable (S.indicator fun x ↦ (Q.rnDeriv μ x).toReal) μ :=
      (integrableOn_univ.mp
        (Measure.integrableOn_toReal_rnDeriv (measure_ne_top Q Set.univ))).indicator hS
    have hle_pt : ∀ x : 𝒳,
        S.indicator (fun y ↦ (Q.rnDeriv μ y).toReal) x ≤
          (√((Q.rnDeriv μ x).toReal) - √((P.rnDeriv μ x).toReal) -
            (t / 2) * g x * √((P.rnDeriv μ x).toReal)) ^ 2 := by
      intro x
      by_cases hx : x ∈ S
      · have hx0 : (P.rnDeriv μ x).toReal = 0 := hx
        rw [Set.indicator_of_mem hx, hx0, Real.sqrt_zero, mul_zero, sub_zero, sub_zero,
          Real.sq_sqrt ENNReal.toReal_nonneg]
      · rw [Set.indicator_of_notMem hx]
        exact sq_nonneg _
    have hint_le := integral_mono hQ_int (integrable_dqmIntegrand P Q t g) hle_pt
    rw [integral_indicator hS, Measure.setIntegral_toReal_rnDeriv hQμ S] at hint_le
    exact mul_le_mul_of_nonneg_left hint_le (sq_nonneg _)

private lemma dqm_integral_le_of_pos {P_path : ℝ → Measure 𝒳} {P : Measure 𝒳}
    [IsProbabilityMeasure P] {g : Lp ℝ 2 P} (h : HasDQMScoreAt P_path P g) {δ : ℝ} (hδ : 0 < δ) :
    ∫ x, g x ∂P ≤ δ := by
  set I := ∫ x, g x ∂P
  have hlim_pos : Tendsto (fun t ↦ t⁻¹ ^ 2 * dqmRemainderSq P (P_path t) t g) (𝓝[>] 0) (𝓝 0) :=
    h.2.2.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  have h_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      I ≤ δ + δ⁻¹ * (t⁻¹ ^ 2 * dqmRemainderSq P (P_path t) t g) := by
    filter_upwards [nhdsWithin_le_nhds h.2.1, self_mem_nhdsWithin] with t ht_prob ht_pos
    have : IsProbabilityMeasure (P_path t) := ht_prob
    have ht_gt : 0 < t := ht_pos
    let Q := P_path t
    let μ := P + Q
    have hPμ : P ≪ μ := ac_add_left P Q
    have hQμ : Q ≪ μ := ac_add_right P Q
    have hP_int : Integrable (fun x ↦ (P.rnDeriv μ x).toReal) μ :=
      integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top P Set.univ))
    have hQ_int : Integrable (fun x ↦ (Q.rnDeriv μ x).toReal) μ :=
      integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top Q Set.univ))
    have hgP_int : Integrable (fun x ↦ (P.rnDeriv μ x).toReal * g x) μ :=
      (integrable_toReal_rnDeriv_mul_iff hPμ).mpr ((Lp.memLp g).integrable one_le_two)
    have hr_int := integrable_dqmIntegrand P Q t g
    have hp_ineq : ∀ x : 𝒳,
        δ * t * (t * ((P.rnDeriv μ x).toReal * g x) -
            ((Q.rnDeriv μ x).toReal - (P.rnDeriv μ x).toReal)) ≤
          δ ^ 2 * t ^ 2 * (P.rnDeriv μ x).toReal +
            (√((Q.rnDeriv μ x).toReal) - √((P.rnDeriv μ x).toReal) -
              (t / 2) * g x * √((P.rnDeriv μ x).toReal)) ^ 2 := by
      intro x
      set q := √((Q.rnDeriv μ x).toReal)
      set p := √((P.rnDeriv μ x).toReal)
      set s := (1 / 2 : ℝ) * g x * p
      set r := q - p - t * s
      have hq2 : (Q.rnDeriv μ x).toReal = q ^ 2 := (Real.sq_sqrt ENNReal.toReal_nonneg).symm
      have hp2 : (P.rnDeriv μ x).toReal = p ^ 2 := (Real.sq_sqrt ENNReal.toReal_nonneg).symm
      have hgp : (P.rnDeriv μ x).toReal * g x = 2 * p * s := by rw [hp2]; dsimp [s]; ring
      have hq_exp : q = p + t * s + r := by dsimp [r]; ring
      have hr_eq : (√((Q.rnDeriv μ x).toReal) - √((P.rnDeriv μ x).toReal) -
          (t / 2) * g x * √((P.rnDeriv μ x).toReal)) ^ 2 = r ^ 2 := by dsimp [r, s, q, p]; ring
      rw [hgp, hq2, hp2, hr_eq, hq_exp]
      have hpos_dt : 0 ≤ δ * t * (t * s + r) ^ 2 := by positivity
      nlinarith [sq_nonneg (δ * t * p + r), hpos_dt]
    let dQP : 𝒳 → ℝ := fun x ↦ (Q.rnDeriv μ x).toReal - (P.rnDeriv μ x).toReal
    have hdQP : Integrable dQP μ := hQ_int.sub hP_int
    have htgP : Integrable (fun x ↦ t * ((P.rnDeriv μ x).toReal * g x)) μ := hgP_int.const_mul t
    let lhs₁ := fun x ↦ δ * t * (t * ((P.rnDeriv μ x).toReal * g x) - dQP x)
    let rhs₁ := fun x ↦ δ ^ 2 * t ^ 2 * (P.rnDeriv μ x).toReal +
      (√((Q.rnDeriv μ x).toReal) - √((P.rnDeriv μ x).toReal) -
        (t / 2) * g x * √((P.rnDeriv μ x).toReal)) ^ 2
    have hint : ∫ x, lhs₁ x ∂μ ≤ ∫ x, rhs₁ x ∂μ :=
      integral_mono ((htgP.sub hdQP).const_mul (δ * t))
        ((hP_int.const_mul (δ ^ 2 * t ^ 2)).add hr_int) hp_ineq
    dsimp only [lhs₁, rhs₁] at hint
    rw [integral_const_mul, integral_sub htgP hdQP, integral_const_mul,
      integral_toReal_rnDeriv_mul hPμ, integral_sub hQ_int hP_int,
      Measure.integral_toReal_rnDeriv hQμ, Measure.integral_toReal_rnDeriv hPμ,
      probReal_univ, probReal_univ, sub_self, sub_zero,
      integral_add (hP_int.const_mul (δ ^ 2 * t ^ 2)) hr_int, integral_const_mul,
      Measure.integral_toReal_rnDeriv hPμ, probReal_univ, mul_one] at hint
    change δ * t * (t * I) ≤ δ ^ 2 * t ^ 2 + dqmRemainderSq P Q t g at hint
    have hdiv : 0 < δ⁻¹ * t⁻¹ ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hint hdiv.le
    have h1 : (δ⁻¹ * t⁻¹ ^ 2) * (δ * t * (t * I)) = I := by field_simp [hδ.ne', ht_gt.ne']
    have h2 : (δ⁻¹ * t⁻¹ ^ 2) * (δ ^ 2 * t ^ 2 + dqmRemainderSq P Q t g) =
        δ + δ⁻¹ * (t⁻¹ ^ 2 * dqmRemainderSq P Q t g) := by field_simp [hδ.ne', ht_gt.ne']
    linarith
  have hlim₁ : Tendsto (fun t ↦ δ + δ⁻¹ * (t⁻¹ ^ 2 * dqmRemainderSq P (P_path t) t g))
      (𝓝[>] 0) (𝓝 δ) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hlim_pos.const_mul δ⁻¹)
  exact ge_of_tendsto hlim₁ h_ev

/-- Every DQM score at a probability measure $P$ has expectation zero under $P$. -/
theorem HasDQMScoreAt.integral_eq_zero {P_path : ℝ → Measure 𝒳} {P : Measure 𝒳}
    [IsProbabilityMeasure P] {g : Lp ℝ 2 P} (h : HasDQMScoreAt P_path P g) :
    ∫ x, g x ∂P = 0 := by
  have hle : ∫ x, g x ∂P ≤ 0 :=
    le_of_forall_pos_le_add fun δ hδ ↦ by linarith [dqm_integral_le_of_pos h hδ]
  have hneg_dqm : HasDQMScoreAt (fun s ↦ P_path ((-1 : ℝ) * s)) P ((-1 : ℝ) • g) :=
    h.reparam (-1)
  have hneg_le : ∫ x, ((-1 : ℝ) • g) x ∂P ≤ 0 :=
    le_of_forall_pos_le_add fun δ hδ ↦ by linarith [dqm_integral_le_of_pos hneg_dqm hδ]
  rw [integral_congr_ae (Lp.coeFn_smul (-1 : ℝ) g)] at hneg_le
  change ∫ x, (-1 : ℝ) • g x ∂P ≤ 0 at hneg_le
  rw [integral_smul, neg_one_smul] at hneg_le
  linarith

/-- Every DQM score at a probability measure $P$ belongs to `zeroMeanL2 P`. -/
theorem HasDQMScoreAt.mem_zeroMeanL2 {P_path : ℝ → Measure 𝒳} {P : Measure 𝒳}
    [IsProbabilityMeasure P] {g : Lp ℝ 2 P} (h : HasDQMScoreAt P_path P g) :
    g ∈ zeroMeanL2 P :=
  mem_zeroMeanL2_iff.mpr h.integral_eq_zero

/-- Differentiability in quadratic mean of a path `P_path` at $P$ within a statistical model
$M$: $P_t \in M$ eventually near $0$, and `HasDQMScoreAt P_path P g` holds. -/
def HasModelDQMScoreAt (M : Set (Measure 𝒳)) (P_path : ℝ → Measure 𝒳) (P : Measure 𝒳)
    [IsProbabilityMeasure P] (g : Lp ℝ 2 P) : Prop :=
  (∀ᶠ t in 𝓝 0, P_path t ∈ M) ∧ HasDQMScoreAt P_path P g

/-- Definitional equality for `HasModelDQMScoreAt`. -/
lemma hasModelDQMScoreAt_def (M : Set (Measure 𝒳)) (P_path : ℝ → Measure 𝒳) (P : Measure 𝒳)
    [IsProbabilityMeasure P] (g : Lp ℝ 2 P) :
    HasModelDQMScoreAt M P_path P g =
      ((∀ᶠ t in 𝓝 0, P_path t ∈ M) ∧ HasDQMScoreAt P_path P g) :=
  rfl

/-- Unfolding equivalence for `HasModelDQMScoreAt`. -/
@[simp, grind =]
theorem hasModelDQMScoreAt_iff {M : Set (Measure 𝒳)} {P_path : ℝ → Measure 𝒳} {P : Measure 𝒳}
    [IsProbabilityMeasure P] {g : Lp ℝ 2 P} :
    HasModelDQMScoreAt M P_path P g ↔
      (∀ᶠ t in 𝓝 0, P_path t ∈ M) ∧ HasDQMScoreAt P_path P g :=
  Iff.rfl

/-- Monotonicity of `HasModelDQMScoreAt` under enlarging the ambient model $M$. -/
theorem HasModelDQMScoreAt.mono {M M' : Set (Measure 𝒳)} {P_path : ℝ → Measure 𝒳}
    {P : Measure 𝒳} [IsProbabilityMeasure P] {g : Lp ℝ 2 P}
    (h : HasModelDQMScoreAt M P_path P g) (hsub : M ⊆ M') :
    HasModelDQMScoreAt M' P_path P g :=
  ⟨h.1.mono fun _ ht ↦ hsub ht, h.2⟩

end DQMScore

end MeasureTheory
