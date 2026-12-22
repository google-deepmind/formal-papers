module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Statistics.TimeSeries.RhoMixing
public import Mathlib.Probability.IdentDistrib

import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Partial-Sum Variance and Ibragimov Slow Variation under $\rho$-Mixing

This module develops the variance asymptotics of partial sums $S_n = \sum_{i=1}^n X_i$ for
strictly stationary $L^2$ discrete-time processes under $\rho$-mixing (centeredness is not needed
for the variance bounds; `ProbabilityTheory.integral_shiftedPartialSum_eq_zero` records zero mean
when $\mathbb{E}[X_0] = 0$):

- Block decomposition and two-block / $k$-block variance perturbation bounds via maximal
  correlation (`ProbabilityTheory.partialSumStd_add_le`,
  `ProbabilityTheory.two_block_variance_bounds`,
  `ProbabilityTheory.variance_separated_blocks_sub_le`).
- Ibragimov's variance growth and slow-variation theorem: when $\mathrm{Var}_\mu(S_n) \to \infty$,
  we have $\mathrm{Var}_\mu(S_n) > 0$ for all $n \ge 1$ (without needing $\rho$-mixing); assuming
  in addition that $X$ is $\rho$-mixing yields
  $\mathrm{Var}_\mu(S_{kn}) / \mathrm{Var}_\mu(S_n) \to k$ for all $k \ge 1$, asymptotic
  monotonicity $(1 - \varepsilon)\mathrm{Var}_\mu(S_m) \le \mathrm{Var}_\mu(S_n)$, and slow
  variation of $h(x) = \mathrm{Var}_\mu(S_{\lfloor x \rfloor_+}) / x$ at $+\infty$.

## Main declarations

- `ProbabilityTheory.shiftedPartialSum`, `ProbabilityTheory.partialSum`,
  `ProbabilityTheory.partialSumStd`: shifted partial sums $S_n(m)$, unshifted partial sums
  $S_n$, and standard deviations $\sigma_n = \sqrt{\mathrm{Var}_\mu(S_n)}$.
- `ProbabilityTheory.partialSumStd_add_le`, `ProbabilityTheory.abs_partialSumStd_add_sub_le`,
  `ProbabilityTheory.two_block_variance_bounds`,
  `ProbabilityTheory.variance_separated_blocks_sub_le`: subadditivity and separated-block
  variance approximations.
- `ProbabilityTheory.ibragimov_variance_pos`, `ProbabilityTheory.ibragimov_variance_ratio_mul_nat`,
  `ProbabilityTheory.ibragimov_variance_almost_mono`,
  `ProbabilityTheory.ibragimov_isSlowlyVarying_variance_div`: Ibragimov's variance theorem.

## References

* Muneya Matsui, *Can we further improve the central limit theorem for stationary $ρ$-mixing
  sequences $?$*, arXiv:2609.04638 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

section PartialSums

variable {Ω : Type*}

/-- Shifted partial sum $S_n(m) = \sum_{i = m + 1}^{m + n} X_i$ of length `n` starting after
integer index `m`. -/
@[expose]
def shiftedPartialSum (X : ℤ → Ω → ℝ) (m : ℤ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.Icc (m + 1) (m + (n : ℤ)), X i ω

/-- Partial sum $S_n = \sum_{i = 1}^n X_i$ of length `n`. -/
@[expose]
def partialSum (X : ℤ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  shiftedPartialSum X 0 n ω

/-- Standard deviation $\sigma_n = \sqrt{\mathrm{Var}_\mu(S_n)}$ of the `n`-th partial sum. -/
@[expose]
noncomputable def partialSumStd [MeasurableSpace Ω] (X : ℤ → Ω → ℝ) (μ : Measure Ω) (n : ℕ) : ℝ :=
  Real.sqrt Var[partialSum X n; μ]

@[simp]
lemma shiftedPartialSum_apply (X : ℤ → Ω → ℝ) (m : ℤ) (n : ℕ) (ω : Ω) :
    shiftedPartialSum X m n ω = ∑ i ∈ Finset.Icc (m + 1) (m + (n : ℤ)), X i ω := rfl

@[simp]
lemma partialSum_apply (X : ℤ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    partialSum X n ω = shiftedPartialSum X 0 n ω := rfl

lemma partialSumStd_def [MeasurableSpace Ω] (X : ℤ → Ω → ℝ) (μ : Measure Ω) (n : ℕ) :
    partialSumStd X μ n = Real.sqrt Var[partialSum X n; μ] := rfl

@[simp]
lemma shiftedPartialSum_zero (X : ℤ → Ω → ℝ) (m : ℤ) : shiftedPartialSum X m 0 = 0 := by
  ext ω; simp

@[simp]
lemma partialSum_zero (X : ℤ → Ω → ℝ) : partialSum X 0 = 0 :=
  shiftedPartialSum_zero X 0

@[simp]
lemma partialSumStd_zero [MeasurableSpace Ω] (X : ℤ → Ω → ℝ) (μ : Measure Ω) :
    partialSumStd X μ 0 = 0 := by
  simp [partialSumStd_def]

lemma partialSumStd_nonneg [MeasurableSpace Ω] (X : ℤ → Ω → ℝ) (μ : Measure Ω) (n : ℕ) :
    0 ≤ partialSumStd X μ n :=
  Real.sqrt_nonneg _

lemma sq_partialSumStd [MeasurableSpace Ω] (X : ℤ → Ω → ℝ) (μ : Measure Ω) (n : ℕ) :
    partialSumStd X μ n ^ 2 = Var[partialSum X n; μ] :=
  Real.sq_sqrt (variance_nonneg _ μ)

/-- Decomposition of a shifted partial sum of length `m + n` into consecutive blocks of lengths `m`
and `n`. -/
lemma shiftedPartialSum_add (X : ℤ → Ω → ℝ) (k : ℤ) (m n : ℕ) (ω : Ω) :
    shiftedPartialSum X k (m + n) ω =
      shiftedPartialSum X k m ω + shiftedPartialSum X (k + (m : ℤ)) n ω := by
  simp only [shiftedPartialSum_apply]
  have hunion : Finset.Icc (k + 1) (k + ((m + n : ℕ) : ℤ)) =
      Finset.Icc (k + 1) (k + (m : ℤ)) ∪
        Finset.Icc (k + (m : ℤ) + 1) (k + (m : ℤ) + (n : ℤ)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union]; push_cast; omega
  have hdisj : Disjoint (Finset.Icc (k + 1) (k + (m : ℤ)))
      (Finset.Icc (k + (m : ℤ) + 1) (k + (m : ℤ) + (n : ℤ))) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_Icc] at hi1 hi2
    omega
  rw [hunion, Finset.sum_union hdisj]

lemma measurable_shiftedPartialSum [MeasurableSpace Ω] {X : ℤ → Ω → ℝ}
    (hX : ∀ t : ℤ, Measurable (X t)) (m : ℤ) (n : ℕ) :
    Measurable (shiftedPartialSum X m n) :=
  Finset.measurable_sum _ fun i _ ↦ hX i

lemma measurable_pastSigma_shiftedPartialSum {X : ℤ → Ω → ℝ} (m : ℤ) (n : ℕ) :
    Measurable[pastSigma X (m + (n : ℤ))] (shiftedPartialSum X m n) :=
  measurable_pastSigma_sum fun _i hi ↦ (Finset.mem_Icc.mp hi).2

lemma measurable_futureSigma_shiftedPartialSum {X : ℤ → Ω → ℝ} (m : ℤ) (n : ℕ) :
    Measurable[futureSigma X (m + 1)] (shiftedPartialSum X m n) :=
  measurable_futureSigma_sum fun _i hi ↦ (Finset.mem_Icc.mp hi).1

end PartialSums

section StationaryVariance

open TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma std_add_le {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Real.sqrt Var[fun ω ↦ f ω + g ω; μ] ≤ Real.sqrt Var[f; μ] + Real.sqrt Var[g; μ] := by
  change Real.sqrt Var[f + g; μ] ≤ _
  have hcov : cov[f, g; μ] ≤ Real.sqrt Var[f; μ] * Real.sqrt Var[g; μ] := by
    have h1 := (le_abs_self _).trans (abs_cov_le_rhoMixing_mul_sqrt_var (mA := ⊤) (mB := ⊤)
      (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) hf hg)
    have hrho := rhoMixing_le_one (⊤ : MeasurableSpace Ω) ⊤ μ
    calc
      cov[f, g; μ] ≤ rhoMixing (⊤ : MeasurableSpace Ω) ⊤ μ *
          Real.sqrt Var[f; μ] * Real.sqrt Var[g; μ] := h1
      _ ≤ 1 * Real.sqrt Var[f; μ] * Real.sqrt Var[g; μ] := by gcongr
      _ = Real.sqrt Var[f; μ] * Real.sqrt Var[g; μ] := by rw [one_mul]
  have hsq : Var[f + g; μ] ≤ (Real.sqrt Var[f; μ] + Real.sqrt Var[g; μ]) ^ 2 := by
    rw [variance_add hf hg, add_sq, Real.sq_sqrt (variance_nonneg _ μ),
      Real.sq_sqrt (variance_nonneg _ μ)]
    linarith
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

private lemma std_sub_le {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Real.sqrt Var[fun ω ↦ f ω - g ω; μ] ≤ Real.sqrt Var[f; μ] + Real.sqrt Var[g; μ] := by
  have heq : (fun ω ↦ f ω - g ω) = fun ω ↦ f ω + (-g) ω := by ext ω; simp [sub_eq_add_neg]
  rw [heq]
  simpa [variance_neg] using std_add_le hf hg.neg

private lemma abs_std_sub_le_std_sub {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |Real.sqrt Var[f; μ] - Real.sqrt Var[g; μ]| ≤ Real.sqrt Var[fun ω ↦ f ω - g ω; μ] := by
  have h1 : Real.sqrt Var[f; μ] ≤ Real.sqrt Var[g; μ] + Real.sqrt Var[fun ω ↦ f ω - g ω; μ] := by
    have heq : f = fun ω ↦ g ω + (f ω - g ω) := by ext ω; ring
    conv_lhs => rw [heq]
    exact std_add_le hg (hf.sub hg)
  have h2 : Real.sqrt Var[g; μ] ≤ Real.sqrt Var[f; μ] + Real.sqrt Var[fun ω ↦ f ω - g ω; μ] := by
    have heq : g = fun ω ↦ f ω - (f ω - g ω) := by ext ω; ring
    conv_lhs => rw [heq]
    exact std_sub_le hf (hf.sub hg)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

omit [IsProbabilityMeasure μ] in
private lemma identDistrib_coord_of_isStationaryIntLaw
    {X : ℤ → Ω → ℝ} (hX : ∀ t : ℤ, Measurable (X t))
    (hstat : IsStationaryIntLaw (μ.map fun ω t ↦ X t ω)) (t : ℤ) :
    IdentDistrib (X t) (X 0) μ μ := by
  let Φ : Ω → (ℤ → ℝ) := fun ω s ↦ X s ω
  have hΦ : Measurable Φ := Measurable.of_eval hX
  refine ⟨(hX t).aemeasurable, (hX 0).aemeasurable, ?_⟩
  have heq_t : X t = (fun x : ℤ → ℝ ↦ x 0) ∘ (intCoordShift t ∘ Φ) := by
    ext ω; simp only [Φ, Function.comp_apply, intCoordShift_apply, zero_add]
  have heq_0 : X 0 = (fun x : ℤ → ℝ ↦ x 0) ∘ Φ := rfl
  rw [heq_t, heq_0,
    ← Measure.map_map (measurable_pi_apply 0) ((measurable_intCoordShift t).comp hΦ),
    ← Measure.map_map (measurable_pi_apply 0) hΦ,
    ← Measure.map_map (measurable_intCoordShift t) hΦ, hstat.map_intShift t]

omit [IsProbabilityMeasure μ] in
private lemma identDistrib_shiftedPartialSum
    {X : ℤ → Ω → ℝ} (hX : ∀ t : ℤ, Measurable (X t))
    (hstat : IsStationaryIntLaw (μ.map fun ω t ↦ X t ω)) (m : ℤ) (n : ℕ) :
    IdentDistrib (shiftedPartialSum X m n) (partialSum X n) μ μ := by
  let Φ : Ω → (ℤ → ℝ) := fun ω s ↦ X s ω
  let sum0 : (ℤ → ℝ) → ℝ := fun x ↦ ∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), x i
  have hΦ : Measurable Φ := Measurable.of_eval hX
  have hsum0 : Measurable sum0 := Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  refine ⟨(measurable_shiftedPartialSum hX m n).aemeasurable,
    (measurable_shiftedPartialSum hX 0 n).aemeasurable, ?_⟩
  have h1 : shiftedPartialSum X m n = sum0 ∘ (intCoordShift m ∘ Φ) := by
    ext ω
    simp only [shiftedPartialSum_apply, sum0, Function.comp_apply, intCoordShift_apply, Φ]
    refine Finset.sum_bij (fun i _ ↦ i - m) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
    · intro i₁ _ i₂ _ h; omega
    · intro j hj; refine ⟨j + m, ?_, by omega⟩; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro i _; congr 1; omega
  have h0 : partialSum X n = sum0 ∘ Φ := by
    ext ω; simp only [partialSum_apply, shiftedPartialSum_apply, sum0, Function.comp_apply, Φ,
      zero_add]
  rw [h1, h0, ← Measure.map_map hsum0 ((measurable_intCoordShift m).comp hΦ),
    ← Measure.map_map hsum0 hΦ, ← Measure.map_map (measurable_intCoordShift m) hΦ,
    hstat.map_intShift m]

omit [IsProbabilityMeasure μ] in
/-- Square-integrability of every shifted partial sum `shiftedPartialSum X m n` when `X 0 ∈ L^2(μ)`
and the trajectory law is shift-invariant. -/
lemma memLp_shiftedPartialSum {X : ℤ → Ω → ℝ} (hX : ∀ t : ℤ, Measurable (X t))
    (hstat : IsStationaryIntLaw (μ.map fun ω t ↦ X t ω)) (hX2 : MemLp (X 0) 2 μ)
    (m : ℤ) (n : ℕ) :
    MemLp (shiftedPartialSum X m n) 2 μ :=
  memLp_finsetSum _ fun i _ ↦
    (identDistrib_coord_of_isStationaryIntLaw hX hstat i).memLp_iff.mpr hX2

/-- Centeredness of every shifted partial sum `shiftedPartialSum X m n`. -/
lemma integral_shiftedPartialSum_eq_zero {X : ℤ → Ω → ℝ} (hX : ∀ t : ℤ, Measurable (X t))
    (hstat : IsStationaryIntLaw (μ.map fun ω t ↦ X t ω)) (hX2 : MemLp (X 0) 2 μ)
    (hmean : ∫ ω, X 0 ω ∂μ = 0) (m : ℤ) (n : ℕ) :
    ∫ ω, shiftedPartialSum X m n ω ∂μ = 0 := by
  dsimp only [shiftedPartialSum]
  rw [integral_finsetSum _ fun i _ ↦
    ((identDistrib_coord_of_isStationaryIntLaw hX hstat i).memLp_iff.mpr hX2).integrable one_le_two]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [(identDistrib_coord_of_isStationaryIntLaw hX hstat i).integral_eq, hmean]

omit [IsProbabilityMeasure μ] in
/-- Shift invariance of partial-sum variance: `Var[shiftedPartialSum X m n; μ] =
Var[partialSum X n; μ]`. -/
lemma variance_shiftedPartialSum_eq {X : ℤ → Ω → ℝ} (hX : ∀ t : ℤ, Measurable (X t))
    (hstat : IsStationaryIntLaw (μ.map fun ω t ↦ X t ω)) (m : ℤ) (n : ℕ) :
    Var[shiftedPartialSum X m n; μ] = Var[partialSum X n; μ] :=
  (identDistrib_shiftedPartialSum hX hstat m n).variance_eq

/-- Subadditivity of partial-sum standard deviations: $\sigma_{m + n} \le \sigma_m + \sigma_n$. -/
theorem partialSumStd_add_le {X : ℤ → Ω → ℝ} (hX : ∀ t : ℤ, Measurable (X t))
    (hstat : IsStationaryIntLaw (μ.map fun ω t ↦ X t ω)) (hX2 : MemLp (X 0) 2 μ)
    (m n : ℕ) :
    partialSumStd X μ (m + n) ≤ partialSumStd X μ m + partialSumStd X μ n := by
  have hsplit : partialSum X (m + n) =
      fun ω ↦ partialSum X m ω + shiftedPartialSum X (m : ℤ) n ω := by
    ext ω; simpa [partialSum] using shiftedPartialSum_add X 0 m n ω
  dsimp only [partialSumStd]
  rw [hsplit]
  have h := std_add_le (memLp_shiftedPartialSum hX hstat hX2 0 m)
    (memLp_shiftedPartialSum hX hstat hX2 (m : ℤ) n)
  rwa [variance_shiftedPartialSum_eq hX hstat (m : ℤ) n] at h

/-- Reverse-triangle increment bound: $|\sigma_{m + n} - \sigma_m| \le \sigma_n$. -/
theorem abs_partialSumStd_add_sub_le {X : ℤ → Ω → ℝ} (hX : ∀ t : ℤ, Measurable (X t))
    (hstat : IsStationaryIntLaw (μ.map fun ω t ↦ X t ω)) (hX2 : MemLp (X 0) 2 μ)
    (m n : ℕ) :
    |partialSumStd X μ (m + n) - partialSumStd X μ m| ≤ partialSumStd X μ n := by
  have hdiff : (fun ω ↦ shiftedPartialSum X 0 (m + n) ω - shiftedPartialSum X 0 m ω) =
      shiftedPartialSum X (m : ℤ) n := by
    ext ω; have hs := shiftedPartialSum_add X 0 m n ω; rw [zero_add] at hs; linarith
  dsimp only [partialSumStd, partialSum]
  have h := abs_std_sub_le_std_sub (memLp_shiftedPartialSum hX hstat hX2 0 (m + n))
    (memLp_shiftedPartialSum hX hstat hX2 0 m)
  rwa [hdiff, variance_shiftedPartialSum_eq hX hstat (m : ℤ) n] at h

/-- Two-block standard-deviation perturbation and variance sandwich bounds: for $W_{m,p} = S_m(0) +
S_m(m + p)$, $|\sigma_{2m} - \sqrt{\mathrm{Var}(W_{m,p})}| \le 2\sigma_p$,
$|\sigma_{2m + p} - \sqrt{\mathrm{Var}(W_{m,p})}| \le \sigma_p$, and
$2(1 - \rho_X(p+1))\sigma_m^2 \le \mathrm{Var}(W_{m,p}) \le 2(1 + \rho_X(p+1))\sigma_m^2$. -/
theorem two_block_variance_bounds {X : ℤ → Ω → ℝ} (hX : ∀ t : ℤ, Measurable (X t))
    (hstat : IsStationaryIntLaw (μ.map fun ω t ↦ X t ω)) (hX2 : MemLp (X 0) 2 μ)
    (m p : ℕ) :
    |partialSumStd X μ (2 * m) -
        Real.sqrt Var[fun ω ↦ partialSum X m ω + shiftedPartialSum X ((m + p : ℕ) : ℤ) m ω; μ]| ≤
      2 * partialSumStd X μ p ∧
    |partialSumStd X μ (2 * m + p) -
        Real.sqrt Var[fun ω ↦ partialSum X m ω + shiftedPartialSum X ((m + p : ℕ) : ℤ) m ω; μ]| ≤
      partialSumStd X μ p ∧
    2 * (1 - processRhoMixing X μ (p + 1)) * partialSumStd X μ m ^ 2 ≤
        Var[fun ω ↦ partialSum X m ω + shiftedPartialSum X ((m + p : ℕ) : ℤ) m ω; μ] ∧
      Var[fun ω ↦ partialSum X m ω + shiftedPartialSum X ((m + p : ℕ) : ℤ) m ω; μ] ≤
        2 * (1 + processRhoMixing X μ (p + 1)) * partialSumStd X μ m ^ 2 := by
  let W : Ω → ℝ := fun ω ↦ partialSum X m ω + shiftedPartialSum X ((m + p : ℕ) : ℤ) m ω
  have hB1 : MemLp (partialSum X m) 2 μ := memLp_shiftedPartialSum hX hstat hX2 0 m
  have hB2 : MemLp (shiftedPartialSum X ((m + p : ℕ) : ℤ) m) 2 μ :=
    memLp_shiftedPartialSum hX hstat hX2 ((m + p : ℕ) : ℤ) m
  have hW : MemLp W 2 μ := hB1.add hB2
  have hcov_W : |cov[partialSum X m, shiftedPartialSum X ((m + p : ℕ) : ℤ) m; μ]| ≤
      processRhoMixing X μ (p + 1) * partialSumStd X μ m ^ 2 := by
    have hm1 : Measurable[pastSigma X (m : ℤ)] (partialSum X m) := by
      have h0 : (0 : ℤ) + (m : ℤ) = (m : ℤ) := zero_add _
      rw [← h0]; exact measurable_pastSigma_shiftedPartialSum (X := X) 0 m
    have hm2 : Measurable[futureSigma X ((m : ℤ) + ((p + 1 : ℕ) : ℤ))]
        (shiftedPartialSum X ((m + p : ℕ) : ℤ) m) := by
      have heq : ((m : ℤ) + ((p + 1 : ℕ) : ℤ)) = ((m + p : ℕ) : ℤ) + 1 := by push_cast; ring
      rw [heq]
      exact measurable_futureSigma_shiftedPartialSum ((m + p : ℕ) : ℤ) m
    have h1 := abs_cov_le_rhoMixing_mul_sqrt_var hm1 hm2 hB1 hB2
    rw [variance_shiftedPartialSum_eq hX hstat ((m + p : ℕ) : ℤ) m] at h1
    have hrho := rhoMixing_pastSigma_futureSigma_le X μ (m : ℤ) (p + 1)
    have hnn := partialSumStd_nonneg X μ m
    dsimp only [partialSumStd] at hnn ⊢
    calc
      |cov[partialSum X m, shiftedPartialSum X ((m + p : ℕ) : ℤ) m; μ]|
          ≤ rhoMixing (pastSigma X (m : ℤ)) (futureSigma X ((m : ℤ) + ((p + 1 : ℕ) : ℤ))) μ *
              Real.sqrt Var[partialSum X m; μ] * Real.sqrt Var[partialSum X m; μ] := h1
      _ ≤ processRhoMixing X μ (p + 1) * Real.sqrt Var[partialSum X m; μ] *
            Real.sqrt Var[partialSum X m; μ] := by gcongr
      _ = processRhoMixing X μ (p + 1) * Real.sqrt Var[partialSum X m; μ] ^ 2 := by ring
  have hvar_W : Var[W; μ] =
      2 * partialSumStd X μ m ^ 2 +
        2 * cov[partialSum X m, shiftedPartialSum X ((m + p : ℕ) : ℤ) m; μ] := by
    change Var[partialSum X m + shiftedPartialSum X ((m + p : ℕ) : ℤ) m; μ] = _
    rw [variance_add hB1 hB2, variance_shiftedPartialSum_eq hX hstat ((m + p : ℕ) : ℤ) m,
      ← sq_partialSumStd]
    ring
  have hsand : 2 * (1 - processRhoMixing X μ (p + 1)) * partialSumStd X μ m ^ 2 ≤ Var[W; μ] ∧
      Var[W; μ] ≤ 2 * (1 + processRhoMixing X μ (p + 1)) * partialSumStd X μ m ^ 2 := by
    have habs := abs_le.mp hcov_W
    constructor <;> linarith
  refine ⟨?_, ?_, hsand⟩
  · let D : Ω → ℝ := fun ω ↦
      shiftedPartialSum X (m : ℤ) p ω - shiftedPartialSum X ((2 * m : ℕ) : ℤ) p ω
    have hD1 : MemLp (shiftedPartialSum X (m : ℤ) p) 2 μ :=
      memLp_shiftedPartialSum hX hstat hX2 (m : ℤ) p
    have hD2 : MemLp (shiftedPartialSum X ((2 * m : ℕ) : ℤ) p) 2 μ :=
      memLp_shiftedPartialSum hX hstat hX2 ((2 * m : ℕ) : ℤ) p
    have hD_std : Real.sqrt Var[D; μ] ≤ 2 * partialSumStd X μ p := by
      simpa [D, partialSumStd, variance_shiftedPartialSum_eq hX hstat _ p, two_mul] using
        std_sub_le hD1 hD2
    have hdiff_eq : (fun ω ↦ shiftedPartialSum X 0 (2 * m) ω - W ω) = D := by
      ext ω
      have h1 : partialSum X (2 * m) ω + shiftedPartialSum X ((2 * m : ℕ) : ℤ) p ω =
          partialSum X (2 * m + p) ω := by
        simpa [partialSum] using (shiftedPartialSum_add X 0 (2 * m) p ω).symm
      have h2 : partialSum X (2 * m + p) ω =
          partialSum X (m + p) ω + shiftedPartialSum X ((m + p : ℕ) : ℤ) m ω := by
        have hadd_nat : 2 * m + p = (m + p) + m := by omega
        rw [hadd_nat]
        simpa [partialSum] using shiftedPartialSum_add X 0 (m + p) m ω
      have h3 : partialSum X (m + p) ω =
          partialSum X m ω + shiftedPartialSum X (m : ℤ) p ω := by
        simpa [partialSum] using shiftedPartialSum_add X 0 m p ω
      dsimp only [W, D, partialSum] at h1 h2 h3 ⊢; linarith
    have habs := abs_std_sub_le_std_sub (memLp_shiftedPartialSum hX hstat hX2 0 (2 * m)) hW
    rw [hdiff_eq] at habs
    exact habs.trans hD_std
  · have hdiff2_eq : (fun ω ↦ shiftedPartialSum X 0 (2 * m + p) ω - W ω) =
        shiftedPartialSum X (m : ℤ) p := by
      ext ω
      have h2 : partialSum X (2 * m + p) ω =
          partialSum X (m + p) ω + shiftedPartialSum X ((m + p : ℕ) : ℤ) m ω := by
        have hadd_nat : 2 * m + p = (m + p) + m := by omega
        rw [hadd_nat]
        simpa [partialSum] using shiftedPartialSum_add X 0 (m + p) m ω
      have h3 : partialSum X (m + p) ω =
          partialSum X m ω + shiftedPartialSum X (m : ℤ) p ω := by
        simpa [partialSum] using shiftedPartialSum_add X 0 m p ω
      dsimp only [W, partialSum] at h2 h3 ⊢; linarith
    have habs2 :=
      abs_std_sub_le_std_sub (memLp_shiftedPartialSum hX hstat hX2 0 (2 * m + p)) hW
    rw [hdiff2_eq, variance_shiftedPartialSum_eq hX hstat (m : ℤ) p] at habs2
    exact habs2

/-- Separated-block variance approximation: for `k` blocks of length `m` separated by gaps `p`,
$|\mathrm{Var}_\mu(B_{k,m,p}) - k\sigma_m^2| \le k(k - 1)\rho_X(p + 1)\sigma_m^2$. -/
theorem variance_separated_blocks_sub_le {X : ℤ → Ω → ℝ} (hX : ∀ t : ℤ, Measurable (X t))
    (hstat : IsStationaryIntLaw (μ.map fun ω t ↦ X t ω)) (hX2 : MemLp (X 0) 2 μ)
    (k m p : ℕ) :
    |Var[fun ω ↦ ∑ j ∈ Finset.range k, shiftedPartialSum X ((j * (m + p) : ℕ) : ℤ) m ω; μ] -
        (k : ℝ) * partialSumStd X μ m ^ 2| ≤
      (k : ℝ) * ((k : ℝ) - 1) * processRhoMixing X μ (p + 1) * partialSumStd X μ m ^ 2 := by
  induction k with
  | zero =>
    have h0 : (fun _ : Ω ↦ (0 : ℝ)) = 0 := rfl
    simp [h0]
  | succ k ih =>
    let B : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range k, shiftedPartialSum X ((j * (m + p) : ℕ) : ℤ) m ω
    let L : Ω → ℝ := shiftedPartialSum X ((k * (m + p) : ℕ) : ℤ) m
    have hB : MemLp B 2 μ := memLp_finsetSum _ fun j _ ↦ memLp_shiftedPartialSum hX hstat hX2 _ m
    have hL : MemLp L 2 μ := memLp_shiftedPartialSum hX hstat hX2 _ m
    have hB_std : Real.sqrt Var[B; μ] ≤ (k : ℝ) * partialSumStd X μ m := by
      have hvar_le : Var[B; μ] ≤ ((k : ℝ) * partialSumStd X μ m) ^ 2 := by
        have hrho1 := processRhoMixing_le_one X μ (p + 1)
        have hnn := partialSumStd_nonneg X μ m
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
          cases k with
          | zero => simp
          | succ k => simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; positivity
        have habs := (abs_le.mp ih).2
        have hmul : (k : ℝ) * ((k : ℝ) - 1) * processRhoMixing X μ (p + 1) *
            partialSumStd X μ m ^ 2 ≤
            (k : ℝ) * ((k : ℝ) - 1) * 1 * partialSumStd X μ m ^ 2 := by gcongr
        nlinarith [sq_nonneg (partialSumStd X μ m)]
      exact (Real.sqrt_le_sqrt hvar_le).trans_eq
        (Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) (partialSumStd_nonneg X μ m)))
    have hcov_BL : |cov[B, L; μ]| ≤
        (k : ℝ) * processRhoMixing X μ (p + 1) * partialSumStd X μ m ^ 2 := by
      cases k with
      | zero =>
        have hB0 : B = 0 := by ext ω; simp [B]
        simp [hB0]
      | succ k' =>
        let t₁ : ℤ := ((k' * (m + p) : ℕ) : ℤ) + (m : ℤ)
        have hmB : Measurable[pastSigma X t₁] B := by
          refine Finset.measurable_sum _ fun j hj ↦ ?_
          have hj_le : j ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hle : ((j * (m + p) : ℕ) : ℤ) + (m : ℤ) ≤ t₁ := by
            dsimp only [t₁]; push_cast
            nlinarith [Nat.cast_le (α := ℤ).mpr hj_le]
          exact (measurable_pastSigma_shiftedPartialSum ((j * (m + p) : ℕ) : ℤ) m).mono
            (pastSigma_mono X hle) le_rfl
        have hmL : Measurable[futureSigma X (t₁ + ((p + 1 : ℕ) : ℤ))] L := by
          have heq : t₁ + ((p + 1 : ℕ) : ℤ) = (((k' + 1) * (m + p) : ℕ) : ℤ) + 1 := by
            dsimp only [t₁]; push_cast; ring
          rw [heq]
          exact measurable_futureSigma_shiftedPartialSum (((k' + 1) * (m + p) : ℕ) : ℤ) m
        have h1 := abs_cov_le_rhoMixing_mul_sqrt_var hmB hmL hB hL
        rw [variance_shiftedPartialSum_eq hX hstat _ m] at h1
        have hrho := rhoMixing_pastSigma_futureSigma_le X μ t₁ (p + 1)
        have hnn_rho := rhoMixing_nonneg (pastSigma X t₁)
          (futureSigma X (t₁ + ((p + 1 : ℕ) : ℤ))) μ
        have hnn_m := partialSumStd_nonneg X μ m
        have hnn_pr := processRhoMixing_nonneg X μ (p + 1)
        dsimp only [partialSumStd] at hB_std hnn_m ⊢
        calc
          |cov[B, L; μ]| ≤
              rhoMixing (pastSigma X t₁) (futureSigma X (t₁ + ((p + 1 : ℕ) : ℤ))) μ *
                Real.sqrt Var[B; μ] * Real.sqrt Var[partialSum X m; μ] := h1
          _ ≤ processRhoMixing X μ (p + 1) *
                (((k' + 1 : ℕ) : ℝ) * Real.sqrt Var[partialSum X m; μ]) *
                Real.sqrt Var[partialSum X m; μ] := by gcongr
          _ = ((k' + 1 : ℕ) : ℝ) * processRhoMixing X μ (p + 1) *
                Real.sqrt Var[partialSum X m; μ] ^ 2 := by ring
    have hsplit : (fun ω ↦ ∑ j ∈ Finset.range (k + 1),
        shiftedPartialSum X ((j * (m + p) : ℕ) : ℤ) m ω) = B + L := by
      ext ω; dsimp only [B, L, Pi.add_apply]; rw [Finset.sum_range_succ]
    rw [hsplit, variance_add hB hL, variance_shiftedPartialSum_eq hX hstat _ m, ← sq_partialSumStd]
    have htri : |Var[B; μ] + 2 * cov[B, L; μ] + partialSumStd X μ m ^ 2 -
        ((k + 1 : ℕ) : ℝ) * partialSumStd X μ m ^ 2| ≤
        |Var[B; μ] - (k : ℝ) * partialSumStd X μ m ^ 2| + 2 * |cov[B, L; μ]| := by
      have hid : Var[B; μ] + 2 * cov[B, L; μ] + partialSumStd X μ m ^ 2 -
          ((k + 1 : ℕ) : ℝ) * partialSumStd X μ m ^ 2 =
          (Var[B; μ] - (k : ℝ) * partialSumStd X μ m ^ 2) + 2 * cov[B, L; μ] := by
        push_cast; ring
      rw [hid]
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)])
    refine htri.trans ?_
    have hrhs : (k : ℝ) * ((k : ℝ) - 1) * processRhoMixing X μ (p + 1) * partialSumStd X μ m ^ 2 +
        2 * ((k : ℝ) * processRhoMixing X μ (p + 1) * partialSumStd X μ m ^ 2) =
        ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) * processRhoMixing X μ (p + 1) *
          partialSumStd X μ m ^ 2 := by
      push_cast; ring
    linarith

/-! ### Ibragimov's variance growth and slow-variation theorem -/

/-- For a strictly stationary $L^2$ process with $\mathrm{Var}_\mu(S_n) \to \infty$, every partial
sum of length $n \ge 1$ has strictly positive variance (no $\rho$-mixing assumption is needed). -/
theorem ibragimov_variance_pos {X : ℤ → Ω → ℝ} (hX : ∀ t : ℤ, Measurable (X t))
    (hstat : IsStationaryIntLaw (μ.map fun ω t ↦ X t ω)) (hX2 : MemLp (X 0) 2 μ)
    (hvar_inf : Tendsto (fun n ↦ Var[partialSum X n; μ]) atTop atTop)
    {n : ℕ} (hn : 1 ≤ n) :
    0 < Var[partialSum X n; μ] := by
  by_contra hle
  have hzero : Var[partialSum X n; μ] = 0 :=
    le_antisymm (not_lt.mp hle) (variance_nonneg _ μ)
  have hstd0 : partialSumStd X μ n = 0 := by simp [partialSumStd, hzero]
  have hmul0 : ∀ q : ℕ, partialSumStd X μ (q * n) = 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      refine le_antisymm ?_ (partialSumStd_nonneg X μ _)
      calc
        partialSumStd X μ ((q + 1) * n) = partialSumStd X μ (q * n + n) := by ring_nf
        _ ≤ partialSumStd X μ (q * n) + partialSumStd X μ n :=
            partialSumStd_add_le hX hstat hX2 (q * n) n
        _ = 0 := by rw [ih, hstd0, add_zero]
  let M : ℝ := (Finset.range n).sup' ⟨0, Finset.mem_range.mpr hn⟩
    (fun r ↦ Var[partialSum X r; μ])
  have hbdd : ∀ N : ℕ, Var[partialSum X N; μ] ≤ M := by
    intro N
    have hdiv : N = (N / n) * n + N % n := (Nat.div_add_mod' N n).symm
    have hrem : N % n < n := Nat.mod_lt N hn
    have hstd_le : partialSumStd X μ N ≤ partialSumStd X μ (N % n) := by
      calc
        partialSumStd X μ N = partialSumStd X μ ((N / n) * n + N % n) := by rw [← hdiv]
        _ ≤ partialSumStd X μ ((N / n) * n) + partialSumStd X μ (N % n) :=
            partialSumStd_add_le hX hstat hX2 _ _
        _ = partialSumStd X μ (N % n) := by rw [hmul0, zero_add]
    have hvar_le : Var[partialSum X N; μ] ≤ Var[partialSum X (N % n); μ] := by
      rw [← sq_partialSumStd, ← sq_partialSumStd]
      nlinarith [partialSumStd_nonneg X μ N, partialSumStd_nonneg X μ (N % n)]
    exact hvar_le.trans (Finset.le_sup' (fun r ↦ Var[partialSum X r; μ])
      (Finset.mem_range.mpr hrem))
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp hvar_inf (M + 1)).exists
  linarith [hbdd N]

/-- Coarse polynomial growth bounds $C_1 n^{1/16} \le \sigma_n \le C_2 n^{3/4}$ under $\rho$-mixing
and $\mathrm{Var}_\mu(S_n) \to \infty$. -/
theorem exists_rpow_bounds_partialSumStd {X : ℤ → Ω → ℝ} (hX : ∀ t : ℤ, Measurable (X t))
    (hstat : IsStationaryIntLaw (μ.map fun ω t ↦ X t ω)) (hX2 : MemLp (X 0) 2 μ)
    (hmix : IsRhoMixing X μ)
    (hvar_inf : Tendsto (fun n ↦ Var[partialSum X n; μ]) atTop atTop) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ n : ℕ, 1 ≤ n →
      C₁ * (n : ℝ) ^ (1 / 16 : ℝ) ≤ partialSumStd X μ n ∧
        partialSumStd X μ n ≤ C₂ * (n : ℝ) ^ (3 / 4 : ℝ) := by
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.mp
    ((tendsto_order.mp hmix).2 (1 / 4 : ℝ) (by norm_num))
  have hrho_p₀ : processRhoMixing X μ (p₀ + 1) ≤ 1 / 4 :=
    (processRhoMixing_anti X μ (Nat.le_succ p₀)).trans (hp₀ p₀ le_rfl).le
  have hstep_up : ∀ m : ℕ, partialSumStd X μ (2 * m) ≤
      Real.sqrt (5 / 2 : ℝ) * partialSumStd X μ m + 2 * partialSumStd X μ p₀ := by
    intro m
    obtain ⟨hdiff, _, _, hup_W⟩ := two_block_variance_bounds hX hstat hX2 m p₀
    have hW_le : Real.sqrt Var[fun ω ↦ partialSum X m ω +
        shiftedPartialSum X ((m + p₀ : ℕ) : ℤ) m ω; μ] ≤
        Real.sqrt (5 / 2 : ℝ) * partialSumStd X μ m := by
      have hsq : Var[fun ω ↦ partialSum X m ω +
          shiftedPartialSum X ((m + p₀ : ℕ) : ℤ) m ω; μ] ≤
          (Real.sqrt (5 / 2 : ℝ) * partialSumStd X μ m) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), sq_partialSumStd]
        nlinarith [sq_partialSumStd X μ m, variance_nonneg (partialSum X m) μ]
      exact (Real.sqrt_le_sqrt hsq).trans_eq
        (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (partialSumStd_nonneg X μ m)))
    linarith [(abs_le.mp hdiff).2]
  let A : ℝ := max (partialSumStd X μ 1) (4 * partialSumStd X μ p₀) + 1
  have hA_pos : 0 < A := by
    have := partialSumStd_nonneg X μ 1
    dsimp only [A]; linarith [le_max_left (partialSumStd X μ 1) (4 * partialSumStd X μ p₀)]
  have hup_all : ∀ n : ℕ, 1 ≤ n → partialSumStd X μ n ≤ (40 * A) * (n : ℝ) ^ (3 / 4 : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn1
      rcases eq_or_lt_of_le hn1 with rfl | hn2
      · simp only [Nat.cast_one, Real.one_rpow, mul_one]
        have h1 : partialSumStd X μ 1 ≤ A := by
          dsimp only [A]; linarith [le_max_left (partialSumStd X μ 1) (4 * partialSumStd X μ p₀)]
        linarith
      · set m : ℕ := n / 2
        have hm1 : 1 ≤ m := by omega
        have hmn : m < n := by omega
        have h2m_add : 2 * m + (n - 2 * m) = n := by omega
        have hsplit : partialSumStd X μ n ≤
            partialSumStd X μ (2 * m) + partialSumStd X μ (n - 2 * m) := by
          conv_lhs => rw [← h2m_add]
          exact partialSumStd_add_le hX hstat hX2 _ _
        have hrem : partialSumStd X μ (n - 2 * m) ≤ A := by
          rcases eq_or_ne (n - 2 * m) 0 with h0 | h1
          · rw [h0, partialSumStd_zero]; exact hA_pos.le
          · have h_eq1 : n - 2 * m = 1 := by omega
            rw [h_eq1]; dsimp only [A]
            linarith [le_max_left (partialSumStd X μ 1) (4 * partialSumStd X μ p₀)]
        have hp₀_le : 2 * partialSumStd X μ p₀ ≤ A := by
          dsimp only [A]
          linarith [le_max_right (partialSumStd X μ 1) (4 * partialSumStd X μ p₀),
            partialSumStd_nonneg X μ p₀]
        have him := ih m hmn hm1
        have hm_le_n : (m : ℝ) ≤ (n : ℝ) / 2 := by
          have : (2 : ℝ) * m ≤ n := by exact_mod_cast (show 2 * m ≤ n by omega)
          linarith
        have hpow_m : (m : ℝ) ^ (3 / 4 : ℝ) ≤ ((n : ℝ) / 2) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le_n (by norm_num)
        have hsqrt52 : Real.sqrt (5 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (3 / 4 : ℝ)) ≤ 19 / 20 := by
          have h1 : Real.sqrt (5 / 2 : ℝ) ≤ 159 / 100 := by rw [Real.sqrt_le_iff]; norm_num
          have h2 : (1 / 2 : ℝ) ^ (3 / 4 : ℝ) ≤ 119 / 200 := by
            have hpow : ((1 / 2 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℝ) ≤ (119 / 200 : ℝ) ^ (4 : ℝ) := by
              calc
                ((1 / 2 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℝ)
                    = (1 / 2 : ℝ) ^ ((3 / 4 : ℝ) * 4) := by rw [← Real.rpow_mul (by positivity)]
                _ = (1 / 2 : ℝ) ^ (3 : ℝ) := by norm_num
                _ ≤ (119 / 200 : ℝ) ^ (4 : ℝ) := by norm_num
            exact (Real.rpow_le_rpow_iff (by positivity) (by positivity)
              (by norm_num : (0 : ℝ) < 4)).mp hpow
          nlinarith [Real.sqrt_nonneg (5 / 2 : ℝ),
            Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (3 / 4 : ℝ)]
        have h1_le_n34 : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) :=
          Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
        have hdiv_pow : ((n : ℝ) / 2) ^ (3 / 4 : ℝ) =
            (1 / 2 : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := by
          rw [div_eq_mul_inv, ← one_div, Real.mul_rpow (Nat.cast_nonneg n) (by positivity),
            mul_comm]
        have hstep1 : Real.sqrt (5 / 2 : ℝ) * ((40 * A) * (m : ℝ) ^ (3 / 4 : ℝ)) ≤
            (40 * A) * (Real.sqrt (5 / 2 : ℝ) * (1 / 2 : ℝ) ^ (3 / 4 : ℝ)) *
              (n : ℝ) ^ (3 / 4 : ℝ) := by
          rw [hdiv_pow] at hpow_m
          calc
            Real.sqrt (5 / 2 : ℝ) * ((40 * A) * (m : ℝ) ^ (3 / 4 : ℝ))
                ≤ Real.sqrt (5 / 2 : ℝ) *
                    ((40 * A) * ((1 / 2 : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ))) := by gcongr
            _ = (40 * A) * (Real.sqrt (5 / 2 : ℝ) * (1 / 2 : ℝ) ^ (3 / 4 : ℝ)) *
                  (n : ℝ) ^ (3 / 4 : ℝ) := by ring
        have hstep2 : (40 * A) * (Real.sqrt (5 / 2 : ℝ) * (1 / 2 : ℝ) ^ (3 / 4 : ℝ)) *
            (n : ℝ) ^ (3 / 4 : ℝ) ≤
            (40 * A) * (19 / 20) * (n : ℝ) ^ (3 / 4 : ℝ) := by gcongr
        calc
          partialSumStd X μ n
              ≤ Real.sqrt (5 / 2 : ℝ) * partialSumStd X μ m + 2 * partialSumStd X μ p₀ + A := by
                linarith [hstep_up m]
          _ ≤ Real.sqrt (5 / 2 : ℝ) * ((40 * A) * (m : ℝ) ^ (3 / 4 : ℝ)) + 2 * A := by
                have := Real.sqrt_nonneg (5 / 2 : ℝ); nlinarith
          _ ≤ (40 * A) * (Real.sqrt (5 / 2 : ℝ) * (1 / 2 : ℝ) ^ (3 / 4 : ℝ)) *
                (n : ℝ) ^ (3 / 4 : ℝ) + 2 * A * (n : ℝ) ^ (3 / 4 : ℝ) := by
                nlinarith [hA_pos.le]
          _ ≤ (40 * A) * (19 / 20) * (n : ℝ) ^ (3 / 4 : ℝ) + 2 * A * (n : ℝ) ^ (3 / 4 : ℝ) := by
                linarith
          _ = (40 * A) * (n : ℝ) ^ (3 / 4 : ℝ) := by ring
  let B₀ : ℝ := 10 * (partialSumStd X μ p₀ + partialSumStd X μ 1) + 1
  have hB₀_pos : 0 < B₀ := by
    have := partialSumStd_nonneg X μ p₀
    have := partialSumStd_nonneg X μ 1
    dsimp only [B₀]; linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (tendsto_atTop.mp hvar_inf (B₀ ^ 2))
  let N₀ : ℕ := max (3 * p₀ + 4) (2 * N₁ + p₀ + 2)
  have hstep_lo : ∀ n : ℕ, N₀ ≤ n →
      (11 / 10 : ℝ) * partialSumStd X μ ((n - p₀) / 2) ≤ partialSumStd X μ n := by
    intro n hn
    set m : ℕ := (n - p₀) / 2
    have hm_ge_N₁ : N₁ ≤ m := by dsimp only [N₀, m] at hn ⊢; omega
    have hm_std : B₀ ≤ partialSumStd X μ m := by
      have hv := hN₁ m hm_ge_N₁
      dsimp only [partialSumStd]
      rw [← Real.sqrt_sq hB₀_pos.le]
      exact Real.sqrt_le_sqrt hv
    obtain ⟨_, _, hlo_W, _⟩ := two_block_variance_bounds hX hstat hX2 m p₀
    have hW_ge : Real.sqrt (3 / 2 : ℝ) * partialSumStd X μ m ≤
        Real.sqrt Var[fun ω ↦ partialSum X m ω +
          shiftedPartialSum X ((m + p₀ : ℕ) : ℤ) m ω; μ] := by
      have hsq : (Real.sqrt (3 / 2 : ℝ) * partialSumStd X μ m) ^ 2 ≤
          Var[fun ω ↦ partialSum X m ω + shiftedPartialSum X ((m + p₀ : ℕ) : ℤ) m ω; μ] := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        nlinarith [sq_nonneg (partialSumStd X μ m)]
      exact (Real.sqrt_le_sqrt hsq).trans_eq'
        (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (partialSumStd_nonneg X μ m)))
    have h2mp : partialSumStd X μ (2 * m + p₀) ≥
        Real.sqrt (3 / 2 : ℝ) * partialSumStd X μ m - partialSumStd X μ p₀ := by
      have hW_eq : (fun ω ↦ partialSum X m ω + shiftedPartialSum X ((m + p₀ : ℕ) : ℤ) m ω) =
          fun ω ↦ shiftedPartialSum X 0 (2 * m + p₀) ω - shiftedPartialSum X (m : ℤ) p₀ ω := by
        ext ω
        have h1 : partialSum X (2 * m + p₀) ω =
            partialSum X (m + p₀) ω + shiftedPartialSum X ((m + p₀ : ℕ) : ℤ) m ω := by
          have hnat : 2 * m + p₀ = (m + p₀) + m := by omega
          rw [hnat]; simpa [partialSum] using shiftedPartialSum_add X 0 (m + p₀) m ω
        have h2 : partialSum X (m + p₀) ω =
            partialSum X m ω + shiftedPartialSum X (m : ℤ) p₀ ω := by
          simpa [partialSum] using shiftedPartialSum_add X 0 m p₀ ω
        dsimp only [partialSum] at h1 h2 ⊢; linarith
      have hsub := std_sub_le
        (memLp_shiftedPartialSum hX hstat hX2 0 (2 * m + p₀))
        (memLp_shiftedPartialSum hX hstat hX2 (m : ℤ) p₀)
      rw [← hW_eq, variance_shiftedPartialSum_eq hX hstat (m : ℤ) p₀] at hsub
      change Real.sqrt Var[fun ω ↦ partialSum X m ω +
        shiftedPartialSum X ((m + p₀ : ℕ) : ℤ) m ω; μ] ≤
        partialSumStd X μ (2 * m + p₀) + partialSumStd X μ p₀ at hsub
      linarith
    have hrem_le1 : n - (2 * m + p₀) ≤ 1 := by dsimp only [m]; omega
    have hadd_n : (2 * m + p₀) + (n - (2 * m + p₀)) = n := by dsimp only [m]; omega
    have hdiff_n := abs_partialSumStd_add_sub_le hX hstat hX2 (2 * m + p₀) (n - (2 * m + p₀))
    rw [hadd_n] at hdiff_n
    have hrem_std : partialSumStd X μ (n - (2 * m + p₀)) ≤ partialSumStd X μ 1 := by
      rcases eq_or_ne (n - (2 * m + p₀)) 0 with h0 | h1
      · rw [h0, partialSumStd_zero]; exact partialSumStd_nonneg X μ 1
      · have h_eq1 : n - (2 * m + p₀) = 1 := by omega
        rw [h_eq1]
    have hsqrt32 : (6 / 5 : ℝ) ≤ Real.sqrt (3 / 2 : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hsqrt_mul : (6 / 5 : ℝ) * partialSumStd X μ m ≤
        Real.sqrt (3 / 2 : ℝ) * partialSumStd X μ m := by
      have := partialSumStd_nonneg X μ m; gcongr
    have := partialSumStd_nonneg X μ p₀
    dsimp only [B₀] at hm_std
    linarith [(abs_le.mp hdiff_n).1]
  let C₁ : ℝ := (Finset.Icc 1 N₀).inf' ⟨1, Finset.left_mem_Icc.mpr (by omega)⟩
    (fun k ↦ partialSumStd X μ k / (k : ℝ) ^ (1 / 16 : ℝ))
  have hC₁_pos : 0 < C₁ := by
    rw [Finset.lt_inf'_iff ⟨1, Finset.left_mem_Icc.mpr (by omega)⟩]
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    refine div_pos ?_ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk1) _)
    exact Real.sqrt_pos.mpr (ibragimov_variance_pos hX hstat hX2 hvar_inf hk1)
  have hlo_all : ∀ n : ℕ, 1 ≤ n → C₁ * (n : ℝ) ^ (1 / 16 : ℝ) ≤ partialSumStd X μ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn1
      by_cases hnN : n ≤ N₀
      · have hmem : n ∈ Finset.Icc 1 N₀ := Finset.mem_Icc.mpr ⟨hn1, hnN⟩
        have hle := Finset.inf'_le (fun k ↦ partialSumStd X μ k / (k : ℝ) ^ (1 / 16 : ℝ)) hmem
        exact (le_div_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _)).mp hle
      · rw [not_le] at hnN
        set m : ℕ := (n - p₀) / 2
        have hm1 : 1 ≤ m := by dsimp only [N₀, m] at hnN ⊢; omega
        have hmn : m < n := by dsimp only [N₀, m] at hnN ⊢; omega
        have hm_ge_n3 : (n : ℝ) / 3 ≤ (m : ℝ) := by
          have : n ≤ 3 * m := by dsimp only [N₀, m] at hnN ⊢; omega
          have : (n : ℝ) ≤ 3 * m := by exact_mod_cast this
          linarith
        have h11_pow : (1 : ℝ) ≤ (11 / 10 : ℝ) * ((1 / 3 : ℝ) ^ (1 / 16 : ℝ)) := by
          have hpow16 : (3 : ℝ) ≤ (11 / 10 : ℝ) ^ 16 := by
            have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 10) 16
            norm_num at hb; linarith
          have h3_16 : (1 / 3 : ℝ) ^ (1 / 16 : ℝ) ≥ 10 / 11 := by
            rw [ge_iff_le, ← Real.rpow_le_rpow_iff (by positivity) (by positivity)
              (by norm_num : (0 : ℝ) < 16), ← Real.rpow_mul (by positivity)]
            norm_num
          nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 3) (1 / 16 : ℝ)]
        have hdiv3 : ((n : ℝ) / 3) ^ (1 / 16 : ℝ) =
            (1 / 3 : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) := by
          rw [div_eq_mul_inv, ← one_div, Real.mul_rpow (Nat.cast_nonneg n) (by positivity),
            mul_comm]
        calc
          C₁ * (n : ℝ) ^ (1 / 16 : ℝ)
              ≤ (11 / 10 : ℝ) * (C₁ * ((1 / 3 : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ))) := by
                calc
                  C₁ * (n : ℝ) ^ (1 / 16 : ℝ)
                      = 1 * (C₁ * (n : ℝ) ^ (1 / 16 : ℝ)) := (one_mul _).symm
                  _ ≤ ((11 / 10 : ℝ) * ((1 / 3 : ℝ) ^ (1 / 16 : ℝ))) *
                        (C₁ * (n : ℝ) ^ (1 / 16 : ℝ)) := by gcongr
                  _ = (11 / 10 : ℝ) *
                        (C₁ * ((1 / 3 : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ))) := by ring
          _ = (11 / 10 : ℝ) * (C₁ * ((n : ℝ) / 3) ^ (1 / 16 : ℝ)) := by rw [← hdiv3]
          _ ≤ (11 / 10 : ℝ) * (C₁ * (m : ℝ) ^ (1 / 16 : ℝ)) := by
                gcongr
          _ ≤ (11 / 10 : ℝ) * partialSumStd X μ m := by gcongr; exact ih m hmn hm1
          _ ≤ partialSumStd X μ n := hstep_lo n hnN.le
  exact ⟨C₁, 40 * A, hC₁_pos, by positivity, fun n hn ↦ ⟨hlo_all n hn, hup_all n hn⟩⟩

/-- For every integer $k \ge 1$,
$\lim_{n \to \infty} \mathrm{Var}_\mu(S_{kn}) / \mathrm{Var}_\mu(S_n) = k$. -/
theorem ibragimov_variance_ratio_mul_nat {X : ℤ → Ω → ℝ} (hX : ∀ t : ℤ, Measurable (X t))
    (hstat : IsStationaryIntLaw (μ.map fun ω t ↦ X t ω)) (hX2 : MemLp (X 0) 2 μ)
    (hmix : IsRhoMixing X μ)
    (hvar_inf : Tendsto (fun n ↦ Var[partialSum X n; μ]) atTop atTop)
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n ↦ Var[partialSum X (k * n); μ] / Var[partialSum X n; μ]) atTop (𝓝 (k : ℝ)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hrpow⟩ :=
    exists_rpow_bounds_partialSumStd hX hstat hX2 hmix hvar_inf
  let p : ℕ → ℕ := fun m ↦ Nat.floor ((m : ℝ) ^ (1 / 20 : ℝ))
  have hp_atTop : Tendsto p atTop atTop :=
    (Nat.floor_mono.tendsto_atTop_atTop fun b ↦ ⟨(b : ℝ), by simp⟩).comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp tendsto_natCast_atTop_atTop)
  have hratio_p : Tendsto (fun m ↦ partialSumStd X μ (p m) / partialSumStd X μ m) atTop (𝓝 0) := by
    have hdom : Tendsto (fun m : ℕ ↦ (C₂ / C₁) * (m : ℝ) ^ (-(1 / 40 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 40)).comp
        tendsto_natCast_atTop_atTop).const_mul (C₂ / C₁)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (.of_forall fun m ↦ div_nonneg (partialSumStd_nonneg X μ _) (partialSumStd_nonneg X μ _))
      ((eventually_gt_atTop 0).mono fun m hm ↦ ?_)
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hlo := (hrpow m hm).1
    rcases eq_or_ne (p m) 0 with hp0 | hp_ne0
    · simp only [hp0, partialSumStd_zero, zero_div]
      positivity
    · have hup := (hrpow (p m) (Nat.pos_of_ne_zero hp_ne0)).2
      have hp_le : (p m : ℝ) ≤ (m : ℝ) ^ (1 / 20 : ℝ) := Nat.floor_le (by positivity)
      have hp_rpow : (p m : ℝ) ^ (3 / 4 : ℝ) ≤ (m : ℝ) ^ (3 / 80 : ℝ) := by
        calc (p m : ℝ) ^ (3 / 4 : ℝ)
            ≤ ((m : ℝ) ^ (1 / 20 : ℝ)) ^ (3 / 4 : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hp_le (by norm_num)
          _ = (m : ℝ) ^ (3 / 80 : ℝ) := by rw [← Real.rpow_mul hm0.le]; norm_num
      have hden_pos : 0 < C₁ * (m : ℝ) ^ (1 / 16 : ℝ) := by positivity
      calc
        partialSumStd X μ (p m) / partialSumStd X μ m
            ≤ (C₂ * (p m : ℝ) ^ (3 / 4 : ℝ)) / (C₁ * (m : ℝ) ^ (1 / 16 : ℝ)) :=
              div_le_div₀ (by positivity) hup hden_pos hlo
        _ ≤ (C₂ * (m : ℝ) ^ (3 / 80 : ℝ)) / (C₁ * (m : ℝ) ^ (1 / 16 : ℝ)) := by gcongr
        _ = (C₂ / C₁) * (m : ℝ) ^ (-(1 / 40 : ℝ)) := by
              rw [mul_div_mul_comm, ← Real.rpow_sub hm0]; congr 2; norm_num
  have hB_diff : Tendsto (fun m ↦
      |partialSumStd X μ (k * m) - Real.sqrt Var[fun ω ↦ ∑ j ∈ Finset.range k,
        shiftedPartialSum X ((j * (m + p m) : ℕ) : ℤ) m ω; μ]| / partialSumStd X μ m)
      atTop (𝓝 0) := by
    have hdom : Tendsto (fun m ↦ (2 * (k : ℝ)) * (partialSumStd X μ (p m) / partialSumStd X μ m))
        atTop (𝓝 0) := by simpa using hratio_p.const_mul (2 * (k : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (.of_forall fun _ ↦ div_nonneg (abs_nonneg _) (partialSumStd_nonneg X μ _))
      ((eventually_gt_atTop 0).mono fun m hm ↦ ?_)
    let B : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range k,
      shiftedPartialSum X ((j * (m + p m) : ℕ) : ℤ) m ω
    have hB : MemLp B 2 μ := memLp_finsetSum _ fun j _ ↦ memLp_shiftedPartialSum hX hstat hX2 _ m
    have hdiff_id : (fun ω ↦ shiftedPartialSum X 0 (k * m) ω - B ω) = fun ω ↦
        (∑ j ∈ Finset.range (k - 1), shiftedPartialSum X ((j * (m + p m) + m : ℕ) : ℤ) (p m) ω) -
          shiftedPartialSum X ((k * m : ℕ) : ℤ) ((k - 1) * p m) ω := by
      ext ω
      have htot : partialSum X (k * (m + p m)) ω =
          B ω + ∑ j ∈ Finset.range (k - 1),
            shiftedPartialSum X ((j * (m + p m) + m : ℕ) : ℤ) (p m) ω +
            shiftedPartialSum X (((k - 1) * (m + p m) + m : ℕ) : ℤ) (p m) ω := by
        clear hB hdom
        induction k with
        | zero => omega
        | succ k' ih =>
          cases k' with
          | zero =>
            simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero, zero_mul]
            simpa [B, partialSum] using shiftedPartialSum_add X 0 m (p m) ω
          | succ k'' =>
            have hstep := shiftedPartialSum_add X 0 ((k'' + 1) * (m + p m)) (m + p m) ω
            have hblock := shiftedPartialSum_add X (((k'' + 1) * (m + p m) : ℕ) : ℤ) m (p m) ω
            have hih := ih (by omega)
            simp only [B, Finset.sum_range_succ, Nat.add_sub_cancel] at hih ⊢
            dsimp only [partialSum] at hstep hih ⊢
            have hnat1 : (k'' + 1 + 1) * (m + p m) = (k'' + 1) * (m + p m) + (m + p m) := by ring
            have hnat2 : (((k'' + 1) * (m + p m) : ℕ) : ℤ) + (m : ℤ) =
                (((k'' + 1) * (m + p m) + m : ℕ) : ℤ) := by push_cast; ring
            rw [hnat1, hstep, zero_add, hih, hblock, hnat2]
            ring
      have htot2 : partialSum X (k * (m + p m)) ω =
          partialSum X (k * m) ω + shiftedPartialSum X ((k * m : ℕ) : ℤ) (k * p m) ω := by
        have hnat : k * (m + p m) = k * m + k * p m := by ring
        rw [hnat]; simpa [partialSum] using shiftedPartialSum_add X 0 (k * m) (k * p m) ω
      have htail : shiftedPartialSum X ((k * m : ℕ) : ℤ) (k * p m) ω =
          shiftedPartialSum X ((k * m : ℕ) : ℤ) ((k - 1) * p m) ω +
            shiftedPartialSum X (((k - 1) * (m + p m) + m : ℕ) : ℤ) (p m) ω := by
        have hnat1 : k * p m = (k - 1) * p m + p m := by
          cases k with | zero => omega | succ k' => simp [Nat.succ_mul]
        have hnat2 : ((k * m : ℕ) : ℤ) + (((k - 1) * p m : ℕ) : ℤ) =
            (((k - 1) * (m + p m) + m : ℕ) : ℤ) := by
          cases k with | zero => omega | succ k' => push_cast; ring
        rw [hnat1, shiftedPartialSum_add, hnat2]
      dsimp only [partialSum] at htot htot2 ⊢
      linarith
    have hG_std : Real.sqrt Var[fun ω ↦ ∑ j ∈ Finset.range (k - 1),
        shiftedPartialSum X ((j * (m + p m) + m : ℕ) : ℤ) (p m) ω; μ] ≤
        ((k - 1 : ℕ) : ℝ) * partialSumStd X μ (p m) := by
      induction (k - 1) with
      | zero =>
        have h0 : (fun _ : Ω ↦ (0 : ℝ)) = 0 := rfl; simp [h0]
      | succ s ihs =>
        have hsp : (fun ω ↦ ∑ j ∈ Finset.range (s + 1),
            shiftedPartialSum X ((j * (m + p m) + m : ℕ) : ℤ) (p m) ω) =
            fun ω ↦ (∑ j ∈ Finset.range s,
              shiftedPartialSum X ((j * (m + p m) + m : ℕ) : ℤ) (p m) ω) +
              shiftedPartialSum X ((s * (m + p m) + m : ℕ) : ℤ) (p m) ω := by
          ext ω; rw [Finset.sum_range_succ]
        rw [hsp]
        have hle := std_add_le
          (memLp_finsetSum (Finset.range s) fun j _ ↦
            memLp_shiftedPartialSum hX hstat hX2 ((j * (m + p m) + m : ℕ) : ℤ) (p m))
          (memLp_shiftedPartialSum hX hstat hX2 ((s * (m + p m) + m : ℕ) : ℤ) (p m))
        rw [variance_shiftedPartialSum_eq hX hstat _ (p m)] at hle
        change _ ≤ _ + partialSumStd X μ (p m) at hle
        have hs1 : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := Nat.cast_succ s
        rw [hs1]
        linarith
    have hT_std : partialSumStd X μ ((k - 1) * p m) ≤
        ((k - 1 : ℕ) : ℝ) * partialSumStd X μ (p m) := by
      induction (k - 1) with
      | zero => simp
      | succ s ihs =>
        have hnat : (s + 1) * p m = s * p m + p m := by ring
        rw [hnat]
        have hle := partialSumStd_add_le hX hstat hX2 (s * p m) (p m)
        push_cast; linarith
    have habs_diff := abs_std_sub_le_std_sub (memLp_shiftedPartialSum hX hstat hX2 0 (k * m)) hB
    rw [hdiff_id] at habs_diff
    have hsub_le := std_sub_le
      (memLp_finsetSum (Finset.range (k - 1)) fun j _ ↦
        memLp_shiftedPartialSum hX hstat hX2 ((j * (m + p m) + m : ℕ) : ℤ) (p m))
      (memLp_shiftedPartialSum hX hstat hX2 ((k * m : ℕ) : ℤ) ((k - 1) * p m))
    rw [variance_shiftedPartialSum_eq hX hstat _ ((k - 1) * p m)] at hsub_le
    change _ ≤ _ + partialSumStd X μ ((k - 1) * p m) at hsub_le
    change |partialSumStd X μ (k * m) - Real.sqrt Var[B; μ]| ≤ _ at habs_diff
    have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    have hnum_le : |partialSumStd X μ (k * m) - Real.sqrt Var[B; μ]| ≤
        (2 * (k : ℝ)) * partialSumStd X μ (p m) := by
      nlinarith [partialSumStd_nonneg X μ (p m)]
    exact (div_le_div_of_nonneg_right hnum_le (partialSumStd_nonneg X μ m)).trans_eq
      (mul_div_assoc _ _ _)
  have hB_var : Tendsto (fun m ↦
      Var[fun ω ↦ ∑ j ∈ Finset.range k,
        shiftedPartialSum X ((j * (m + p m) : ℕ) : ℤ) m ω; μ] / Var[partialSum X m; μ])
      atTop (𝓝 (k : ℝ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdom : Tendsto (fun m ↦
        (k : ℝ) * ((k : ℝ) - 1) * processRhoMixing X μ (p m + 1)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m ↦ processRhoMixing X μ (p m + 1)) atTop (𝓝 0) :=
        hmix.comp (tendsto_add_atTop_nat 1 |>.comp hp_atTop)
      simpa using h0.const_mul ((k : ℝ) * ((k : ℝ) - 1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (.of_forall fun _ ↦ norm_nonneg _) ((eventually_gt_atTop 0).mono fun m hm ↦ ?_)
    have hv_pos := ibragimov_variance_pos hX hstat hX2 hvar_inf hm
    have hv_std_pos : 0 < partialSumStd X μ m ^ 2 := by rw [sq_partialSumStd]; exact hv_pos
    rw [Real.norm_eq_abs, ← sq_partialSumStd,
      show Var[fun ω ↦ ∑ j ∈ Finset.range k,
          shiftedPartialSum X ((j * (m + p m) : ℕ) : ℤ) m ω; μ] /
          partialSumStd X μ m ^ 2 - (k : ℝ) =
        (Var[fun ω ↦ ∑ j ∈ Finset.range k,
          shiftedPartialSum X ((j * (m + p m) : ℕ) : ℤ) m ω; μ] -
          (k : ℝ) * partialSumStd X μ m ^ 2) /
          partialSumStd X μ m ^ 2 by
        rw [sub_div, mul_div_cancel_right₀ _ hv_std_pos.ne'],
      abs_div, abs_of_pos hv_std_pos, div_le_iff₀ hv_std_pos]
    exact variance_separated_blocks_sub_le hX hstat hX2 k m (p m)
  have hB_std_ratio : Tendsto (fun m ↦
      Real.sqrt Var[fun ω ↦ ∑ j ∈ Finset.range k,
        shiftedPartialSum X ((j * (m + p m) : ℕ) : ℤ) m ω; μ] / partialSumStd X μ m)
      atTop (𝓝 (Real.sqrt k)) := by
    have hsq := (Real.continuous_sqrt.tendsto (k : ℝ)).comp hB_var
    refine hsq.congr' ((eventually_gt_atTop 0).mono fun m hm ↦ ?_)
    dsimp only [Function.comp_apply, partialSumStd]
    rw [Real.sqrt_div (variance_nonneg _ μ)]
  have hstd_ratio : Tendsto (fun m ↦ partialSumStd X μ (k * m) / partialSumStd X μ m)
      atTop (𝓝 (Real.sqrt k)) := by
    have h1 := hB_std_ratio.add hB_diff
    have h2 := hB_std_ratio.sub hB_diff
    rw [add_zero] at h1; rw [sub_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 h1
      ((eventually_gt_atTop 0).mono fun m hm ↦ ?_)
      ((eventually_gt_atTop 0).mono fun m hm ↦ ?_)
    · have hpos : 0 < partialSumStd X μ m :=
        Real.sqrt_pos.mpr (ibragimov_variance_pos hX hstat hX2 hvar_inf hm)
      rw [← sub_div]
      refine div_le_div_of_nonneg_right ?_ hpos.le
      linarith [(abs_le.mp (le_rfl :
        |partialSumStd X μ (k * m) - Real.sqrt Var[fun ω ↦ ∑ j ∈ Finset.range k,
          shiftedPartialSum X ((j * (m + p m) : ℕ) : ℤ) m ω; μ]| ≤ _)).1]
    · have hpos : 0 < partialSumStd X μ m :=
        Real.sqrt_pos.mpr (ibragimov_variance_pos hX hstat hX2 hvar_inf hm)
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hpos.le
      linarith [(abs_le.mp (le_rfl :
        |partialSumStd X μ (k * m) - Real.sqrt Var[fun ω ↦ ∑ j ∈ Finset.range k,
          shiftedPartialSum X ((j * (m + p m) : ℕ) : ℤ) m ω; μ]| ≤ _)).2]
  refine ((hstd_ratio.mul hstd_ratio).congr'
    ((eventually_gt_atTop 0).mono fun m _ ↦ ?_)).trans_eq ?_
  · rw [← sq, div_pow, sq_partialSumStd, sq_partialSumStd]
  · congr 1; exact Real.mul_self_sqrt (Nat.cast_nonneg k)

private lemma exists_partialSumStd_sub_le_three_mul {X : ℤ → Ω → ℝ}
    (hX : ∀ t : ℤ, Measurable (X t))
    (hstat : IsStationaryIntLaw (μ.map fun ω t ↦ X t ω)) (hX2 : MemLp (X 0) 2 μ)
    (hmix : IsRhoMixing X μ)
    (hvar_inf : Tendsto (fun n ↦ Var[partialSum X n; μ]) atTop atTop) :
    ∃ Q₀ : ℕ, ∀ r q : ℕ, Q₀ ≤ q → r ≤ q →
      partialSumStd X μ r ≤ 3 * partialSumStd X μ q := by
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.mp
    ((tendsto_order.mp hmix).2 (1 / 4 : ℝ) (by norm_num))
  have hrho_p₀ : processRhoMixing X μ (p₀ + 1) ≤ 1 / 4 :=
    (processRhoMixing_anti X μ (Nat.le_succ p₀)).trans (hp₀ p₀ le_rfl).le
  let B₀ : ℝ := (p₀ : ℝ) * partialSumStd X μ 1 + partialSumStd X μ p₀ + 1
  obtain ⟨Q₁, hQ₁⟩ := eventually_atTop.mp (tendsto_atTop.mp hvar_inf (B₀ ^ 2))
  refine ⟨max Q₁ (p₀ + 1), fun r q hq hrq ↦ ?_⟩
  have hq_std : B₀ ≤ partialSumStd X μ q := by
    have hv := hQ₁ q ((le_max_left _ _).trans hq)
    dsimp only [partialSumStd]
    have hB₀_pos : 0 < B₀ := by
      have := partialSumStd_nonneg X μ 1
      have := partialSumStd_nonneg X μ p₀
      dsimp only [B₀]; positivity
    rw [← Real.sqrt_sq hB₀_pos.le]
    exact Real.sqrt_le_sqrt hv
  by_cases hgap : q - r ≤ p₀
  · have hq_eq : r + (q - r) = q := by omega
    have hdiff := abs_partialSumStd_add_sub_le hX hstat hX2 r (q - r)
    rw [hq_eq] at hdiff
    have hrem : partialSumStd X μ (q - r) ≤ ((q - r : ℕ) : ℝ) * partialSumStd X μ 1 := by
      induction (q - r) with
      | zero => simp
      | succ s ihs =>
        have hle := partialSumStd_add_le hX hstat hX2 s 1
        push_cast; linarith
    have hgap_r : ((q - r : ℕ) : ℝ) ≤ (p₀ : ℝ) := by exact_mod_cast hgap
    have := partialSumStd_nonneg X μ 1
    have := partialSumStd_nonneg X μ p₀
    have hrem_p₀ : partialSumStd X μ (q - r) ≤ (p₀ : ℝ) * partialSumStd X μ 1 :=
      hrem.trans (by gcongr)
    have := partialSumStd_nonneg X μ q
    dsimp only [B₀] at hq_std
    linarith [(abs_le.mp hdiff).1]
  · rw [not_le] at hgap
    set s : ℕ := q - r - p₀
    have hq_decomp : q = r + p₀ + s := by omega
    let W : Ω → ℝ := fun ω ↦ partialSum X r ω + shiftedPartialSum X ((r + p₀ : ℕ) : ℤ) s ω
    have hB1 : MemLp (partialSum X r) 2 μ := memLp_shiftedPartialSum hX hstat hX2 0 r
    have hB2 : MemLp (shiftedPartialSum X ((r + p₀ : ℕ) : ℤ) s) 2 μ :=
      memLp_shiftedPartialSum hX hstat hX2 ((r + p₀ : ℕ) : ℤ) s
    have hW_diff : (fun ω ↦ shiftedPartialSum X 0 q ω - W ω) =
        shiftedPartialSum X (r : ℤ) p₀ := by
      ext ω
      have h1 : partialSum X q ω =
          partialSum X (r + p₀) ω + shiftedPartialSum X ((r + p₀ : ℕ) : ℤ) s ω := by
        rw [hq_decomp]; simpa [partialSum] using shiftedPartialSum_add X 0 (r + p₀) s ω
      have h2 : partialSum X (r + p₀) ω =
          partialSum X r ω + shiftedPartialSum X (r : ℤ) p₀ ω := by
        simpa [partialSum] using shiftedPartialSum_add X 0 r p₀ ω
      dsimp only [W, partialSum] at h1 h2 ⊢; linarith
    have habs_W := abs_std_sub_le_std_sub (memLp_shiftedPartialSum hX hstat hX2 0 q) (hB1.add hB2)
    change |partialSumStd X μ q - Real.sqrt Var[W; μ]| ≤
      Real.sqrt Var[fun ω ↦ shiftedPartialSum X 0 q ω - W ω; μ] at habs_W
    rw [hW_diff, variance_shiftedPartialSum_eq hX hstat (r : ℤ) p₀] at habs_W
    have hcov_W : |cov[partialSum X r, shiftedPartialSum X ((r + p₀ : ℕ) : ℤ) s; μ]| ≤
        (1 / 4 : ℝ) * partialSumStd X μ r * partialSumStd X μ s := by
      have hm1 : Measurable[pastSigma X (r : ℤ)] (partialSum X r) := by
        have h0 : (0 : ℤ) + (r : ℤ) = (r : ℤ) := zero_add _
        rw [← h0]; exact measurable_pastSigma_shiftedPartialSum (X := X) 0 r
      have hm2 : Measurable[futureSigma X ((r : ℤ) + ((p₀ + 1 : ℕ) : ℤ))]
          (shiftedPartialSum X ((r + p₀ : ℕ) : ℤ) s) := by
        have heq : ((r : ℤ) + ((p₀ + 1 : ℕ) : ℤ)) = ((r + p₀ : ℕ) : ℤ) + 1 := by push_cast; ring
        rw [heq]; exact measurable_futureSigma_shiftedPartialSum ((r + p₀ : ℕ) : ℤ) s
      have h1 := abs_cov_le_rhoMixing_mul_sqrt_var hm1 hm2 hB1 hB2
      rw [variance_shiftedPartialSum_eq hX hstat ((r + p₀ : ℕ) : ℤ) s] at h1
      have hrho := rhoMixing_pastSigma_futureSigma_le X μ (r : ℤ) (p₀ + 1)
      have hnn_r := partialSumStd_nonneg X μ r
      have hnn_s := partialSumStd_nonneg X μ s
      dsimp only [partialSumStd] at hnn_r hnn_s ⊢
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hrho.trans hrho_p₀) hnn_r) hnn_s)
    have hW_var : (3 / 4 : ℝ) * partialSumStd X μ r ^ 2 ≤ Var[W; μ] := by
      have hv : Var[W; μ] = partialSumStd X μ r ^ 2 + partialSumStd X μ s ^ 2 +
          2 * cov[partialSum X r, shiftedPartialSum X ((r + p₀ : ℕ) : ℤ) s; μ] := by
        change Var[partialSum X r + shiftedPartialSum X ((r + p₀ : ℕ) : ℤ) s; μ] = _
        rw [variance_add hB1 hB2, variance_shiftedPartialSum_eq hX hstat ((r + p₀ : ℕ) : ℤ) s,
          ← sq_partialSumStd, ← sq_partialSumStd]
        ring
      have hsq_nn : 0 ≤ (partialSumStd X μ r - 2 * partialSumStd X μ s) ^ 2 := sq_nonneg _
      have hsq_id : (partialSumStd X μ r - 2 * partialSumStd X μ s) ^ 2 =
          partialSumStd X μ r ^ 2 - 4 * (partialSumStd X μ r * partialSumStd X μ s) +
            4 * partialSumStd X μ s ^ 2 := by ring
      rw [hsq_id] at hsq_nn
      have hab_nn : 0 ≤ partialSumStd X μ r * partialSumStd X μ s :=
        mul_nonneg (partialSumStd_nonneg X μ r) (partialSumStd_nonneg X μ s)
      have hcov_lo : -(partialSumStd X μ r * partialSumStd X μ s) ≤
          4 * cov[partialSum X r, shiftedPartialSum X ((r + p₀ : ℕ) : ℤ) s; μ] := by
        linarith [(abs_le.mp hcov_W).1]
      linarith
    have hW_std : (3 / 4 : ℝ) * partialSumStd X μ r ≤ Real.sqrt Var[W; μ] := by
      have hsq : ((3 / 4 : ℝ) * partialSumStd X μ r) ^ 2 ≤ Var[W; μ] := by
        nlinarith [sq_nonneg (partialSumStd X μ r)]
      exact (Real.sqrt_le_sqrt hsq).trans_eq'
        (Real.sqrt_sq (mul_nonneg (by norm_num) (partialSumStd_nonneg X μ r)))
    change |partialSumStd X μ q - Real.sqrt Var[W; μ]| ≤ partialSumStd X μ p₀ at habs_W
    have := partialSumStd_nonneg X μ r
    have := partialSumStd_nonneg X μ 1
    have := partialSumStd_nonneg X μ p₀
    have := partialSumStd_nonneg X μ q
    have : 0 ≤ (p₀ : ℝ) * partialSumStd X μ 1 := by positivity
    dsimp only [B₀] at hq_std
    linarith [(abs_le.mp habs_W).1]

/-- Asymptotic monotonicity of partial-sum variances: for every $\varepsilon > 0$, there exists
$N \in \mathbb{N}$ such that $(1 - \varepsilon)\mathrm{Var}_\mu(S_m) \le \mathrm{Var}_\mu(S_n)$
for all $N \le m \le n$. -/
theorem ibragimov_variance_almost_mono {X : ℤ → Ω → ℝ} (hX : ∀ t : ℤ, Measurable (X t))
    (hstat : IsStationaryIntLaw (μ.map fun ω t ↦ X t ω)) (hX2 : MemLp (X 0) 2 μ)
    (hmix : IsRhoMixing X μ)
    (hvar_inf : Tendsto (fun n ↦ Var[partialSum X n; μ]) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n →
      (1 - ε) * Var[partialSum X m; μ] ≤ Var[partialSum X n; μ] := by
  by_cases hε1 : 1 ≤ ε
  · refine ⟨0, fun m n _ _ ↦ ?_⟩
    have h1 : 1 - ε ≤ 0 := by linarith
    have hv : 0 ≤ Var[partialSum X m; μ] := variance_nonneg _ μ
    exact (mul_nonpos_of_nonpos_of_nonneg h1 hv).trans (variance_nonneg _ μ)
  rw [not_le] at hε1
  let δ : ℝ := 1 - Real.sqrt (1 - ε)
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; rw [sub_pos, Real.sqrt_lt' (by norm_num)]; linarith
  have hδ_lt1 : δ < 1 := by
    dsimp only [δ]; linarith [Real.sqrt_pos.mpr (show 0 < 1 - ε by linarith)]
  obtain ⟨Q₀, hQ₀⟩ := exists_partialSumStd_sub_le_three_mul hX hstat hX2 hmix hvar_inf
  let K : ℕ := Nat.ceil ((24 / δ) ^ 2) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hK_sqrt : 24 / δ ≤ Real.sqrt K := by
    rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
    exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hfin : ∀ L ∈ Finset.Icc 1 K, ∃ Q_L : ℕ, ∀ q : ℕ, Q_L ≤ q →
      |partialSumStd X μ (L * q) - Real.sqrt L * partialSumStd X μ q| ≤
        (δ / 4) * Real.sqrt L * partialSumStd X μ q := by
    intro L hL
    have hL1 : 1 ≤ L := (Finset.mem_Icc.mp hL).1
    have hL_pos : (0 : ℝ) < Real.sqrt L := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL1)
    have hrat := ibragimov_variance_ratio_mul_nat hX hstat hX2 hmix hvar_inf hL1
    have hsqrt_rat : Tendsto (fun q ↦ partialSumStd X μ (L * q) / partialSumStd X μ q)
        atTop (𝓝 (Real.sqrt L)) := by
      have hsq := (Real.continuous_sqrt.tendsto (L : ℝ)).comp hrat
      refine hsq.congr' ((eventually_gt_atTop 0).mono fun q _ ↦ ?_)
      dsimp only [Function.comp_apply, partialSumStd]
      rw [Real.sqrt_div (variance_nonneg _ μ)]
    have hev := (Metric.tendsto_atTop.mp hsqrt_rat ((δ / 4) * Real.sqrt L) (by positivity))
    obtain ⟨Q_L, hQ_L⟩ := hev
    refine ⟨max Q_L 1, fun q hq ↦ ?_⟩
    have hq1 : 1 ≤ q := (le_max_right _ _).trans hq
    have hpos : 0 < partialSumStd X μ q :=
      Real.sqrt_pos.mpr (ibragimov_variance_pos hX hstat hX2 hvar_inf hq1)
    have hd := hQ_L q ((le_max_left _ _).trans hq)
    rw [Real.dist_eq, div_sub' hpos.ne', abs_div, abs_of_pos hpos,
      div_lt_iff₀ hpos] at hd
    rw [mul_comm (partialSumStd X μ q) (Real.sqrt L)] at hd
    exact hd.le
  choose Q_L hQ_L using hfin
  let Q_max : ℕ := (Finset.Icc 1 K).sup fun L ↦ if h : L ∈ Finset.Icc 1 K then Q_L L h else 0
  let B₁ : ℝ := (4 * (K : ℝ) * partialSumStd X μ 1) / (δ * Real.sqrt K) + 1
  obtain ⟨Q_big, hQ_big⟩ := eventually_atTop.mp (tendsto_atTop.mp hvar_inf (B₁ ^ 2))
  let Q_star : ℕ := max (max Q₀ Q_max) (max Q_big (K + 1))
  refine ⟨K * Q_star, fun m n hm hmn ↦ ?_⟩
  set q : ℕ := n / K
  have hq_ge : Q_star ≤ q := by
    have : K * Q_star ≤ n := hm.trans hmn
    exact (Nat.le_div_iff_mul_le hK_pos).mpr (by simpa [mul_comm] using this)
  have hq_Q₀ : Q₀ ≤ q := (le_max_left _ _).trans ((le_max_left _ _).trans hq_ge)
  have hq_Qmax : Q_max ≤ q := (le_max_right _ _).trans ((le_max_left _ _).trans hq_ge)
  have hq_Qbig : Q_big ≤ q := (le_max_left _ _).trans ((le_max_right _ _).trans hq_ge)
  have hq_K : K + 1 ≤ q := (le_max_right _ _).trans ((le_max_right _ _).trans hq_ge)
  have hq_std : B₁ ≤ partialSumStd X μ q := by
    have hv := hQ_big q hq_Qbig
    dsimp only [partialSumStd]
    have hB₁_pos : 0 < B₁ := by
      have := partialSumStd_nonneg X μ 1
      dsimp only [B₁]; positivity
    rw [← Real.sqrt_sq hB₁_pos.le]
    exact Real.sqrt_le_sqrt hv
  have hn_div : n = K * q + n % K := (Nat.div_add_mod n K).symm
  have hn_rem_lt : n % K < K := Nat.mod_lt n hK_pos
  have hK_mem : K ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hK_pos, le_rfl⟩
  have hKq_lo : (1 - δ / 4) * Real.sqrt K * partialSumStd X μ q ≤ partialSumStd X μ (K * q) := by
    have hsup : Q_L K hK_mem ≤ Q_max := by
      simpa [Q_max, hK_mem] using
        Finset.le_sup (f := fun L ↦ if h : L ∈ Finset.Icc 1 K then Q_L L h else 0) hK_mem
    have hle := hQ_L K hK_mem q (hsup.trans hq_Qmax)
    linarith [(abs_le.mp hle).1]
  have hn_rem_std : partialSumStd X μ (n % K) ≤ (K : ℝ) * partialSumStd X μ 1 := by
    have hle : partialSumStd X μ (n % K) ≤ ((n % K : ℕ) : ℝ) * partialSumStd X μ 1 := by
      induction (n % K) with
      | zero => simp
      | succ s ihs =>
        have h1 := partialSumStd_add_le hX hstat hX2 s 1
        push_cast; linarith
    have hk_le : ((n % K : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hn_rem_lt.le
    calc
      partialSumStd X μ (n % K) ≤ ((n % K : ℕ) : ℝ) * partialSumStd X μ 1 := hle
      _ ≤ (K : ℝ) * partialSumStd X μ 1 := by gcongr; exact partialSumStd_nonneg X μ 1
  have hn_lo : (1 - δ / 2) * Real.sqrt K * partialSumStd X μ q ≤ partialSumStd X μ n := by
    have hdiff := abs_partialSumStd_add_sub_le hX hstat hX2 (K * q) (n % K)
    rw [← hn_div] at hdiff
    have hrem_bd : (K : ℝ) * partialSumStd X μ 1 ≤ (δ / 4) * Real.sqrt K * partialSumStd X μ q := by
      have hpos_den : 0 < δ * Real.sqrt K := by positivity
      have h1 : (4 * (K : ℝ) * partialSumStd X μ 1) / (δ * Real.sqrt K) ≤
          partialSumStd X μ q := by dsimp only [B₁] at hq_std; linarith
      rw [div_le_iff₀ hpos_den] at h1
      linarith
    linarith [(abs_le.mp hdiff).1]
  set L : ℕ := m / q
  have hq_pos : 0 < q := by omega
  have hm_div : m = L * q + m % q := by
    have := (Nat.div_add_mod m q).symm; dsimp only [L]; linarith [Nat.mul_comm q (m / q)]
  have hm_rem_lt : m % q < q := Nat.mod_lt m hq_pos
  have hL_le_K : L ≤ K := by
    have h1 : m < (K + 1) * q := by
      have : n < K * q + q := by omega
      linarith [show K * q + q = (K + 1) * q by ring]
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hq_pos).mpr h1)
  have hm_rem_std : partialSumStd X μ (m % q) ≤ 3 * partialSumStd X μ q :=
    hQ₀ (m % q) q hq_Q₀ hm_rem_lt.le
  have hLq_up : partialSumStd X μ (L * q) ≤ (1 + δ / 4) * Real.sqrt K * partialSumStd X μ q := by
    rcases eq_or_ne L 0 with hL0 | hL_ne0
    · simp only [hL0, zero_mul, partialSumStd_zero]
      have := partialSumStd_nonneg X μ q
      positivity
    · have hL_mem : L ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hL_ne0, hL_le_K⟩
      have hsup : Q_L L hL_mem ≤ Q_max := by
        simpa [Q_max, hL_mem] using
          Finset.le_sup (f := fun L ↦ if h : L ∈ Finset.Icc 1 K then Q_L L h else 0) hL_mem
      have hle := hQ_L L hL_mem q (hsup.trans hq_Qmax)
      have hL_sqrt : Real.sqrt L ≤ Real.sqrt K :=
        Real.sqrt_le_sqrt (by exact_mod_cast hL_le_K)
      have := partialSumStd_nonneg X μ q
      have h1 : partialSumStd X μ (L * q) ≤ (1 + δ / 4) * Real.sqrt L * partialSumStd X μ q := by
        linarith [(abs_le.mp hle).2]
      calc
        partialSumStd X μ (L * q)
            ≤ (1 + δ / 4) * Real.sqrt L * partialSumStd X μ q := h1
        _ ≤ (1 + δ / 4) * Real.sqrt K * partialSumStd X μ q := by gcongr
  have h3_le : (3 : ℝ) ≤ (δ / 4) * Real.sqrt K := by
    have : 24 ≤ δ * Real.sqrt K := by linarith [(div_le_iff₀ hδ_pos).mp hK_sqrt]
    linarith
  have hm_up : partialSumStd X μ m ≤ (1 + δ / 2) * Real.sqrt K * partialSumStd X μ q := by
    have hsplit : partialSumStd X μ m ≤ partialSumStd X μ (L * q) + partialSumStd X μ (m % q) := by
      conv_lhs => rw [hm_div]
      exact partialSumStd_add_le hX hstat hX2 _ _
    have := partialSumStd_nonneg X μ q
    nlinarith
  have hstd_mono : (1 - δ) * partialSumStd X μ m ≤ partialSumStd X μ n := by
    have hcoeff : (1 - δ) * (1 + δ / 2) ≤ 1 - δ / 2 := by nlinarith [sq_nonneg δ]
    have hnn : 0 ≤ Real.sqrt K * partialSumStd X μ q :=
      mul_nonneg (Real.sqrt_nonneg _) (partialSumStd_nonneg X μ q)
    have hprod : (1 - δ) * ((1 + δ / 2) * Real.sqrt K * partialSumStd X μ q) ≤
        (1 - δ / 2) * Real.sqrt K * partialSumStd X μ q := by
      calc
        (1 - δ) * ((1 + δ / 2) * Real.sqrt K * partialSumStd X μ q)
            = ((1 - δ) * (1 + δ / 2)) * (Real.sqrt K * partialSumStd X μ q) := by ring
        _ ≤ (1 - δ / 2) * (Real.sqrt K * partialSumStd X μ q) := by gcongr
        _ = (1 - δ / 2) * Real.sqrt K * partialSumStd X μ q := by ring
    have h1 : (1 - δ) * partialSumStd X μ m ≤
        (1 - δ) * ((1 + δ / 2) * Real.sqrt K * partialSumStd X μ q) := by
      gcongr
    linarith
  have hsq_mono : ((1 - δ) * partialSumStd X μ m) ^ 2 ≤ partialSumStd X μ n ^ 2 := by
    have h1 : 0 ≤ (1 - δ) * partialSumStd X μ m :=
      mul_nonneg (by linarith) (partialSumStd_nonneg X μ m)
    nlinarith [partialSumStd_nonneg X μ n]
  rw [mul_pow, sq_partialSumStd, sq_partialSumStd] at hsq_mono
  have h1mδ_sq : (1 - δ) ^ 2 = 1 - ε := by
    have : 1 - δ = Real.sqrt (1 - ε) := by dsimp only [δ]; ring
    rw [this, Real.sq_sqrt (by linarith)]
  rwa [h1mδ_sq] at hsq_mono

/-- Ibragimov's variance slow-variation theorem: under $\rho$-mixing and
$\mathrm{Var}_\mu(S_n) \to \infty$, the function
$h(x) = \mathrm{Var}_\mu(S_{\lfloor x \rfloor_+}) / x$ is slowly varying at $+\infty$. -/
theorem ibragimov_isSlowlyVarying_variance_div {X : ℤ → Ω → ℝ} (hX : ∀ t : ℤ, Measurable (X t))
    (hstat : IsStationaryIntLaw (μ.map fun ω t ↦ X t ω)) (hX2 : MemLp (X 0) 2 μ)
    (hmix : IsRhoMixing X μ)
    (hvar_inf : Tendsto (fun n ↦ Var[partialSum X n; μ]) atTop atTop) :
    Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ Var[partialSum X ⌊x⌋₊; μ] / x) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_pos (ibragimov_variance_pos hX hstat hX2 hvar_inf
      (Nat.le_floor (by exact_mod_cast hx : ((1 : ℕ) : ℝ) ≤ x))) (by linarith)
  · intro c hc
    have hstep1 : Tendsto (fun m : ℕ ↦ Var[partialSum X (m + 1); μ] / Var[partialSum X m; μ])
        atTop (𝓝 1) := by
      have hstd1 : Tendsto (fun m : ℕ ↦ partialSumStd X μ (m + 1) / partialSumStd X μ m)
          atTop (𝓝 1) := by
        have hdom : Tendsto (fun m : ℕ ↦ 1 + partialSumStd X μ 1 / partialSumStd X μ m)
            atTop (𝓝 1) := by
          have h0 : Tendsto (fun m : ℕ ↦ partialSumStd X μ 1 / partialSumStd X μ m)
              atTop (𝓝 0) := by
            have hinf_std : Tendsto (fun m : ℕ ↦ partialSumStd X μ m) atTop atTop :=
              tendsto_sqrt_atTop.comp hvar_inf
            simpa using tendsto_const_nhds.div_atTop hinf_std
          simpa using tendsto_const_nhds.add h0
        have hsub : Tendsto (fun m : ℕ ↦ 1 - partialSumStd X μ 1 / partialSumStd X μ m)
            atTop (𝓝 1) := by
          have h0 : Tendsto (fun m : ℕ ↦ partialSumStd X μ 1 / partialSumStd X μ m)
              atTop (𝓝 0) := by
            have hinf_std : Tendsto (fun m : ℕ ↦ partialSumStd X μ m) atTop atTop :=
              tendsto_sqrt_atTop.comp hvar_inf
            simpa using tendsto_const_nhds.div_atTop hinf_std
          simpa using tendsto_const_nhds.sub h0
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub hdom
          ((eventually_gt_atTop 0).mono fun m hm ↦ ?_)
          ((eventually_gt_atTop 0).mono fun m hm ↦ ?_)
        · have hpos : 0 < partialSumStd X μ m :=
            Real.sqrt_pos.mpr (ibragimov_variance_pos hX hstat hX2 hvar_inf hm)
          have hdiff := (abs_le.mp (abs_partialSumStd_add_sub_le hX hstat hX2 m 1)).1
          rw [one_sub_div hpos.ne']
          exact div_le_div_of_nonneg_right (by linarith) hpos.le
        · have hpos : 0 < partialSumStd X μ m :=
            Real.sqrt_pos.mpr (ibragimov_variance_pos hX hstat hX2 hvar_inf hm)
          have hadd := partialSumStd_add_le hX hstat hX2 m 1
          rw [one_add_div hpos.ne']
          exact div_le_div_of_nonneg_right (by linarith) hpos.le
      refine ((hstd1.mul hstd1).congr' ((eventually_gt_atTop 0).mono fun m _ ↦ ?_)).trans_eq
        (by norm_num)
      rw [← sq, div_pow, sq_partialSumStd, sq_partialSumStd]
    have hvar_ratio :
        Tendsto (fun x : ℝ ↦ Var[partialSum X ⌊c * x⌋₊; μ] / Var[partialSum X ⌊x⌋₊; μ])
          atTop (𝓝 c) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let δ : ℝ := min (ε / (8 * c + 8)) (1 / 8)
      have hδ_pos : 0 < δ := by positivity
      have hδ_le8 : δ ≤ 1 / 8 := min_le_right _ _
      have hδ_lt1 : δ < 1 := lt_of_le_of_lt hδ_le8 (by norm_num)
      have h1mδ_pos : 0 < 1 - δ := by linarith
      obtain ⟨r₁, hr₁_lo, hr₁_hi⟩ := exists_rat_btwn (show c * (1 - δ) < c by nlinarith)
      obtain ⟨r₂, hr₂_lo, hr₂_hi⟩ := exists_rat_btwn (show c < c * (1 + δ) by nlinarith)
      have hr₁_pos : (0 : ℚ) < r₁ := by
        exact_mod_cast (lt_trans (mul_pos hc h1mδ_pos) hr₁_lo)
      have hr₂_pos : (0 : ℚ) < r₂ := by
        exact_mod_cast (lt_trans hc hr₂_lo)
      let q : ℕ := r₁.den * r₂.den
      let p₁ : ℕ := r₁.num.natAbs * r₂.den
      let p₂ : ℕ := r₂.num.natAbs * r₁.den
      have hq_pos : 0 < q := Nat.mul_pos r₁.pos r₂.pos
      have hq_pos_r : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
      have hp₁_pos : 0 < p₁ := Nat.mul_pos (Int.natAbs_pos.mpr (Rat.num_pos.mpr hr₁_pos).ne') r₂.pos
      have hp₂_pos : 0 < p₂ := Nat.mul_pos (Int.natAbs_pos.mpr (Rat.num_pos.mpr hr₂_pos).ne') r₁.pos
      have hr₁_eq : (p₁ : ℝ) / (q : ℝ) = (r₁ : ℝ) := by
        have hnum : (p₁ : ℝ) = (r₁.num : ℝ) * (r₂.den : ℝ) := by
          have h1 : ((r₁.num.natAbs : ℤ) : ℝ) = (r₁.num : ℝ) := by
            rw [Int.natAbs_of_nonneg (Rat.num_pos.mpr hr₁_pos).le]
          dsimp only [p₁]; rw [Nat.cast_mul, ← Int.cast_natCast, h1]
        dsimp only [q]; rw [hnum, Nat.cast_mul, Rat.cast_def]
        have hd2 : (r₂.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r₂.pos.ne'
        field_simp [hd2]
      have hr₂_eq : (p₂ : ℝ) / (q : ℝ) = (r₂ : ℝ) := by
        have hnum : (p₂ : ℝ) = (r₂.num : ℝ) * (r₁.den : ℝ) := by
          have h1 : ((r₂.num.natAbs : ℤ) : ℝ) = (r₂.num : ℝ) := by
            rw [Int.natAbs_of_nonneg (Rat.num_pos.mpr hr₂_pos).le]
          dsimp only [p₂]; rw [Nat.cast_mul, ← Int.cast_natCast, h1]
        dsimp only [q]; rw [hnum, Nat.cast_mul, Rat.cast_def]
        have hd1 : (r₁.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r₁.pos.ne'
        field_simp [hd1]
      obtain ⟨N_mono, hN_mono⟩ := ibragimov_variance_almost_mono hX hstat hX2 hmix hvar_inf hδ_pos
      have hlim_lo : Tendsto (fun m : ℕ ↦
          ((1 - δ) ^ 2 * (Var[partialSum X (p₁ * m); μ] / Var[partialSum X m; μ])) /
            ((Var[partialSum X (q * (m + 1)); μ] / Var[partialSum X (m + 1); μ]) *
              (Var[partialSum X (m + 1); μ] / Var[partialSum X m; μ])))
          atTop (𝓝 ((1 - δ) ^ 2 * ((p₁ : ℝ) / (q : ℝ)))) := by
        have hnum := (ibragimov_variance_ratio_mul_nat hX hstat hX2 hmix hvar_inf hp₁_pos).const_mul
          ((1 - δ) ^ 2)
        have hden := ((ibragimov_variance_ratio_mul_nat hX hstat hX2 hmix hvar_inf hq_pos).comp
          (tendsto_add_atTop_nat 1)).mul hstep1
        refine (hnum.div hden (by positivity)).trans_eq ?_
        field_simp [hq_pos_r.ne']
      have hlim_hi : Tendsto (fun m : ℕ ↦
          ((Var[partialSum X (p₂ * (m + 1)); μ] / Var[partialSum X (m + 1); μ]) *
              (Var[partialSum X (m + 1); μ] / Var[partialSum X m; μ])) /
            ((1 - δ) ^ 2 * (Var[partialSum X (q * m); μ] / Var[partialSum X m; μ])))
          atTop (𝓝 (((p₂ : ℝ) / (q : ℝ)) / (1 - δ) ^ 2)) := by
        have hnum := ((ibragimov_variance_ratio_mul_nat hX hstat hX2 hmix hvar_inf hp₂_pos).comp
          (tendsto_add_atTop_nat 1)).mul hstep1
        have hden := (ibragimov_variance_ratio_mul_nat hX hstat hX2 hmix hvar_inf hq_pos).const_mul
          ((1 - δ) ^ 2)
        refine (hnum.div hden (by positivity)).trans_eq ?_
        field_simp [hq_pos_r.ne', h1mδ_pos.ne']
      have hδ_mul : (8 * c + 8) * δ ≤ ε := by
        have hmin : δ ≤ ε / (8 * c + 8) := min_le_left _ _
        calc
          (8 * c + 8) * δ ≤ (8 * c + 8) * (ε / (8 * c + 8)) :=
            mul_le_mul_of_nonneg_left hmin (by positivity)
          _ = ε := mul_div_cancel₀ ε (by positivity)
      obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp
        ((tendsto_order.mp hlim_lo).1 (c - ε / 2) (by
          rw [hr₁_eq]
          have h1 : c * (1 - δ) ^ 3 < (1 - δ) ^ 2 * (r₁ : ℝ) := by
            calc
              c * (1 - δ) ^ 3 = (1 - δ) ^ 2 * (c * (1 - δ)) := by ring
              _ < (1 - δ) ^ 2 * (r₁ : ℝ) := by gcongr
          have h2 : 1 - 3 * δ ≤ (1 - δ) ^ 3 := by nlinarith [sq_nonneg δ]
          have h3 : c * (1 - 3 * δ) ≤ c * (1 - δ) ^ 3 := by gcongr
          have h4 : c * (1 - 3 * δ) = c - 3 * (c * δ) := by ring
          have h5 : (8 * c + 8) * δ = 8 * (c * δ) + 8 * δ := by ring
          have hcd_nn : 0 ≤ c * δ := by positivity
          linarith [hδ_pos]))
      obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp
        ((tendsto_order.mp hlim_hi).2 (c + ε / 2) (by
          rw [hr₂_eq, gt_iff_lt, div_lt_iff₀ (sq_pos_of_pos h1mδ_pos)]
          have h2 : 1 - 2 * δ ≤ (1 - δ) ^ 2 := by nlinarith [sq_nonneg δ]
          have h3 : (c + ε / 2) * (1 - 2 * δ) ≤ (c + ε / 2) * (1 - δ) ^ 2 := by gcongr
          have h4 : (c + ε / 2) * (1 - 2 * δ) = c + ε / 2 - 2 * (c * δ) - ε * δ := by ring
          have h5 : c * (1 + δ) = c + c * δ := by ring
          have h6 : (8 * c + 8) * δ = 8 * (c * δ) + 8 * δ := by ring
          have h7 : ε * δ ≤ ε * (1 / 8) := by gcongr
          have hcd_nn : 0 ≤ c * δ := by positivity
          linarith [hδ_pos]))
      let M₀ : ℕ := max (max M₁ M₂) (max N_mono 1)
      refine ⟨(q : ℝ) * (M₀ : ℝ) + (q : ℝ), fun x hx ↦ ?_⟩
      have hx0 : 0 ≤ x := by
        have : 0 ≤ (q : ℝ) * (M₀ : ℝ) + (q : ℝ) := by positivity
        linarith
      set m : ℕ := ⌊x / (q : ℝ)⌋₊
      have hm_ge : M₀ ≤ m := by
        refine Nat.le_floor ?_
        rw [le_div_iff₀ hq_pos_r]
        linarith
      have hm1 : 1 ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm_ge)
      have hm_mono : N_mono ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm_ge)
      have hm_le_xq : (m : ℝ) * (q : ℝ) ≤ x :=
        (le_div_iff₀ hq_pos_r).mp (Nat.floor_le (by positivity))
      have hxq_lt_m1 : x < ((m : ℝ) + 1) * (q : ℝ) := by
        have hlt := Nat.lt_floor_add_one (x / (q : ℝ))
        have hlt' : x / (q : ℝ) < (m : ℝ) + 1 := by simpa [m] using hlt
        exact (div_lt_iff₀ hq_pos_r).mp hlt'
      have hqm_le_flx : q * m ≤ ⌊x⌋₊ := by
        refine Nat.le_floor ?_; push_cast; linarith [mul_comm (m : ℝ) (q : ℝ)]
      have hflx_le_qm1 : ⌊x⌋₊ ≤ q * (m + 1) := by
        have hlt : ⌊x⌋₊ < q * (m + 1) := by
          rw [← Nat.cast_lt (α := ℝ)]
          refine (Nat.floor_le hx0).trans_lt ?_
          push_cast
          linarith [mul_comm (q : ℝ) ((m : ℝ) + 1)]
        exact hlt.le
      have hp1m_le_flcx : p₁ * m ≤ ⌊c * x⌋₊ := by
        refine Nat.le_floor ?_
        have hr1_le : (p₁ : ℝ) ≤ c * (q : ℝ) := by
          have := (div_le_iff₀ hq_pos_r).mp (hr₁_eq.symm ▸ hr₁_hi.le)
          linarith
        push_cast
        calc
          (p₁ : ℝ) * (m : ℝ) ≤ (c * (q : ℝ)) * (m : ℝ) := by gcongr
          _ = c * ((m : ℝ) * (q : ℝ)) := by ring
          _ ≤ c * x := by gcongr
      have hflcx_le_p2m1 : ⌊c * x⌋₊ ≤ p₂ * (m + 1) := by
        have hlt : ⌊c * x⌋₊ < p₂ * (m + 1) := by
          rw [← Nat.cast_lt (α := ℝ)]
          have hr2_ge : c * (q : ℝ) ≤ (p₂ : ℝ) := by
            have := (le_div_iff₀ hq_pos_r).mp (hr₂_eq.symm ▸ hr₂_lo.le)
            linarith
          calc
            (⌊c * x⌋₊ : ℝ) ≤ c * x := Nat.floor_le (by positivity)
            _ < c * (((m : ℝ) + 1) * (q : ℝ)) := by gcongr
            _ = (c * (q : ℝ)) * ((m : ℝ) + 1) := by ring
            _ ≤ (p₂ : ℝ) * ((m : ℝ) + 1) := by gcongr
            _ = ((p₂ * (m + 1) : ℕ) : ℝ) := by push_cast; ring
        exact hlt.le
      have hv_m := ibragimov_variance_pos hX hstat hX2 hvar_inf hm1
      have hv_m1 := ibragimov_variance_pos hX hstat hX2 hvar_inf (Nat.succ_pos m)
      have hv_flx := ibragimov_variance_pos hX hstat hX2 hvar_inf
        ((Nat.mul_pos hq_pos hm1).trans_le hqm_le_flx)
      have hv_qm := ibragimov_variance_pos hX hstat hX2 hvar_inf (Nat.mul_pos hq_pos hm1)
      have hv_qm1 :=
        ibragimov_variance_pos hX hstat hX2 hvar_inf (Nat.mul_pos hq_pos (Nat.succ_pos m))
      have hm_p1 : N_mono ≤ p₁ * m := hm_mono.trans (Nat.le_mul_of_pos_left m hp₁_pos)
      have hm_q : N_mono ≤ q * m := hm_mono.trans (Nat.le_mul_of_pos_left m hq_pos)
      have hm_flx : N_mono ≤ ⌊x⌋₊ := hm_q.trans hqm_le_flx
      have hm_flcx : N_mono ≤ ⌊c * x⌋₊ := hm_p1.trans hp1m_le_flcx
      have hmono1 := hN_mono (p₁ * m) ⌊c * x⌋₊ hm_p1 hp1m_le_flcx
      have hmono2 := hN_mono ⌊c * x⌋₊ (p₂ * (m + 1)) hm_flcx hflcx_le_p2m1
      have hmono3 := hN_mono (q * m) ⌊x⌋₊ hm_q hqm_le_flx
      have hmono4 := hN_mono ⌊x⌋₊ (q * (m + 1)) hm_flx hflx_le_qm1
      have hratio_lo : c - ε / 2 < Var[partialSum X ⌊c * x⌋₊; μ] / Var[partialSum X ⌊x⌋₊; μ] := by
        have h1 := hM₁ m ((le_max_left _ _).trans ((le_max_left _ _).trans hm_ge))
        have hnum_ge : (1 - δ) ^ 2 * Var[partialSum X (p₁ * m); μ] ≤
            (1 - δ) * Var[partialSum X ⌊c * x⌋₊; μ] := by nlinarith
        have hden_le : (1 - δ) * Var[partialSum X ⌊x⌋₊; μ] ≤ Var[partialSum X (q * (m + 1)); μ] :=
          hmono4
        have hquot_id :
            ((1 - δ) ^ 2 * (Var[partialSum X (p₁ * m); μ] / Var[partialSum X m; μ])) /
              ((Var[partialSum X (q * (m + 1)); μ] / Var[partialSum X (m + 1); μ]) *
                (Var[partialSum X (m + 1); μ] / Var[partialSum X m; μ])) =
            ((1 - δ) ^ 2 * Var[partialSum X (p₁ * m); μ]) / Var[partialSum X (q * (m + 1)); μ] := by
          field_simp [hv_m.ne', hv_m1.ne', hv_qm1.ne']
        rw [hquot_id] at h1
        have h2 :
            ((1 - δ) ^ 2 * Var[partialSum X (p₁ * m); μ]) / Var[partialSum X (q * (m + 1)); μ] ≤
              ((1 - δ) * Var[partialSum X ⌊c * x⌋₊; μ]) / ((1 - δ) * Var[partialSum X ⌊x⌋₊; μ]) :=
          div_le_div₀ (mul_nonneg h1mδ_pos.le (variance_nonneg _ μ)) hnum_ge
            (mul_pos h1mδ_pos hv_flx) hden_le
        rw [mul_div_mul_left _ _ h1mδ_pos.ne'] at h2
        linarith
      have hratio_hi : Var[partialSum X ⌊c * x⌋₊; μ] / Var[partialSum X ⌊x⌋₊; μ] < c + ε / 2 := by
        have h1 := hM₂ m ((le_max_right _ _).trans ((le_max_left _ _).trans hm_ge))
        have hquot_id :
            ((Var[partialSum X (p₂ * (m + 1)); μ] / Var[partialSum X (m + 1); μ]) *
                (Var[partialSum X (m + 1); μ] / Var[partialSum X m; μ])) /
              ((1 - δ) ^ 2 * (Var[partialSum X (q * m); μ] / Var[partialSum X m; μ])) =
            Var[partialSum X (p₂ * (m + 1)); μ] / ((1 - δ) ^ 2 * Var[partialSum X (q * m); μ]) := by
          field_simp [hv_m.ne', hv_m1.ne', hv_qm.ne']
        rw [hquot_id] at h1
        have hnum_le :
            (1 - δ) * Var[partialSum X ⌊c * x⌋₊; μ] ≤ Var[partialSum X (p₂ * (m + 1)); μ] :=
          hmono2
        have hden_ge : (1 - δ) ^ 2 * Var[partialSum X (q * m); μ] ≤
            (1 - δ) * Var[partialSum X ⌊x⌋₊; μ] := by nlinarith
        have h2 :
            ((1 - δ) * Var[partialSum X ⌊c * x⌋₊; μ]) / ((1 - δ) * Var[partialSum X ⌊x⌋₊; μ]) ≤
              Var[partialSum X (p₂ * (m + 1)); μ] / ((1 - δ) ^ 2 * Var[partialSum X (q * m); μ]) :=
          div_le_div₀ (variance_nonneg _ μ) hnum_le
            (mul_pos (sq_pos_of_pos h1mδ_pos) hv_qm) hden_ge
        rw [mul_div_mul_left _ _ h1mδ_pos.ne'] at h2
        linarith
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    refine ((hvar_ratio.const_mul c⁻¹).congr' ?_).trans_eq (by rw [inv_mul_cancel₀ hc.ne'])
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hcx : c * x ≠ 0 := mul_ne_zero hc.ne' hx.ne'
    field_simp [hx.ne', hcx]

end StationaryVariance

end ProbabilityTheory
