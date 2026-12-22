module

public import Mathlib.Probability.ProductMeasure
public import PaperLib.Probability.MonteCarlo.SampleAverage
public import PaperLib.Probability.MonteCarlo.Multilevel.Basic
import TauCeti.Probability.StrongLaw

/-!
# Sample-Mean Variance Estimators and Finite-Decision SAA Asymptotic Convergence

This module develops sample-mean variance estimators and asymptotic Sample Average Approximation
(SAA) convergence on finite decision sets under standard Lean axioms:

1. **Sample-mean variance estimator (`ProbabilityTheory`)**:
   `ProbabilityTheory.mcSampleMeanVariance` estimating the variance of the $N$-sample Monte Carlo
   mean by $(N(N-1))^{-1} \sum_{n=0}^{N-1} (y_n - \bar{y}_N)^2 = S_N^2(y) / N$, its unbiasedness
   (`V / N`) under homoscedastic pairwise uncorrelated $L^2(\mu)$ observations via
   `ProbabilityTheory.integral_mcSampleBesselVariance_eq`, and the centered-sum identity
   `ProbabilityTheory.sum_sub_mcSampleMean_eq_zero`.
2. **Asymptotic SAA convergence (`ProbabilityTheory`)**: deterministic argmin stability under
   uniform objective approximation (`ProbabilityTheory.mem_argmin_of_abs_sub_lt`), almost-sure
   convergence of finite-decision SAA optimal values
   (`ProbabilityTheory.tendsto_saaOptimalValue_ae_infinitePi`) and eventual inclusion of empirical
   argmins inside true optimal solutions
   (`ProbabilityTheory.eventually_saaOptimalArgmin_subset_ae_infinitePi`) via the strong law of
   large numbers on i.i.d. product measures, and convergence in probability
   (`ProbabilityTheory.tendsto_measureReal_saaOptimalValue_sub_gt_zero`) via
   `ProbabilityTheory.measureReal_abs_saaOptimalValue_sub_gt_le`.

## Main declarations

* `ProbabilityTheory.mcSampleMeanVariance`, `ProbabilityTheory.mcSampleMeanVariance_def`,
  `ProbabilityTheory.mcSampleMeanVariance_apply`, `ProbabilityTheory.mcSampleMeanVariance_zero`,
  `ProbabilityTheory.mcSampleMeanVariance_one`, `ProbabilityTheory.mcSampleMeanVariance_nonneg`,
  `ProbabilityTheory.mcSampleMeanVariance_eq_div_mcSampleBesselVariance`,
  `ProbabilityTheory.mcSampleMeanVariance_add_const`,
  `ProbabilityTheory.mcSampleMeanVariance_const`,
  `ProbabilityTheory.mcSampleMeanVariance_const_mul`,
  `ProbabilityTheory.integral_mcSampleMeanVariance_eq`,
  `ProbabilityTheory.sum_sub_mcSampleMean_eq_zero`.
* `ProbabilityTheory.mem_argmin_of_abs_sub_lt`,
  `ProbabilityTheory.tendsto_saaOptimalValue_ae_infinitePi`,
  `ProbabilityTheory.eventually_saaOptimalArgmin_subset_ae_infinitePi`,
  `ProbabilityTheory.tendsto_measureReal_saaOptimalValue_sub_gt_zero`.

## References

* Arian Andam, Hossein Hashemi Doulabi, *Operating room planning with pooling downstream beds
  among specialties: A stochastic programming approach*, arXiv:2602.15269 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

section SampleMeanVariance

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The sample-mean variance estimator
$\widehat{\sigma}_{\bar{y}, N}^2 = (N(N-1))^{-1} \sum_{n=0}^{N-1} (y_n - \bar{y}_N)^2$
estimating $\mathrm{Var}(\bar{y}_N) = \sigma^2 / N$ (guarded to $0$ when $N \le 1$). -/
noncomputable def mcSampleMeanVariance (N : ℕ) (y : ℕ → ℝ) : ℝ :=
  ((N : ℝ) * ((N : ℝ) - 1))⁻¹ * ∑ n ∈ Finset.range N, (y n - mcSampleMean N y) ^ 2

lemma mcSampleMeanVariance_def (N : ℕ) (y : ℕ → ℝ) :
    mcSampleMeanVariance N y =
      ((N : ℝ) * ((N : ℝ) - 1))⁻¹ * ∑ n ∈ Finset.range N, (y n - mcSampleMean N y) ^ 2 := by rfl

lemma mcSampleMeanVariance_apply (N : ℕ) (y : ℕ → ℝ) :
    mcSampleMeanVariance N y =
      ((N : ℝ) * ((N : ℝ) - 1))⁻¹ * ∑ n ∈ Finset.range N, (y n - mcSampleMean N y) ^ 2 := by rfl

/-- At $N = 0$ samples, `ProbabilityTheory.mcSampleMeanVariance` vanishes. -/
@[simp]
theorem mcSampleMeanVariance_zero (y : ℕ → ℝ) : mcSampleMeanVariance 0 y = 0 := by
  simp [mcSampleMeanVariance_apply]

/-- For a single sample ($N = 1$), `ProbabilityTheory.mcSampleMeanVariance` vanishes. -/
@[simp]
theorem mcSampleMeanVariance_one (y : ℕ → ℝ) : mcSampleMeanVariance 1 y = 0 := by
  simp [mcSampleMeanVariance_apply]

/-- For $N \ge 2$, the sample-mean variance estimator equals the Bessel-corrected sample variance
divided by $N$: $\widehat{\sigma}_{\bar{y}, N}^2 = S_N^2(y) / N$. -/
theorem mcSampleMeanVariance_eq_div_mcSampleBesselVariance {N : ℕ} (hN : 2 ≤ N) (y : ℕ → ℝ) :
    mcSampleMeanVariance N y = mcSampleBesselVariance N y / (N : ℝ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1_ne : (N : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [mcSampleMeanVariance_apply, mcSampleBesselVariance_apply]
  field_simp [hN_ne, hN1_ne]

/-- For every $N \in \mathbb{N}$, `ProbabilityTheory.mcSampleMeanVariance` is nonnegative. -/
theorem mcSampleMeanVariance_nonneg (N : ℕ) (y : ℕ → ℝ) :
    0 ≤ mcSampleMeanVariance N y := by
  rcases N with _ | _ | m
  · rw [mcSampleMeanVariance_zero]
  · rw [mcSampleMeanVariance_one]
  · rw [mcSampleMeanVariance_eq_div_mcSampleBesselVariance (by omega)]
    exact div_nonneg (mcSampleBesselVariance_nonneg _ y) (Nat.cast_nonneg _)

/-- Translation invariance of `ProbabilityTheory.mcSampleMeanVariance`. -/
theorem mcSampleMeanVariance_add_const (N : ℕ) (y : ℕ → ℝ) (c : ℝ) :
    mcSampleMeanVariance N (fun n ↦ y n + c) = mcSampleMeanVariance N y := by
  rcases N with _ | _ | m
  · rw [mcSampleMeanVariance_zero, mcSampleMeanVariance_zero]
  · rw [mcSampleMeanVariance_one, mcSampleMeanVariance_one]
  · have hN2 : 2 ≤ m + 2 := by omega
    rw [mcSampleMeanVariance_eq_div_mcSampleBesselVariance hN2,
      mcSampleBesselVariance_add_const, ← mcSampleMeanVariance_eq_div_mcSampleBesselVariance hN2]

/-- The sample-mean variance estimator of a constant sequence vanishes. -/
@[simp]
theorem mcSampleMeanVariance_const (N : ℕ) (c : ℝ) :
    mcSampleMeanVariance N (fun _ ↦ c) = 0 := by
  rcases N with _ | _ | m
  · exact mcSampleMeanVariance_zero _
  · exact mcSampleMeanVariance_one _
  · rw [mcSampleMeanVariance_eq_div_mcSampleBesselVariance (by omega),
      mcSampleBesselVariance_const, zero_div]

/-- Quadratic scaling of `ProbabilityTheory.mcSampleMeanVariance` under $y_n \mapsto a y_n$. -/
theorem mcSampleMeanVariance_const_mul (N : ℕ) (a : ℝ) (y : ℕ → ℝ) :
    mcSampleMeanVariance N (fun n ↦ a * y n) = a ^ 2 * mcSampleMeanVariance N y := by
  rcases N with _ | _ | m
  · rw [mcSampleMeanVariance_zero, mcSampleMeanVariance_zero, mul_zero]
  · rw [mcSampleMeanVariance_one, mcSampleMeanVariance_one, mul_zero]
  · have hN2 : 2 ≤ m + 2 := by omega
    rw [mcSampleMeanVariance_eq_div_mcSampleBesselVariance hN2,
      mcSampleMeanVariance_eq_div_mcSampleBesselVariance hN2,
      mcSampleBesselVariance_const_mul, mul_div_assoc]

/-- Unbiasedness of `ProbabilityTheory.mcSampleMeanVariance` under homoscedastic pairwise
uncorrelated observations: on a probability space $(\Omega, \mu)$ with $N \ge 2$, if
$Y_0, \dots, Y_{N-1} \in L^2(\mu)$ have common mean $m$, common variance $V$, and zero pairwise
covariances, then $\int_\Omega \widehat{\sigma}_{\bar{Y}, N}^2\,\mathrm{d}\mu = V / N$. -/
theorem integral_mcSampleMeanVariance_eq [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 2 ≤ N) {Y : ℕ → Ω → ℝ} {m V : ℝ}
    (hY : ∀ n < N, MemLp (Y n) 2 μ) (hm : ∀ n < N, ∫ ω, Y n ω ∂μ = m)
    (hvar : ∀ n < N, variance (Y n) μ = V)
    (hcov : ∀ i < N, ∀ j < N, i ≠ j → cov[Y i, Y j; μ] = 0) :
    ∫ ω, mcSampleMeanVariance N (fun n ↦ Y n ω) ∂μ = V / (N : ℝ) := by
  have heq : (fun ω ↦ mcSampleMeanVariance N (fun n ↦ Y n ω)) =
      fun ω ↦ mcSampleBesselVariance N (fun n ↦ Y n ω) / (N : ℝ) := by
    ext ω
    exact mcSampleMeanVariance_eq_div_mcSampleBesselVariance hN _
  rw [heq, integral_div, integral_mcSampleBesselVariance_eq hN hY hm hvar hcov]

/-- Centered-sum identity: for any $N \ge 1$ and $y : \mathbb{N} \to \mathbb{R}$,
$\sum_{n=0}^{N-1} (y_n - \bar{y}_N) = 0$. -/
theorem sum_sub_mcSampleMean_eq_zero {N : ℕ} (hN : 1 ≤ N) (y : ℕ → ℝ) :
    ∑ n ∈ Finset.range N, (y n - mcSampleMean N y) = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mcSampleMean_apply, ← mul_assoc, mul_inv_cancel₀ hN0, one_mul, sub_self]

end SampleMeanVariance

section AsymptoticSAAConvergence

/-- Deterministic argmin stability under uniform approximation on a finite nonempty decision set
$D$: if every non-optimal $x \in D$ has suboptimality gap at least $\delta$ above $v = \min_D f$
and $|g(x) - f(x)| < \delta / 2$ uniformly on $D$, then every $g$-minimizer in $D$ is an exact
$f$-minimizer. -/
theorem mem_argmin_of_abs_sub_lt {X : Type*} {D : Finset X} (hD : D.Nonempty)
    {f g : X → ℝ} {δ : ℝ}
    (hgap : ∀ x ∈ D, f x ≠ D.inf' hD f → D.inf' hD f + δ ≤ f x)
    (hbound : ∀ x ∈ D, |g x - f x| < δ / 2) :
    ∀ x ∈ D, g x = D.inf' hD g → f x = D.inf' hD f := by
  intro x hx hgx
  by_contra hneq
  have hx_gap : D.inf' hD f + δ ≤ f x := hgap x hx hneq
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := Finset.exists_mem_eq_inf' hD f
  have hg_le : g x ≤ g x₀ := by
    rw [hgx]
    exact Finset.inf'_le g hx₀
  have hbx : f x - δ / 2 < g x := by
    have habs := abs_lt.mp (hbound x hx)
    linarith
  have hbx₀ : g x₀ < D.inf' hD f + δ / 2 := by
    have habs := abs_lt.mp (hbound x₀ hx₀)
    linarith
  linarith

private lemma tendsto_inf'_of_forall_tendsto {X : Type*} {D : Finset X} (hD : D.Nonempty)
    {u : ℕ → X → ℝ} {f : X → ℝ}
    (hu : ∀ x ∈ D, Tendsto (fun N ↦ u N x) atTop (𝓝 (f x))) :
    Tendsto (fun N ↦ D.inf' hD (u N)) atTop (𝓝 (D.inf' hD f)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev : ∀ x ∈ D, ∀ᶠ N in atTop, |u N x - f x| < ε := fun x hx ↦ by
    simpa only [Real.dist_eq] using
      Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp (hu x hx) ε hε)
  have hall : ∀ᶠ N in atTop, ∀ x ∈ D, |u N x - f x| < ε :=
    (Filter.eventually_all_finset D).mpr hev
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hall
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq]
  have hsup : D.sup' hD (fun x ↦ |u N x - f x|) < ε :=
    (Finset.sup'_lt_iff hD).mpr (hN₀ N hN)
  exact (abs_inf'_sub_inf'_le_sup'_abs hD (u N) f).trans_lt hsup

private lemma saaIndexedObjective_fin_eq_inv_smul_sum {X Ξ : Type*}
    (F : X → Ξ → ℝ) (ξ : ℕ → Ξ) (x : X) (N : ℕ) :
    saaIndexedObjective F (fun i : Fin N ↦ ξ i) x =
      (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, F x (ξ i) := by
  rw [saaIndexedObjective_apply, Fintype.card_fin, smul_eq_mul,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ F x (ξ k)) N]

private lemma ae_infinitePi_forall_tendsto_saaIndexedObjective {X Ξ : Type*} [MeasurableSpace Ξ]
    (Q : Measure Ξ) [IsProbabilityMeasure Q] (D : Finset X) (F : X → Ξ → ℝ)
    (hint : ∀ x ∈ D, Integrable (F x) Q) :
    ∀ᵐ ξ ∂(Measure.infinitePi fun _ : ℕ ↦ Q), ∀ x ∈ D,
      Tendsto (fun N : ℕ ↦ saaIndexedObjective F (fun i : Fin N ↦ ξ i) x) atTop
        (𝓝 (∫ y, F x y ∂Q)) := by
  refine (Filter.eventually_all_finset D).mpr fun x hx ↦ ?_
  filter_upwards [TauCeti.Probability.strong_law_ae_infinitePi Q (hint x hx)] with ξ hξ
  simpa only [saaIndexedObjective_fin_eq_inv_smul_sum] using hξ

/-- **Almost-sure asymptotic convergence of SAA optimal values on a finite decision set**: under
the canonical i.i.d. product measure $Q^{\otimes \mathbb{N}}$, if $y \mapsto F(x, y)$ is
$Q$-integrable for every $x \in D$, then the finite-decision SAA optimal value converges
$Q^{\otimes \mathbb{N}}$-a.e. to $\min_{x \in D} \mathbb{E}_Q[F(x, \cdot)]$. -/
theorem tendsto_saaOptimalValue_ae_infinitePi {X Ξ : Type*} [MeasurableSpace Ξ]
    (Q : Measure Ξ) [IsProbabilityMeasure Q] (D : Finset X) (hD : D.Nonempty)
    (F : X → Ξ → ℝ) (hint : ∀ x ∈ D, Integrable (F x) Q) :
    ∀ᵐ ξ ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      Tendsto (fun N : ℕ ↦ saaOptimalValue D hD F (fun i : Fin N ↦ ξ i)) atTop
        (𝓝 (D.inf' hD (fun x ↦ ∫ y, F x y ∂Q))) := by
  filter_upwards [ae_infinitePi_forall_tendsto_saaIndexedObjective Q D F hint] with ξ hξ
  simpa only [saaOptimalValue_def] using tendsto_inf'_of_forall_tendsto hD hξ

/-- **Almost-sure eventual SAA argmin inclusion**: under the canonical i.i.d. product measure
$Q^{\otimes \mathbb{N}}$, if $y \mapsto F(x, y)$ is $Q$-integrable for every $x \in D$, then
$Q^{\otimes \mathbb{N}}$-almost surely every empirical SAA minimizer in $D$ belongs to the true
optimal decision set for all sufficiently large sample sizes $N$. -/
theorem eventually_saaOptimalArgmin_subset_ae_infinitePi {X Ξ : Type*} [MeasurableSpace Ξ]
    (Q : Measure Ξ) [IsProbabilityMeasure Q] (D : Finset X) (hD : D.Nonempty)
    (F : X → Ξ → ℝ) (hint : ∀ x ∈ D, Integrable (F x) Q) :
    ∀ᵐ ξ ∂(Measure.infinitePi fun _ : ℕ ↦ Q), ∀ᶠ N in atTop, ∀ x ∈ D,
      saaIndexedObjective F (fun i : Fin N ↦ ξ i) x =
        saaOptimalValue D hD F (fun i : Fin N ↦ ξ i) →
        (∫ y, F x y ∂Q) = D.inf' hD (fun z ↦ ∫ y, F z y ∂Q) := by
  let f : X → ℝ := fun x ↦ ∫ y, F x y ∂Q
  let v : ℝ := D.inf' hD f
  let D' : Finset X := D.filter (fun x ↦ f x ≠ v)
  have hsl := ae_infinitePi_forall_tendsto_saaIndexedObjective Q D F hint
  rcases D'.eq_empty_or_nonempty with hD'_empty | hD'_ne
  · filter_upwards [hsl] with ξ _
    refine Filter.Eventually.of_forall fun _ x hx _ ↦ ?_
    by_contra hne
    have hx' : x ∈ D' := Finset.mem_filter.mpr ⟨hx, hne⟩
    rw [hD'_empty] at hx'
    exact Finset.notMem_empty x hx'
  · let δ : ℝ := D'.inf' hD'_ne (fun x ↦ f x - v)
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro x hx'
      obtain ⟨hxD, hxne⟩ := Finset.mem_filter.mp hx'
      have hv_le : v ≤ f x := Finset.inf'_le f hxD
      have hv_lt : v < f x := lt_of_le_of_ne hv_le (Ne.symm hxne)
      linarith
    have hgap : ∀ x ∈ D, f x ≠ v → v + δ ≤ f x := fun x hx hxne ↦ by
      have hx' : x ∈ D' := Finset.mem_filter.mpr ⟨hx, hxne⟩
      have hle : δ ≤ f x - v := Finset.inf'_le (fun y ↦ f y - v) hx'
      linarith
    filter_upwards [hsl] with ξ hξ
    have hev_x : ∀ x ∈ D,
        ∀ᶠ N in atTop, |saaIndexedObjective F (fun i : Fin N ↦ ξ i) x - f x| < δ / 2 :=
      fun x hx ↦ by
        simpa only [Real.dist_eq] using
          Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp (hξ x hx) (δ / 2) (half_pos hδ_pos))
    filter_upwards [(Filter.eventually_all_finset D).mpr hev_x] with N hN x hx hopt
    rw [saaOptimalValue_def] at hopt
    exact mem_argmin_of_abs_sub_lt hD hgap hN x hx hopt

/-- **Convergence in probability of finite-decision SAA optimal values**: on any probability space
$(\Omega, \mu)$ with pairwise independent $L^2(\mu)$ sample observations of common mean $f(x)$ and
uniformly bounded variance $\sigma^2 \ge 0$, $\mu_{\mathbb{R}}(\{|\widehat{v}_N - \min_D f| >
\varepsilon\}) \to 0$ as $N \to \infty$ for every $\varepsilon > 0$. -/
theorem tendsto_measureReal_saaOptimalValue_sub_gt_zero
    {Ω X Ξ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : Finset X} (hD : D.Nonempty) {F : X → Ξ → ℝ} {ξ : ℕ → Ω → Ξ} {f : X → ℝ}
    {σSq : ℝ} (hσ : 0 ≤ σSq)
    (hL2 : ∀ x ∈ D, ∀ i : ℕ, MemLp (fun ω ↦ F x (ξ i ω)) 2 μ)
    (hindep : ∀ x ∈ D,
      Pairwise fun i j : ℕ ↦ (fun ω ↦ F x (ξ i ω)) ⟂ᵢ[μ] (fun ω ↦ F x (ξ j ω)))
    (hmean : ∀ x ∈ D, ∀ i : ℕ, ∫ ω, F x (ξ i ω) ∂μ = f x)
    (hvar : ∀ x ∈ D, ∀ i : ℕ, variance (fun ω ↦ F x (ξ i ω)) μ ≤ σSq)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun N : ℕ ↦ μ.real {ω | ε < |saaOptimalValue D hD F (fun i : Fin N ↦ ξ i ω) - D.inf' hD f|})
      atTop (𝓝 0) := by
  let c : ℝ := (#D : ℝ) * σSq / ε ^ 2
  have hupper : Tendsto (fun N : ℕ ↦ c * (N : ℝ)⁻¹) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using hinv.const_mul c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg
  · refine Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    have hbound := measureReal_abs_saaOptimalValue_sub_gt_le (ι := Fin N) hD hσ
      (ξ := fun i : Fin N ↦ ξ i)
      (fun x hx i ↦ hL2 x hx i)
      (fun x hx i j hij ↦ hindep x hx (Fin.val_ne_of_ne hij))
      (fun x hx i ↦ hmean x hx i)
      (fun x hx i ↦ hvar x hx i) hε
    rw [Fintype.card_fin] at hbound
    refine hbound.trans_eq ?_
    simp only [c]
    ring

end AsymptoticSAAConvergence

end ProbabilityTheory
