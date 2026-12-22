module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Hyperexponential.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Probability.Distributions.Hyperexponential.Transforms

/-!
# Half-Line Laplace–Stieltjes Transforms, Signed Moment Derivatives, and Takács Fixed Points

This module develops half-line Laplace–Stieltjes transforms
`PaperLib.ProbabilityTheory.laplaceStieltjes`
($L_\mu(s) = \int_{[0,\infty)} e^{-st}\,\mathrm{d}\mu(t)$) and signed moment-transforms
`PaperLib.ProbabilityTheory.laplaceStieltjesDeriv`
($L_{\mu,n}(s) = \int_{[0,\infty)} t^n e^{-st}\,\mathrm{d}\mu(t)$) for Borel measures $\mu$ on
$\mathbb{R}$, Takács's characteristic root dichotomy for `PaperLib.ProbabilityTheory.takacsStep`
($g_{\mu,r}(\sigma) = L_\mu(r(1 - \sigma))$), and closed-form evaluations for Dirac, exponential,
Erlang, and finite hyper-exponential distributions.

## Main definitions

* `PaperLib.ProbabilityTheory.laplaceStieltjes`: half-line Laplace–Stieltjes transform
  $L_\mu(s) = \int_{[0,\infty)} e^{-st}\,\mathrm{d}\mu(t)$.
* `PaperLib.ProbabilityTheory.laplaceStieltjesDeriv`: $n$-th signed moment-transform
  $L_{\mu,n}(s) = \int_{[0,\infty)} t^n e^{-st}\,\mathrm{d}\mu(t)$.
* `PaperLib.ProbabilityTheory.takacsStep`, `PaperLib.ProbabilityTheory.takacsIter`,
  `PaperLib.ProbabilityTheory.takacsRoot`: Takács fixed-point map, monotone iterates, and
  canonical characteristic root.

## Main results

* `PaperLib.ProbabilityTheory.laplaceStieltjesDeriv_zero`,
  `PaperLib.ProbabilityTheory.laplaceStieltjes_eq_mgf`,
  `PaperLib.ProbabilityTheory.pow_mul_exp_neg_le`,
  `PaperLib.ProbabilityTheory.integrableOn_exp_neg_Ici`,
  `PaperLib.ProbabilityTheory.integrableOn_pow_mul_exp_neg_Ici`,
  `PaperLib.ProbabilityTheory.continuousOn_laplaceStieltjes`,
  `PaperLib.ProbabilityTheory.laplaceStieltjesDeriv_pos`,
  `PaperLib.ProbabilityTheory.laplaceStieltjes_lt_one`,
  `PaperLib.ProbabilityTheory.measureReal_Ioi_zero_pos_of_integral_pos`,
  `PaperLib.ProbabilityTheory.tendsto_one_sub_laplaceStieltjes_div`.
* `PaperLib.ProbabilityTheory.hasDerivAt_laplaceStieltjesDeriv`,
  `PaperLib.ProbabilityTheory.hasDerivAt_laplaceStieltjes`,
  `PaperLib.ProbabilityTheory.iteratedDeriv_laplaceStieltjes`,
  `PaperLib.ProbabilityTheory.neg_one_pow_mul_iteratedDeriv_laplaceStieltjes`,
  `PaperLib.ProbabilityTheory.strictAntiOn_laplaceStieltjes`,
  `PaperLib.ProbabilityTheory.strictConvexOn_laplaceStieltjes`.
* `PaperLib.ProbabilityTheory.existsUnique_takacsStep_fixedPoint_Ioo`,
  `PaperLib.ProbabilityTheory.takacsRoot_mem_Ioo`,
  `PaperLib.ProbabilityTheory.takacsStep_takacsRoot`,
  `PaperLib.ProbabilityTheory.eq_takacsRoot_of_mem_Ioo`,
  `PaperLib.ProbabilityTheory.strictMono_takacsIter`,
  `PaperLib.ProbabilityTheory.takacsIter_mem_Ioo`,
  `PaperLib.ProbabilityTheory.tendsto_takacsIter`,
  `PaperLib.ProbabilityTheory.lt_takacsStep_of_mul_integral_le_one`,
  `PaperLib.ProbabilityTheory.not_exists_takacsStep_fixedPoint_Ioo_of_mul_integral_le_one`.
* `PaperLib.ProbabilityTheory.laplaceStieltjes_dirac`,
  `PaperLib.ProbabilityTheory.laplaceStieltjesDeriv_dirac`,
  `PaperLib.ProbabilityTheory.laplaceStieltjes_expMeasure`,
  `PaperLib.ProbabilityTheory.laplaceStieltjesDeriv_expMeasure`,
  `PaperLib.ProbabilityTheory.laplaceStieltjes_gammaMeasure_nat`,
  `PaperLib.ProbabilityTheory.laplaceStieltjesDeriv_gammaMeasure_nat`,
  `PaperLib.ProbabilityTheory.laplaceStieltjes_hyperexponentialMeasure`,
  `PaperLib.ProbabilityTheory.laplaceStieltjesDeriv_hyperexponentialMeasure`.

## References

* M. Bladt and B. F. Nielsen, *Matrix-Exponential Distributions in Applied Probability*,
  Springer, 2017, DOI `10.1007/978-1-4939-7049-0`.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  DOI `10.1007/978-3-030-61871-1`.
* G. Latouche and V. Ramaswami, *Introduction to Matrix Analytic Methods in Stochastic Modeling*,
  SIAM, 1999, DOI `10.1137/1.9780898719734`.
* C. A. O'Cinneide, *Characterization of phase-type distributions*, Comm. Statist. Stochastic
  Models **6** (1990), no. 1, 1–57, DOI `10.1080/15326349908807134`.
* Muhammad El-Taha, Thomas Michaud, *An Efficient Method to Compute the Stationary Probabilities
  of the $GI^X/M/c/N$ Model*, arXiv:2212.09527 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Definitions, non-negativity, and moment-generating function bridge -/

section Definitions

/-- Half-line Laplace–Stieltjes transform $L_\mu(s) = \int_{[0,\infty)} e^{-st}\,\mathrm{d}\mu(t)$
of a Borel measure $\mu$ on $\mathbb{R}$ at $s \in \mathbb{R}$. -/
noncomputable def laplaceStieltjes (μ : Measure ℝ) (s : ℝ) : ℝ :=
  ∫ t in Ici (0 : ℝ), Real.exp (-(s * t)) ∂μ

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.laplaceStieltjes`. -/
theorem laplaceStieltjes_def (μ : Measure ℝ) (s : ℝ) :
    laplaceStieltjes μ s = ∫ t in Ici (0 : ℝ), Real.exp (-(s * t)) ∂μ := by rfl

/-- The $n$-th signed moment-transform
$L_{\mu,n}(s) = \int_{[0,\infty)} t^n e^{-st}\,\mathrm{d}\mu(t)$ of a Borel measure $\mu$ on
$\mathbb{R}$ at order $n \in \mathbb{N}$ and rate $s \in \mathbb{R}$. -/
noncomputable def laplaceStieltjesDeriv (μ : Measure ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  ∫ t in Ici (0 : ℝ), t ^ n * Real.exp (-(s * t)) ∂μ

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.laplaceStieltjesDeriv`. -/
theorem laplaceStieltjesDeriv_def (μ : Measure ℝ) (n : ℕ) (s : ℝ) :
    laplaceStieltjesDeriv μ n s = ∫ t in Ici (0 : ℝ), t ^ n * Real.exp (-(s * t)) ∂μ := by rfl

/-- At order $n = 0$, the signed moment-transform agrees with the half-line Laplace–Stieltjes
transform for every measure $\mu$ and every $s \in \mathbb{R}$. -/
@[simp, grind =]
lemma laplaceStieltjesDeriv_zero (μ : Measure ℝ) (s : ℝ) :
    laplaceStieltjesDeriv μ 0 s = laplaceStieltjes μ s := by
  simp [laplaceStieltjesDeriv_def, laplaceStieltjes_def]

@[simp, grind =]
lemma laplaceStieltjes_zero_measure (s : ℝ) : laplaceStieltjes (0 : Measure ℝ) s = 0 := by
  simp [laplaceStieltjes_def]

@[simp, grind =]
lemma laplaceStieltjesDeriv_zero_measure (n : ℕ) (s : ℝ) :
    laplaceStieltjesDeriv (0 : Measure ℝ) n s = 0 := by simp [laplaceStieltjesDeriv_def]

/-- Every signed moment-transform $L_{\mu,n}(s)$ is non-negative for all $\mu$, $n$, and $s$. -/
theorem laplaceStieltjesDeriv_nonneg (μ : Measure ℝ) (n : ℕ) (s : ℝ) :
    0 ≤ laplaceStieltjesDeriv μ n s :=
  setIntegral_nonneg measurableSet_Ici fun _ ht ↦
    mul_nonneg (pow_nonneg ht n) (Real.exp_nonneg _)

/-- The half-line Laplace–Stieltjes transform $L_\mu(s)$ is non-negative for all $\mu$ and $s$. -/
theorem laplaceStieltjes_nonneg (μ : Measure ℝ) (s : ℝ) : 0 ≤ laplaceStieltjes μ s := by
  rw [← laplaceStieltjesDeriv_zero]; exact laplaceStieltjesDeriv_nonneg μ 0 s

/-- Evaluating $L_\mu$ at $s = 0$ recovers the real measure $\mu_{\mathrm{real}}([0, \infty))$. -/
theorem laplaceStieltjes_at_zero_eq_measureReal (μ : Measure ℝ) :
    laplaceStieltjes μ 0 = μ.real (Ici 0) := by simp [laplaceStieltjes_def]

private lemma restrict_Ici_zero_eq_self {μ : Measure ℝ} (hsupp : μ (Iio 0) = 0) :
    μ.restrict (Ici 0) = μ := by
  apply Measure.restrict_eq_self_of_ae_mem
  have hcompl : {a : ℝ | a ∉ Ici (0 : ℝ)} = Iio 0 := by ext a; simp
  rwa [ae_iff, hcompl]

/-- When $\mu((-\infty, 0)) = 0$, the half-line Laplace–Stieltjes transform $L_\mu(s)$ equals the
whole-line moment-generating function `mgf id μ (-s)`. -/
theorem laplaceStieltjes_eq_mgf {μ : Measure ℝ} (hsupp : μ (Iio 0) = 0) (s : ℝ) :
    laplaceStieltjes μ s = mgf id μ (-s) := by
  rw [laplaceStieltjes_def, restrict_Ici_zero_eq_self hsupp, mgf]; simp only [id_eq, neg_mul]

/-- When $\mu((-\infty, 0)) = 0$, the $n$-th signed moment-transform agrees with the whole-line
Bochner integral $\int_{\mathbb{R}} t^n e^{-st}\,\mathrm{d}\mu(t)$. -/
theorem laplaceStieltjesDeriv_eq_integral {μ : Measure ℝ} (hsupp : μ (Iio 0) = 0) (n : ℕ) (s : ℝ) :
    laplaceStieltjesDeriv μ n s = ∫ t, t ^ n * Real.exp (-(s * t)) ∂μ := by
  rw [laplaceStieltjesDeriv_def, restrict_Ici_zero_eq_self hsupp]

end Definitions

/-! ### Integrability, normalization bounds, positivity, and continuity -/

section BoundsAndIntegrability

/-- Uniform bound $t^n e^{-st} \le n!\,(2 / s)^n$ for $s > 0$, $t \ge 0$, and $n \in \mathbb{N}$. -/
theorem pow_mul_exp_neg_le {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (n : ℕ) :
    t ^ n * Real.exp (-(s * t)) ≤ (n.factorial : ℝ) * (2 / s) ^ n := by
  have hpow := Real.pow_div_factorial_le_exp (s / 2 * t) (by positivity) n
  have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hrew : t ^ n * Real.exp (-(s * t)) =
      (n.factorial : ℝ) * (2 / s) ^ n * ((s / 2 * t) ^ n / (n.factorial : ℝ)) *
        Real.exp (-(s * t)) := by
    have hbase : (2 / s) * (s / 2 * t) = t := by field_simp [hs.ne']
    rw [← hbase, mul_pow]
    field_simp [hfac.ne']
  rw [hrew]
  calc
    (n.factorial : ℝ) * (2 / s) ^ n * ((s / 2 * t) ^ n / (n.factorial : ℝ)) * Real.exp (-(s * t))
        ≤ (n.factorial : ℝ) * (2 / s) ^ n * Real.exp (s / 2 * t) * Real.exp (-(s * t)) := by gcongr
    _ = (n.factorial : ℝ) * (2 / s) ^ n * Real.exp (-(s / 2 * t)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ (n.factorial : ℝ) * (2 / s) ^ n * 1 := by
        gcongr; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    _ = (n.factorial : ℝ) * (2 / s) ^ n := mul_one _

private lemma setIntegral_Ici_pos_of_pos_on_Ioi {μ : Measure ℝ}
    (hpos : 0 < μ.real (Ioi 0)) {f : ℝ → ℝ} (hf_int : IntegrableOn f (Ici 0) μ)
    (hf_nonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ f t) (hf_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < f t) :
    0 < ∫ t in Ici (0 : ℝ), f t ∂μ := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ici).mono hf_nonneg) hf_int]
  rw [measureReal_def, ENNReal.toReal_pos_iff] at hpos
  exact hpos.1.trans_le (measure_mono fun t ht ↦ ⟨(hf_pos t ht).ne', ht.le⟩)

section ExplicitFiniteMeasure

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

/-- For a finite measure $\mu$ on $\mathbb{R}$ and $s \ge 0$, $t \mapsto e^{-st}$ is integrable on
$[0, \infty)$ with respect to $\mu$. -/
theorem integrableOn_exp_neg_Ici {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(s * t))) (Ici 0) μ := by
  refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top μ _)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs ht))

/-- For a finite measure $\mu$ on $\mathbb{R}$, $s > 0$, and $n \in \mathbb{N}$,
$t \mapsto t^n e^{-st}$ is integrable on $[0, \infty)$ with respect to $\mu$. -/
theorem integrableOn_pow_mul_exp_neg_Ici {s : ℝ} (hs : 0 < s) (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-(s * t))) (Ici 0) μ := by
  refine (integrableOn_const (C := (n.factorial : ℝ) * (2 / s) ^ n)
    (hs := measure_ne_top μ _)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht n) (Real.exp_nonneg _))]
  exact pow_mul_exp_neg_le hs ht n

/-- For a finite measure $\mu$ on $\mathbb{R}$, $L_\mu$ is continuous on $[0, \infty)$. -/
theorem continuousOn_laplaceStieltjes : ContinuousOn (laplaceStieltjes μ) (Ici 0) := by
  intro s₀ _
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun _ ↦ by fun_prop) ?_
    (integrableOn_const (hs := measure_ne_top μ _)) ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs ht))
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with t _
    have hc : Continuous (fun s : ℝ ↦ Real.exp (-(s * t))) := by fun_prop
    exact (hc.tendsto s₀).mono_left nhdsWithin_le_nhds

end ExplicitFiniteMeasure

section ImplicitFiniteMeasure

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- If $\mu$ is a finite measure with $\mu((0, \infty)) > 0$, then $L_{\mu,n}(s) > 0$ for every
$n \in \mathbb{N}$ and $s > 0$. -/
theorem laplaceStieltjesDeriv_pos (hpos : 0 < μ.real (Ioi 0)) (n : ℕ) {s : ℝ} (hs : 0 < s) :
    0 < laplaceStieltjesDeriv μ n s :=
  setIntegral_Ici_pos_of_pos_on_Ioi hpos (integrableOn_pow_mul_exp_neg_Ici μ hs n)
    (fun _ ht ↦ mul_nonneg (pow_nonneg ht n) (Real.exp_nonneg _))
    (fun _ ht ↦ mul_pos (pow_pos ht n) (Real.exp_pos _))

/-- If $\mu$ is a finite measure with $\mu((0, \infty)) > 0$, then $L_\mu(s) > 0$ for every
$s \ge 0$. -/
theorem laplaceStieltjes_pos (hpos : 0 < μ.real (Ioi 0)) {s : ℝ} (hs : 0 ≤ s) :
    0 < laplaceStieltjes μ s :=
  setIntegral_Ici_pos_of_pos_on_Ioi hpos (integrableOn_exp_neg_Ici μ hs)
    (fun _ _ ↦ Real.exp_nonneg _) (fun _ _ ↦ Real.exp_pos _)

/-- If $\mu$ is a finite measure supported on $[0, \infty)$ with strictly positive mean
$\int_{\mathbb{R}} t\,\mathrm{d}\mu(t) > 0$, then $\mu_{\mathrm{real}}((0, \infty)) > 0$. -/
theorem measureReal_Ioi_zero_pos_of_integral_pos (hsupp : μ (Iio 0) = 0)
    (hmean : 0 < ∫ t, t ∂μ) : 0 < μ.real (Ioi 0) := by
  by_contra! hle
  have hreal_zero : μ.real (Ioi 0) = 0 := le_antisymm hle measureReal_nonneg
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal_zero
  have hμ_zero : μ (Ioi 0) = 0 := hreal_zero.resolve_right (measure_ne_top μ _)
  have hae : (fun t : ℝ ↦ t) =ᵐ[μ] 0 := by
    rw [EventuallyEq, ae_iff]
    exact measure_mono_null (fun t ht ↦ lt_or_gt_of_ne ht) (measure_union_null hsupp hμ_zero)
  have hint0 : ∫ t, t ∂μ = 0 := by rw [integral_congr_ae hae]; simp
  linarith

end ImplicitFiniteMeasure

section ExplicitProbabilityMeasure

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- For any probability measure $\mu$ on $\mathbb{R}$ and $s \ge 0$, $L_\mu(s) \le 1$. -/
theorem laplaceStieltjes_le_one {s : ℝ} (hs : 0 ≤ s) : laplaceStieltjes μ s ≤ 1 := by
  calc
    laplaceStieltjes μ s
        ≤ ∫ _ in Ici (0 : ℝ), (1 : ℝ) ∂μ :=
          setIntegral_mono_on (integrableOn_exp_neg_Ici μ hs)
            (integrableOn_const (hs := measure_ne_top μ _)) measurableSet_Ici fun _ ht ↦
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs ht))
    _ = μ.real (Ici 0) := by simp
    _ ≤ μ.real univ := measureReal_mono (subset_univ _)
    _ = 1 := probReal_univ

end ExplicitProbabilityMeasure

section ImplicitProbabilityMeasure

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- For a probability measure $\mu$ supported on $[0, \infty)$, $L_\mu(0) = 1$. -/
theorem laplaceStieltjes_zero (hsupp : μ (Iio 0) = 0) : laplaceStieltjes μ 0 = 1 := by
  rw [laplaceStieltjes_def, restrict_Ici_zero_eq_self hsupp]; simp

/-- For a probability measure $\mu$ supported on $[0, \infty)$ with $\mu((0, \infty)) > 0$,
$L_\mu(s) < 1$ for every $s > 0$. -/
theorem laplaceStieltjes_lt_one (hsupp : μ (Iio 0) = 0) (hpos : 0 < μ.real (Ioi 0)) {s : ℝ}
    (hs : 0 < s) : laplaceStieltjes μ s < 1 := by
  have h1 : (1 : ℝ) = ∫ _ in Ici (0 : ℝ), (1 : ℝ) ∂μ := by
    rw [restrict_Ici_zero_eq_self hsupp]; simp
  have hsub : 1 - laplaceStieltjes μ s = ∫ t in Ici (0 : ℝ), (1 - Real.exp (-(s * t))) ∂μ := by
    rw [laplaceStieltjes_def, integral_sub (integrableOn_const (hs := measure_ne_top μ _))
      (integrableOn_exp_neg_Ici μ hs.le), ← h1]
  have hpos_int : 0 < ∫ t in Ici (0 : ℝ), (1 - Real.exp (-(s * t))) ∂μ :=
    setIntegral_Ici_pos_of_pos_on_Ioi hpos
      ((integrableOn_const (hs := measure_ne_top μ _)).sub (integrableOn_exp_neg_Ici μ hs.le))
      (fun _ ht ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le ht))))
      (fun _ ht ↦ sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hs ht))))
  linarith

/-- Right-hand boundary slope at $0^+$: for a probability measure $\mu$ supported on $[0, \infty)$
with integrable identity, $(1 - L_\mu(s)) / s \to \int_{\mathbb{R}} t\,\mathrm{d}\mu(t)$ as
$s \to 0^+$. -/
theorem tendsto_one_sub_laplaceStieltjes_div (hsupp : μ (Iio 0) = 0) (hint : Integrable id μ) :
    Tendsto (fun s ↦ (1 - laplaceStieltjes μ s) / s) (𝓝[>] 0) (𝓝 (∫ t, t ∂μ)) := by
  have h1 : (1 : ℝ) = ∫ _ in Ici (0 : ℝ), (1 : ℝ) ∂μ := by
    rw [restrict_Ici_zero_eq_self hsupp]; simp
  have hrew : (fun s ↦ (1 - laplaceStieltjes μ s) / s) =ᶠ[𝓝[>] 0]
      fun s ↦ ∫ t in Ici (0 : ℝ), (1 - Real.exp (-(s * t))) / s ∂μ := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [laplaceStieltjes_def, integral_div, integral_sub
      (integrableOn_const (hs := measure_ne_top μ _)) (integrableOn_exp_neg_Ici μ hs.le), ← h1]
  have hgoal : ∫ t, t ∂μ = ∫ t in Ici (0 : ℝ), t ∂μ := by rw [restrict_Ici_zero_eq_self hsupp]
  rw [tendsto_congr' hrew, hgoal]
  refine tendsto_integral_filter_of_dominated_convergence (fun t : ℝ ↦ t)
    (by filter_upwards [self_mem_nhdsWithin] with s _; fun_prop) ?_
    (hint.congr (Eventually.of_forall fun _ ↦ rfl)).integrableOn ?_
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : 0 ≤ t)
    have hnonneg : 0 ≤ (1 - Real.exp (-(s * t))) / s := div_nonneg (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le ht)))) hs.le
    rw [Real.norm_of_nonneg hnonneg, div_le_iff₀ hs]; linarith [Real.add_one_le_exp (-(s * t))]
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with t _
    have hderiv : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-(s * t))) t 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -(s * t)) (1 * (-t)) 0 :=
        ((hasDerivAt_id (0 : ℝ)).mul_const (-t)).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ by simp only [id_eq]; ring)
      convert (hlin.exp).const_sub 1 using 1; simp
    simpa [smul_eq_mul, div_eq_inv_mul] using hderiv.tendsto_slope_zero_right

end ImplicitProbabilityMeasure

end BoundsAndIntegrability

/-! ### Parametric derivatives, iterated derivatives, strict decrease, and strict convexity -/

section Derivatives

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

/-- Differentiation under the integral sign for the $n$-th signed moment-transform:
$\frac{\mathrm{d}}{\mathrm{d}s} L_{\mu,n}(s) = -L_{\mu,n+1}(s)$ for every $s > 0$. -/
theorem hasDerivAt_laplaceStieltjesDeriv (n : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (laplaceStieltjesDeriv μ n) (-laplaceStieltjesDeriv μ (n + 1) s) s := by
  have hs2 : 0 < s / 2 := half_pos hs
  have hnhds : Ioi (s / 2) ∈ 𝓝 s := Ioi_mem_nhds (half_lt_self hs)
  have hbound : ∀ᵐ t ∂μ.restrict (Ici 0), ∀ u ∈ Ioi (s / 2),
      ‖-(t ^ (n + 1) * Real.exp (-(u * t)))‖ ≤ t ^ (n + 1) * Real.exp (-(s / 2 * t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : 0 ≤ t) u (hu : s / 2 < u)
    rw [norm_neg, Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht (n + 1)) (Real.exp_nonneg _))]
    gcongr
  have hdiff : ∀ᵐ t ∂μ.restrict (Ici 0), ∀ u ∈ Ioi (s / 2),
      HasDerivAt (fun v ↦ t ^ n * Real.exp (-(v * t)))
        (-(t ^ (n + 1) * Real.exp (-(u * t)))) u := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t _ u _
    have h1 : HasDerivAt (fun v : ℝ ↦ -(v * t)) (1 * (-t)) u :=
      ((hasDerivAt_id u).mul_const (-t)).congr_of_eventuallyEq
        (Eventually.of_forall fun v ↦ by simp only [id_eq]; ring)
    convert (h1.exp).const_mul (t ^ n) using 1
    ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (μ := μ.restrict (Ici 0)) (F := fun u t ↦ t ^ n * Real.exp (-(u * t)))
    (F' := fun u t ↦ -(t ^ (n + 1) * Real.exp (-(u * t))))
    (bound := fun t ↦ t ^ (n + 1) * Real.exp (-(s / 2 * t))) hnhds
    (Eventually.of_forall fun _ ↦ by fun_prop) (integrableOn_pow_mul_exp_neg_Ici μ hs n)
    (by fun_prop) hbound (integrableOn_pow_mul_exp_neg_Ici μ hs2 (n + 1)) hdiff).2
  rw [integral_neg, ← laplaceStieltjesDeriv_def] at hmain; exact hmain

/-- Differentiation under the integral sign for the half-line Laplace–Stieltjes transform:
$\frac{\mathrm{d}}{\mathrm{d}s} L_\mu(s) = -L_{\mu,1}(s)$ for every $s > 0$. -/
theorem hasDerivAt_laplaceStieltjes {s : ℝ} (hs : 0 < s) :
    HasDerivAt (laplaceStieltjes μ) (-laplaceStieltjesDeriv μ 1 s) s := by
  rw [show laplaceStieltjes μ = laplaceStieltjesDeriv μ 0 from
    funext fun u ↦ (laplaceStieltjesDeriv_zero μ u).symm]
  exact hasDerivAt_laplaceStieltjesDeriv μ 0 hs

/-- Derivative formula $\mathrm{deriv}\,(L_{\mu,n})(s) = -L_{\mu,n+1}(s)$ for $s > 0$. -/
theorem deriv_laplaceStieltjesDeriv (n : ℕ) {s : ℝ} (hs : 0 < s) :
    deriv (laplaceStieltjesDeriv μ n) s = -laplaceStieltjesDeriv μ (n + 1) s :=
  (hasDerivAt_laplaceStieltjesDeriv μ n hs).deriv

/-- Derivative formula $\mathrm{deriv}\,(L_\mu)(s) = -L_{\mu,1}(s)$ for $s > 0$. -/
theorem deriv_laplaceStieltjes {s : ℝ} (hs : 0 < s) :
    deriv (laplaceStieltjes μ) s = -laplaceStieltjesDeriv μ 1 s :=
  (hasDerivAt_laplaceStieltjes μ hs).deriv

/-- Iterated derivative formula $\frac{\mathrm{d}^n}{\mathrm{d}s^n} L_\mu(s) = (-1)^n L_{\mu,n}(s)$
for every finite measure $\mu$, $n \in \mathbb{N}$, and $s > 0$. -/
theorem iteratedDeriv_laplaceStieltjes (n : ℕ) {s : ℝ} (hs : 0 < s) :
    iteratedDeriv n (laplaceStieltjes μ) s = (-1 : ℝ) ^ n * laplaceStieltjesDeriv μ n s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv n (laplaceStieltjes μ) =ᶠ[𝓝 s]
        fun u ↦ (-1 : ℝ) ^ n * laplaceStieltjesDeriv μ n u := by
      filter_upwards [Ioi_mem_nhds hs] with u hu using ih hu
    rw [heq.deriv_eq, ((hasDerivAt_laplaceStieltjesDeriv μ n hs).const_mul ((-1 : ℝ) ^ n)).deriv]
    ring

/-- Signed iterated derivative identity
$(-1)^n \frac{\mathrm{d}^n}{\mathrm{d}s^n} L_\mu(s) = L_{\mu,n}(s)$ for every finite measure $\mu$,
$n \in \mathbb{N}$, and $s > 0$. -/
theorem neg_one_pow_mul_iteratedDeriv_laplaceStieltjes (n : ℕ) {s : ℝ} (hs : 0 < s) :
    (-1 : ℝ) ^ n * iteratedDeriv n (laplaceStieltjes μ) s = laplaceStieltjesDeriv μ n s := by
  rw [iteratedDeriv_laplaceStieltjes μ n hs, ← mul_assoc, ← mul_pow]; norm_num

end Derivatives

section MonotonicityAndConvexity

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- For any finite measure $\mu$ with $\mu((0, \infty)) > 0$, $L_\mu$ is strictly decreasing on
$[0, \infty)$. -/
theorem strictAntiOn_laplaceStieltjes (hpos : 0 < μ.real (Ioi 0)) :
    StrictAntiOn (laplaceStieltjes μ) (Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have hdiff : laplaceStieltjes μ s₁ - laplaceStieltjes μ s₂ =
      ∫ t in Ici (0 : ℝ), (Real.exp (-(s₁ * t)) - Real.exp (-(s₂ * t))) ∂μ := by
    rw [laplaceStieltjes_def, laplaceStieltjes_def,
      ← integral_sub (integrableOn_exp_neg_Ici μ hs₁) (integrableOn_exp_neg_Ici μ hs₂)]
  have hpos_int : 0 < ∫ t in Ici (0 : ℝ), (Real.exp (-(s₁ * t)) - Real.exp (-(s₂ * t))) ∂μ :=
    setIntegral_Ici_pos_of_pos_on_Ioi hpos
      ((integrableOn_exp_neg_Ici μ hs₁).sub (integrableOn_exp_neg_Ici μ hs₂))
      (fun _ ht ↦ sub_nonneg.mpr
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hlt.le ht))))
      (fun _ ht ↦ sub_pos.mpr
        (Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_right hlt ht))))
  linarith

/-- For any finite measure $\mu$ with $\mu((0, \infty)) > 0$, $L_\mu$ is strictly convex on
$[0, \infty)$. -/
theorem strictConvexOn_laplaceStieltjes (hpos : 0 < μ.real (Ioi 0)) :
    StrictConvexOn ℝ (Ici 0) (laplaceStieltjes μ) := by
  refine ⟨convex_Ici 0, fun s₁ hs₁ s₂ hs₂ hne a b ha hb hab ↦ ?_⟩
  have hint1 := (integrableOn_exp_neg_Ici μ hs₁).const_mul a
  have hint2 := (integrableOn_exp_neg_Ici μ hs₂).const_mul b
  have hint3 := integrableOn_exp_neg_Ici μ
    (add_nonneg (mul_nonneg ha.le hs₁) (mul_nonneg hb.le hs₂))
  have hdiff : a * laplaceStieltjes μ s₁ + b * laplaceStieltjes μ s₂ -
      laplaceStieltjes μ (a * s₁ + b * s₂) =
      ∫ t in Ici (0 : ℝ), (a * Real.exp (-(s₁ * t)) + b * Real.exp (-(s₂ * t)) -
        Real.exp (-((a * s₁ + b * s₂) * t))) ∂μ := by
    symm
    exact (integral_sub (f := fun t ↦ a * Real.exp (-(s₁ * t)) + b * Real.exp (-(s₂ * t)))
      (hint1.add hint2) hint3).trans (by
      rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul,
        ← laplaceStieltjes_def, ← laplaceStieltjes_def, ← laplaceStieltjes_def])
  have hexp_strict : ∀ {t : ℝ}, 0 < t →
      Real.exp (-((a * s₁ + b * s₂) * t)) <
        a * Real.exp (-(s₁ * t)) + b * Real.exp (-(s₂ * t)) := fun {t} ht ↦ by
    have hst := strictConvexOn_exp.2 (mem_univ (-(s₁ * t))) (mem_univ (-(s₂ * t)))
      (fun h ↦ hne (mul_right_cancel₀ ht.ne' (neg_inj.mp h))) ha hb hab
    have hexp : a * -(s₁ * t) + b * -(s₂ * t) = -((a * s₁ + b * s₂) * t) := by ring
    rwa [smul_eq_mul, smul_eq_mul, hexp] at hst
  have hpos_int : 0 < ∫ t in Ici (0 : ℝ),
      (a * Real.exp (-(s₁ * t)) + b * Real.exp (-(s₂ * t)) -
        Real.exp (-((a * s₁ + b * s₂) * t))) ∂μ := by
    refine setIntegral_Ici_pos_of_pos_on_Ioi hpos ((hint1.add hint2).sub hint3)
      (fun t ht ↦ ?_) (fun _ ht ↦ sub_pos.mpr (hexp_strict ht))
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [hab]
    · exact sub_nonneg.mpr (hexp_strict ht_pos).le
  simp only [smul_eq_mul]; linarith

end MonotonicityAndConvexity

/-! ### Takács's characteristic root theorem and monotone fixed-point iteration -/

section TakacsRoot

/-- The Takács fixed-point map $g_{\mu, r}(\sigma) = L_\mu(r(1 - \sigma))$. -/
noncomputable def takacsStep (μ : Measure ℝ) (r σ : ℝ) : ℝ :=
  laplaceStieltjes μ (r * (1 - σ))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.takacsStep`. -/
theorem takacsStep_def (μ : Measure ℝ) (r σ : ℝ) :
    takacsStep μ r σ = laplaceStieltjes μ (r * (1 - σ)) := by rfl

/-- Monotone fixed-point iterates $\sigma_0 = 0$, $\sigma_{k+1} = L_\mu(r(1 - \sigma_k))$ for
Takács's characteristic root equation. -/
noncomputable def takacsIter (μ : Measure ℝ) (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => takacsStep μ r (takacsIter μ r k)

/-- Unfolding equation for `PaperLib.ProbabilityTheory.takacsIter`. -/
theorem takacsIter_def (μ : Measure ℝ) (r : ℝ) :
    takacsIter μ r = Nat.rec (motive := fun _ ↦ ℝ) 0 (fun _ σ ↦ takacsStep μ r σ) := by
  funext k; induction k with
  | zero => rfl
  | succ k ih => change takacsStep μ r (takacsIter μ r k) = takacsStep μ r (Nat.rec 0 _ k); rw [ih]

@[simp, grind =]
lemma takacsIter_zero (μ : Measure ℝ) (r : ℝ) : takacsIter μ r 0 = 0 := by rfl

@[simp, grind =]
lemma takacsIter_succ (μ : Measure ℝ) (r : ℝ) (k : ℕ) :
    takacsIter μ r (k + 1) = takacsStep μ r (takacsIter μ r k) := by rfl

/-- Canonical Takács characteristic root $\sigma^*(\mu, r) = \sup_{k \in \mathbb{N}} \sigma_k$,
defined as the supremum of the fixed-point iterates `takacsIter μ r`. -/
noncomputable def takacsRoot (μ : Measure ℝ) (r : ℝ) : ℝ := sSup (range (takacsIter μ r))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.takacsRoot`. -/
theorem takacsRoot_def (μ : Measure ℝ) (r : ℝ) :
    takacsRoot μ r = sSup (range (takacsIter μ r)) := by rfl

section ProbabilityTakacs

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

private lemma pos_measureReal_Ioi_of_one_lt (hsupp : μ (Iio 0) = 0) {r : ℝ} (hr : 0 < r)
    (hgt : 1 < r * ∫ t, t ∂μ) : 0 < μ.real (Ioi 0) := by
  refine measureReal_Ioi_zero_pos_of_integral_pos hsupp ?_
  by_contra! hle
  linarith [mul_nonpos_of_nonneg_of_nonpos hr.le hle]

private lemma continuousOn_takacsStep {r : ℝ} (hr : 0 < r) :
    ContinuousOn (takacsStep μ r) (Icc 0 1) :=
  (continuousOn_laplaceStieltjes μ).comp (by fun_prop) fun _ hσ ↦
    mul_nonneg hr.le (sub_nonneg.mpr hσ.2)

private lemma strictMonoOn_takacsStep (hpos : 0 < μ.real (Ioi 0)) {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (takacsStep μ r) (Icc 0 1) := fun _ hσ₁ _ hσ₂ hlt ↦
  strictAntiOn_laplaceStieltjes hpos
    (mul_nonneg hr.le (sub_nonneg.mpr hσ₂.2)) (mul_nonneg hr.le (sub_nonneg.mpr hσ₁.2))
    (mul_lt_mul_of_pos_left (sub_lt_sub_left hlt 1) hr)

private lemma strictConvexOn_takacsPhi (hpos : 0 < μ.real (Ioi 0)) {r : ℝ} (hr : 0 < r) :
    StrictConvexOn ℝ (Icc 0 1) (fun σ ↦ takacsStep μ r σ - σ) := by
  refine ⟨convex_Icc 0 1, fun σ₁ hσ₁ σ₂ hσ₂ hne a b ha hb hab ↦ ?_⟩
  have hs₁ : 0 ≤ r * (1 - σ₁) := mul_nonneg hr.le (sub_nonneg.mpr hσ₁.2)
  have hs₂ : 0 ≤ r * (1 - σ₂) := mul_nonneg hr.le (sub_nonneg.mpr hσ₂.2)
  have hsne : r * (1 - σ₁) ≠ r * (1 - σ₂) := fun h ↦ by
    have h1 : 1 - σ₁ = 1 - σ₂ := mul_left_cancel₀ hr.ne' h
    exact hne (by linarith)
  have hconv := (strictConvexOn_laplaceStieltjes hpos).2 hs₁ hs₂ hsne ha hb hab
  have hlin : a * (r * (1 - σ₁)) + b * (r * (1 - σ₂)) = r * (1 - (a * σ₁ + b * σ₂)) := by
    linear_combination r * hab
  simp only [smul_eq_mul] at hconv ⊢
  rw [hlin, ← takacsStep_def, ← takacsStep_def, ← takacsStep_def] at hconv
  linarith

private lemma takacsPhi_lt_mul_of_lt (hsupp : μ (Iio 0) = 0) (hpos : 0 < μ.real (Ioi 0))
    {r σ₁ σ₂ : ℝ} (hr : 0 < r) (h0 : 0 ≤ σ₁) (hlt : σ₁ < σ₂) (h2 : σ₂ < 1) :
    ∃ θ : ℝ, 0 < 1 - θ ∧ takacsStep μ r σ₂ - σ₂ < (1 - θ) * (takacsStep μ r σ₁ - σ₁) := by
  let θ : ℝ := (σ₂ - σ₁) / (1 - σ₁)
  have h1σ₁ : 0 < 1 - σ₁ := by linarith
  have hθ_pos : 0 < θ := div_pos (sub_pos.mpr hlt) h1σ₁
  have h1θ_pos : 0 < 1 - θ := by
    have hrew : 1 - θ = (1 - σ₂) / (1 - σ₁) := by dsimp only [θ]; field_simp [h1σ₁.ne']; ring
    rw [hrew]
    exact div_pos (sub_pos.mpr h2) h1σ₁
  have hcomb : (1 - θ) * σ₁ + θ * 1 = σ₂ := by dsimp only [θ]; field_simp [h1σ₁.ne']; ring
  have hφ1 : takacsStep μ r 1 - 1 = 0 := by simp [takacsStep_def, laplaceStieltjes_zero hsupp]
  have hsc := (strictConvexOn_takacsPhi hpos hr).2 ⟨h0, (hlt.trans h2).le⟩ ⟨zero_le_one, le_rfl⟩
    (hlt.trans h2).ne h1θ_pos hθ_pos (by ring)
  simp only [smul_eq_mul, hcomb, hφ1, mul_zero, add_zero] at hsc
  exact ⟨θ, h1θ_pos, hsc⟩

/-- **Takács's characteristic root existence and uniqueness**: when $\mu$ is a probability measure
supported on $[0, \infty)$ with integrable identity, $r > 0$, and
$1 < r \int_{\mathbb{R}} t\,\mathrm{d}\mu(t)$, the map $\sigma \mapsto L_\mu(r(1 - \sigma))$ admits
a unique fixed point in $(0, 1)$. -/
theorem existsUnique_takacsStep_fixedPoint_Ioo (hsupp : μ (Iio 0) = 0) (hint : Integrable id μ)
    {r : ℝ} (hr : 0 < r) (hgt : 1 < r * ∫ t, t ∂μ) :
    ∃! σ, σ ∈ Ioo (0 : ℝ) 1 ∧ takacsStep μ r σ = σ := by
  have hpos : 0 < μ.real (Ioi 0) := pos_measureReal_Ioi_of_one_lt hsupp hr hgt
  have hmap : Tendsto (fun σ : ℝ ↦ r * (1 - σ)) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun σ : ℝ ↦ r * (1 - σ)) := by fun_prop
      simpa using hc.tendsto 1 |>.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ (hσ : σ < 1)
      exact mul_pos hr (sub_pos.mpr hσ)
  have hlim_slope : Tendsto (fun σ ↦ r * ((1 - takacsStep μ r σ) / (r * (1 - σ))))
      (𝓝[<] 1) (𝓝 (r * ∫ t, t ∂μ)) :=
    ((tendsto_one_sub_laplaceStieltjes_div hsupp hint).comp hmap).const_mul r
  have hev_gt : ∀ᶠ σ in 𝓝[<] 1, 1 < r * ((1 - takacsStep μ r σ) / (r * (1 - σ))) :=
    (tendsto_order.mp hlim_slope).1 1 hgt
  have hIoo_mem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds one_pos), self_mem_nhdsWithin]
      with _ h0 h1 using ⟨h0, h1⟩
  obtain ⟨σ_b, hσ_b_ineq, hσ_b_mem⟩ := (hev_gt.and hIoo_mem).exists
  have h1sub : 0 < 1 - σ_b := sub_pos.mpr hσ_b_mem.2
  have hsimp_ratio : r * ((1 - takacsStep μ r σ_b) / (r * (1 - σ_b))) =
      (1 - takacsStep μ r σ_b) / (1 - σ_b) := by field_simp [hr.ne', h1sub.ne']
  rw [hsimp_ratio, lt_div_iff₀ h1sub, one_mul] at hσ_b_ineq
  let φ : ℝ → ℝ := fun σ ↦ takacsStep μ r σ - σ
  have hφ_cont : ContinuousOn φ (Icc 0 σ_b) :=
    ((continuousOn_takacsStep hr).mono (Icc_subset_Icc_right hσ_b_mem.2.le)).sub continuousOn_id
  have hφ0 : 0 < φ 0 := by
    simp only [φ, takacsStep_def, sub_zero, mul_one]
    exact laplaceStieltjes_pos hpos hr.le
  have hφb : φ σ_b < 0 := by dsimp only [φ]; linarith
  obtain ⟨σ₀, hσ₀_sub, hφ₀⟩ := intermediate_value_Ioo' hσ_b_mem.1.le hφ_cont ⟨hφb, hφ0⟩
  have hσ₀_Ioo : σ₀ ∈ Ioo (0 : ℝ) 1 := ⟨hσ₀_sub.1, hσ₀_sub.2.trans hσ_b_mem.2⟩
  have hσ₀_fix : takacsStep μ r σ₀ = σ₀ := sub_eq_zero.mp hφ₀
  have hunique : ∀ σ₁ σ₂, σ₁ ∈ Ioo (0 : ℝ) 1 → σ₂ ∈ Ioo (0 : ℝ) 1 →
      takacsStep μ r σ₁ = σ₁ → takacsStep μ r σ₂ = σ₂ → σ₁ = σ₂ := by
    intro σ₁ σ₂ h₁ h₂ hfix₁ hfix₂
    by_contra hne
    wlog hlt : σ₁ < σ₂ generalizing σ₁ σ₂
    · exact this σ₂ σ₁ h₂ h₁ hfix₂ hfix₁ (Ne.symm hne)
        (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    obtain ⟨_, _, hsc⟩ := takacsPhi_lt_mul_of_lt hsupp hpos hr h₁.1.le hlt h₂.2
    rw [sub_eq_zero.mpr hfix₁, sub_eq_zero.mpr hfix₂, mul_zero] at hsc
    exact lt_irrefl 0 hsc
  exact ⟨σ₀, ⟨hσ₀_Ioo, hσ₀_fix⟩, fun σ hσ ↦ hunique σ σ₀ hσ.1 hσ₀_Ioo hσ.2 hσ₀_fix⟩

private lemma takacsIter_lt_fixedPoint_and_strictMono (hsupp : μ (Iio 0) = 0)
    (hpos : 0 < μ.real (Ioi 0)) {r σ₀ : ℝ} (hr : 0 < r) (hσ₀ : σ₀ ∈ Ioo (0 : ℝ) 1)
    (hfix : takacsStep μ r σ₀ = σ₀) :
    (∀ k, 0 ≤ takacsIter μ r k ∧ takacsIter μ r k < σ₀) ∧
      (∀ k, 1 ≤ k → 0 < takacsIter μ r k) ∧
      StrictMono (takacsIter μ r) := by
  have hmono_step := strictMonoOn_takacsStep hpos hr
  have hbounds : ∀ k, 0 ≤ takacsIter μ r k ∧ takacsIter μ r k < σ₀ := by
    intro k
    induction k with
    | zero => exact ⟨le_rfl, hσ₀.1⟩
    | succ k ih =>
      refine ⟨by rw [takacsIter_succ, takacsStep_def]; exact laplaceStieltjes_nonneg μ _, ?_⟩
      rw [takacsIter_succ, ← hfix]
      exact hmono_step ⟨ih.1, (ih.2.trans hσ₀.2).le⟩ ⟨hσ₀.1.le, hσ₀.2.le⟩ ih.2
  have hpos_iter : ∀ k, 1 ≤ k → 0 < takacsIter μ r k := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [takacsIter_succ, takacsStep_def]
    exact laplaceStieltjes_pos hpos
      (mul_nonneg hr.le (sub_nonneg.mpr ((hbounds m).2.trans hσ₀.2).le))
  have hstrict : StrictMono (takacsIter μ r) := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    obtain ⟨_, h1θ, hsc⟩ :=
      takacsPhi_lt_mul_of_lt hsupp hpos hr (hbounds k).1 (hbounds k).2 hσ₀.2
    rw [sub_eq_zero.mpr hfix] at hsc
    rw [takacsIter_succ]
    linarith [pos_of_mul_pos_right hsc h1θ.le]
  exact ⟨hbounds, hpos_iter, hstrict⟩

private lemma takacsRoot_eq_fixedPoint (hsupp : μ (Iio 0) = 0) (hint : Integrable id μ)
    {r σ₀ : ℝ} (hr : 0 < r) (hgt : 1 < r * ∫ t, t ∂μ) (hσ₀ : σ₀ ∈ Ioo (0 : ℝ) 1)
    (hfix : takacsStep μ r σ₀ = σ₀) : takacsRoot μ r = σ₀ := by
  have hpos : 0 < μ.real (Ioi 0) := pos_measureReal_Ioi_of_one_lt hsupp hr hgt
  obtain ⟨hbounds, hpos_iter, hstrict⟩ :=
    takacsIter_lt_fixedPoint_and_strictMono hsupp hpos hr hσ₀ hfix
  have hbdd : BddAbove (range (takacsIter μ r)) := ⟨σ₀, fun _ ⟨k, hk⟩ ↦ hk ▸ (hbounds k).2.le⟩
  have htend : Tendsto (takacsIter μ r) atTop (𝓝 (takacsRoot μ r)) := by
    rw [takacsRoot_def, ← iSup]; exact tendsto_atTop_ciSup hstrict.monotone hbdd
  have hroot_Ioo : takacsRoot μ r ∈ Ioo (0 : ℝ) 1 :=
    ⟨(hpos_iter 1 le_rfl).trans_le (le_csSup hbdd ⟨1, rfl⟩),
      (csSup_le (range_nonempty _) (fun _ ⟨k, hk⟩ ↦ hk ▸ (hbounds k).2.le)).trans_lt hσ₀.2⟩
  have hmem : ∀ᶠ k in atTop, takacsIter μ r k ∈ Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun k ↦ ⟨(hbounds k).1, ((hbounds k).2.trans hσ₀.2).le⟩
  have hcont_at : Tendsto (fun k ↦ takacsStep μ r (takacsIter μ r k)) atTop
      (𝓝 (takacsStep μ r (takacsRoot μ r))) :=
    ((continuousOn_takacsStep hr).continuousWithinAt ⟨hroot_Ioo.1.le, hroot_Ioo.2.le⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨htend, hmem⟩)
  have hroot_fix : takacsStep μ r (takacsRoot μ r) = takacsRoot μ r :=
    tendsto_nhds_unique hcont_at (htend.comp (tendsto_add_atTop_nat 1))
  obtain ⟨_, _, hunique⟩ := existsUnique_takacsStep_fixedPoint_Ioo hsupp hint hr hgt
  exact (hunique (takacsRoot μ r) ⟨hroot_Ioo, hroot_fix⟩).trans (hunique σ₀ ⟨hσ₀, hfix⟩).symm

/-- When $1 < r \int_{\mathbb{R}} t\,\mathrm{d}\mu(t)$, the canonical Takács root lies strictly in
$(0, 1)$. -/
theorem takacsRoot_mem_Ioo (hsupp : μ (Iio 0) = 0) (hint : Integrable id μ) {r : ℝ} (hr : 0 < r)
    (hgt : 1 < r * ∫ t, t ∂μ) : takacsRoot μ r ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨σ₀, ⟨hσ₀, hfix⟩, _⟩ := existsUnique_takacsStep_fixedPoint_Ioo hsupp hint hr hgt
  rwa [takacsRoot_eq_fixedPoint hsupp hint hr hgt hσ₀ hfix]

/-- When $1 < r \int_{\mathbb{R}} t\,\mathrm{d}\mu(t)$, `takacsRoot μ r` satisfies the fixed-point
equation $L_\mu(r(1 - \sigma^*)) = \sigma^*$. -/
theorem takacsStep_takacsRoot (hsupp : μ (Iio 0) = 0) (hint : Integrable id μ) {r : ℝ}
    (hr : 0 < r) (hgt : 1 < r * ∫ t, t ∂μ) : takacsStep μ r (takacsRoot μ r) = takacsRoot μ r := by
  obtain ⟨σ₀, ⟨hσ₀, hfix⟩, _⟩ := existsUnique_takacsStep_fixedPoint_Ioo hsupp hint hr hgt
  rwa [takacsRoot_eq_fixedPoint hsupp hint hr hgt hσ₀ hfix]

/-- Uniqueness characterization of `takacsRoot μ r`: any fixed point of `takacsStep μ r` in
$(0, 1)$ equals `takacsRoot μ r`. -/
theorem eq_takacsRoot_of_mem_Ioo (hsupp : μ (Iio 0) = 0) (hint : Integrable id μ) {r : ℝ}
    (hr : 0 < r) (hgt : 1 < r * ∫ t, t ∂μ) {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (hfix : takacsStep μ r σ = σ) : σ = takacsRoot μ r :=
  (takacsRoot_eq_fixedPoint hsupp hint hr hgt hσ hfix).symm

/-- When $1 < r \int_{\mathbb{R}} t\,\mathrm{d}\mu(t)$, the Takács fixed-point iterates
`takacsIter μ r` form a strictly increasing sequence on $\mathbb{N}$. -/
theorem strictMono_takacsIter (hsupp : μ (Iio 0) = 0) (hint : Integrable id μ) {r : ℝ}
    (hr : 0 < r) (hgt : 1 < r * ∫ t, t ∂μ) : StrictMono (takacsIter μ r) :=
  (takacsIter_lt_fixedPoint_and_strictMono hsupp (pos_measureReal_Ioi_of_one_lt hsupp hr hgt) hr
    (takacsRoot_mem_Ioo hsupp hint hr hgt) (takacsStep_takacsRoot hsupp hint hr hgt)).2.2

/-- When $1 < r \int_{\mathbb{R}} t\,\mathrm{d}\mu(t)$, every positive-index iterate
`takacsIter μ r k` ($k \ge 1$) lies strictly in $(0, \sigma^*)$. -/
theorem takacsIter_mem_Ioo (hsupp : μ (Iio 0) = 0) (hint : Integrable id μ) {r : ℝ} (hr : 0 < r)
    (hgt : 1 < r * ∫ t, t ∂μ) {k : ℕ} (hk : 1 ≤ k) :
    takacsIter μ r k ∈ Ioo 0 (takacsRoot μ r) := by
  obtain ⟨hbounds, hpos_iter, _⟩ := takacsIter_lt_fixedPoint_and_strictMono hsupp
    (pos_measureReal_Ioi_of_one_lt hsupp hr hgt) hr
    (takacsRoot_mem_Ioo hsupp hint hr hgt) (takacsStep_takacsRoot hsupp hint hr hgt)
  exact ⟨hpos_iter k hk, (hbounds k).2⟩

/-- When $1 < r \int_{\mathbb{R}} t\,\mathrm{d}\mu(t)$, the monotone fixed-point iterates
`takacsIter μ r` converge to `takacsRoot μ r` as $k \to \infty$. -/
theorem tendsto_takacsIter (hsupp : μ (Iio 0) = 0) (hint : Integrable id μ) {r : ℝ} (hr : 0 < r)
    (hgt : 1 < r * ∫ t, t ∂μ) : Tendsto (takacsIter μ r) atTop (𝓝 (takacsRoot μ r)) := by
  have hbdd : BddAbove (range (takacsIter μ r)) := ⟨takacsRoot μ r, by
    rintro _ ⟨k, rfl⟩
    rcases eq_or_ne k 0 with rfl | hk
    · exact (takacsRoot_mem_Ioo hsupp hint hr hgt).1.le
    · exact (takacsIter_mem_Ioo hsupp hint hr hgt (Nat.one_le_iff_ne_zero.mpr hk)).2.le⟩
  rw [takacsRoot_def, ← iSup]
  exact tendsto_atTop_ciSup (strictMono_takacsIter hsupp hint hr hgt).monotone hbdd

/-- **Sharpness of Takács's characteristic root threshold**: when $\mu$ is a probability measure
supported on $[0, \infty)$ with integrable identity, $r > 0$, and
$r \int_{\mathbb{R}} t\,\mathrm{d}\mu(t) \le 1$, every $\sigma \in (0, 1)$ satisfies
$\sigma < L_\mu(r(1 - \sigma))$. -/
theorem lt_takacsStep_of_mul_integral_le_one (hsupp : μ (Iio 0) = 0) (hint : Integrable id μ)
    {r : ℝ} (hr : 0 < r) (hle : r * ∫ t, t ∂μ ≤ 1) {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    σ < takacsStep μ r σ := by
  let s : ℝ := r * (1 - σ)
  have hs : 0 < s := mul_pos hr (sub_pos.mpr hσ.2)
  by_cases hpos : 0 < μ.real (Ioi 0)
  · have hint_id_Ici : IntegrableOn (fun t : ℝ ↦ t) (Ici 0) μ :=
      (hint.congr (Eventually.of_forall fun _ ↦ rfl)).integrableOn
    have hint_aff : IntegrableOn (fun t : ℝ ↦ 1 - s * t) (Ici 0) μ :=
      (integrableOn_const (hs := measure_ne_top μ _)).sub (hint_id_Ici.const_mul s)
    have hdiff_pos : 0 < ∫ t in Ici (0 : ℝ), (Real.exp (-(s * t)) - (1 - s * t)) ∂μ :=
      setIntegral_Ici_pos_of_pos_on_Ioi hpos ((integrableOn_exp_neg_Ici μ hs.le).sub hint_aff)
        (fun t _ ↦ by linarith [Real.add_one_le_exp (-(s * t))])
        (fun t ht ↦ by linarith [Real.add_one_lt_exp (neg_ne_zero.mpr (mul_pos hs ht).ne')])
    have haff_eval : ∫ t in Ici (0 : ℝ), (1 - s * t) ∂μ = 1 - s * ∫ t, t ∂μ := by
      rw [integral_sub (integrableOn_const (hs := measure_ne_top μ _)) (hint_id_Ici.const_mul s),
        integral_const_mul, restrict_Ici_zero_eq_self hsupp]; simp
    have hstep_gt : 1 - s * ∫ t, t ∂μ < takacsStep μ r σ := by
      rw [takacsStep_def, laplaceStieltjes_def, ← haff_eval]
      have hsub := integral_sub (integrableOn_exp_neg_Ici μ hs.le) hint_aff
      dsimp only [s] at hsub hdiff_pos ⊢; linarith
    have hlin : σ ≤ 1 - s * ∫ t, t ∂μ := by
      have : s * ∫ t, t ∂μ = (1 - σ) * (r * ∫ t, t ∂μ) := by dsimp only [s]; ring
      rw [this]; nlinarith [sub_pos.mpr hσ.2]
    exact hlin.trans_lt hstep_gt
  · have hreal_zero : μ.real (Ioi 0) = 0 := le_antisymm (not_lt.mp hpos) measureReal_nonneg
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal_zero
    have hμ_zero : μ (Ioi 0) = 0 := hreal_zero.resolve_right (measure_ne_top μ _)
    have hae : (fun t : ℝ ↦ Real.exp (-(s * t))) =ᵐ[μ] 1 := by
      rw [EventuallyEq, ae_iff]
      refine measure_mono_null (fun _ ht ↦ ?_) (measure_union_null hsupp hμ_zero)
      exact lt_or_gt_of_ne fun h0 ↦ ht (by simp [h0])
    have hval : takacsStep μ r σ = 1 := by
      rw [takacsStep_def, laplaceStieltjes_def, restrict_Ici_zero_eq_self hsupp]
      dsimp only [s] at hae; rw [integral_congr_ae hae]; simp
    exact hval ▸ hσ.2

/-- When $r \int_{\mathbb{R}} t\,\mathrm{d}\mu(t) \le 1$, `takacsStep μ r` has no fixed point in
$(0, 1)$. -/
theorem not_exists_takacsStep_fixedPoint_Ioo_of_mul_integral_le_one (hsupp : μ (Iio 0) = 0)
    (hint : Integrable id μ) {r : ℝ} (hr : 0 < r) (hle : r * ∫ t, t ∂μ ≤ 1) :
    ¬ ∃ σ ∈ Ioo (0 : ℝ) 1, takacsStep μ r σ = σ :=
  fun ⟨_, hσ, hfix⟩ ↦ (lt_takacsStep_of_mul_integral_le_one hsupp hint hr hle hσ).ne' hfix

end ProbabilityTakacs

end TakacsRoot

/-! ### Closed-form Laplace–Stieltjes transforms and signed derivatives for canonical laws -/

section StandardDistributions

/-- Closed-form signed moment-transform of a Dirac measure $\delta_a$ for $a \ge 0$:
$L_{\delta_a, n}(s) = a^n e^{-sa}$. -/
@[simp, grind =]
theorem laplaceStieltjesDeriv_dirac {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (s : ℝ) :
    laplaceStieltjesDeriv (Measure.dirac a) n s = a ^ n * Real.exp (-(s * a)) := by
  have hres : (Measure.dirac a).restrict (Ici 0) = Measure.dirac a :=
    Measure.restrict_eq_self_of_ae_mem (by simp [ha])
  rw [laplaceStieltjesDeriv_def, hres, integral_dirac]

/-- Closed-form Laplace–Stieltjes transform of a Dirac measure $\delta_a$ for $a \ge 0$:
$L_{\delta_a}(s) = e^{-sa}$. -/
@[simp, grind =]
theorem laplaceStieltjes_dirac {a : ℝ} (ha : 0 ≤ a) (s : ℝ) :
    laplaceStieltjes (Measure.dirac a) s = Real.exp (-(s * a)) := by
  simpa using laplaceStieltjesDeriv_dirac ha 0 s

private lemma measure_Iio_zero_gammaMeasure (a r : ℝ) : (gammaMeasure a r) (Iio 0) = 0 := by
  have hae := TauCeti.Probability.ae_pos_gammaMeasure a r
  rw [ae_iff] at hae
  exact measure_mono_null (fun _ (hx : _ < 0) ↦ not_lt.mpr hx.le) hae

private lemma measure_Iio_zero_expMeasure (r : ℝ) : (expMeasure r) (Iio 0) = 0 :=
  measure_Iio_zero_gammaMeasure 1 r

private lemma integrableOn_rpow_nat_exp_Ioi {b : ℝ} (hb : 0 < b) (m : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (((m + 1 : ℕ) : ℝ) - 1) * Real.exp (-(b * t))) (Ioi 0) := by
  simpa only [Real.rpow_one, neg_mul] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ))
      (s := ((m + 1 : ℕ) : ℝ) - 1) (b := b)
      (by push_cast; linarith : (-1 : ℝ) < ((m + 1 : ℕ) : ℝ) - 1) one_pos hb

private lemma integral_rpow_nat_exp_Ioi {b : ℝ} (hb : 0 < b) (m : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ (((m + 1 : ℕ) : ℝ) - 1) * Real.exp (-(b * t)) =
      (m.factorial : ℝ) / b ^ (m + 1) := by
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (Nat.cast_pos.mpr (Nat.succ_pos m)) hb,
    Real.rpow_natCast, one_div, inv_pow, Nat.cast_succ, Real.Gamma_nat_eq_factorial,
    inv_mul_eq_div]

private lemma expWeight_mul_pow_exp (r s t : ℝ) (n : ℕ) :
    r * Real.exp (-(r * t)) * (t ^ n * Real.exp (-(s * t))) =
      r * (t ^ (((n + 1 : ℕ) : ℝ) - 1) * Real.exp (-((s + r) * t))) := by
  push_cast
  rw [add_sub_cancel_right, Real.rpow_natCast]
  calc
    r * Real.exp (-(r * t)) * (t ^ n * Real.exp (-(s * t)))
        = r * (t ^ n * (Real.exp (-(r * t)) * Real.exp (-(s * t)))) := by ring
    _ = r * (t ^ n * Real.exp (-((s + r) * t))) := by rw [← Real.exp_add]; congr 3; ring

/-- For an exponential law `expMeasure r` ($r > 0$) and $s > -r$, $t \mapsto t^n e^{-st}$ is
integrable for every $n \in \mathbb{N}$. -/
theorem integrable_pow_mul_exp_neg_expMeasure {r s : ℝ} (hr : 0 < r) (hs : -r < s) (n : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ n * Real.exp (-(s * t))) (expMeasure r) := by
  rw [TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr]
  simp only [smul_eq_mul]
  exact IntegrableOn.congr_fun
    ((integrableOn_rpow_nat_exp_Ioi (by linarith : 0 < s + r) n).const_mul r)
    (fun t _ ↦ (expWeight_mul_pow_exp r s t n).symm) measurableSet_Ioi

/-- Closed-form Laplace–Stieltjes transform of `expMeasure r` for $r > 0$ and $s > -r$:
$L_{\mathrm{Exp}(r)}(s) = \frac{r}{s + r}$. -/
@[simp, grind =]
theorem laplaceStieltjes_expMeasure {r s : ℝ} (hr : 0 < r) (hs : -r < s) :
    laplaceStieltjes (expMeasure r) s = r / (s + r) := by
  rw [laplaceStieltjes_eq_mgf (measure_Iio_zero_expMeasure r),
    TauCeti.Probability.mgf_id_expMeasure hr (by linarith : -s < r)]
  ring

/-- Closed-form $n$-th signed moment-transform of `expMeasure r` for $r > 0$, $n \in \mathbb{N}$,
and $s > -r$: $L_{\mathrm{Exp}(r), n}(s) = \frac{n!\,r}{(s + r)^{n+1}}$. -/
@[simp, grind =]
theorem laplaceStieltjesDeriv_expMeasure {r : ℝ} (hr : 0 < r) (n : ℕ) {s : ℝ} (hs : -r < s) :
    laplaceStieltjesDeriv (expMeasure r) n s =
      (n.factorial : ℝ) * r / (s + r) ^ (n + 1) := by
  have hsr : 0 < s + r := by linarith
  rw [laplaceStieltjesDeriv_eq_integral (measure_Iio_zero_expMeasure r),
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr]
  simp only [smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ expWeight_mul_pow_exp r s t n,
    integral_const_mul, integral_rpow_nat_exp_Ioi hsr n]
  ring

private lemma gammaWeight_mul_pow_exp (m n : ℕ) (θ s : ℝ) {t : ℝ} (ht : 0 < t) :
    θ ^ ((m + 1 : ℕ) : ℝ) / Real.Gamma ((m + 1 : ℕ) : ℝ) *
        t ^ (((m + 1 : ℕ) : ℝ) - 1) * Real.exp (-(θ * t)) * (t ^ n * Real.exp (-(s * t))) =
      (θ ^ (m + 1) / (m.factorial : ℝ)) *
        (t ^ (((m + n + 1 : ℕ) : ℝ) - 1) * Real.exp (-((s + θ) * t))) := by
  rw [Real.rpow_natCast, Nat.cast_succ m, Real.Gamma_nat_eq_factorial, ← Nat.cast_succ m]
  have hpow : t ^ (((m + 1 : ℕ) : ℝ) - 1) * t ^ n = t ^ (((m + n + 1 : ℕ) : ℝ) - 1) := by
    rw [← Real.rpow_natCast t n, ← Real.rpow_add ht]; congr 1; push_cast; ring
  calc
    θ ^ (m + 1) / (m.factorial : ℝ) * t ^ (((m + 1 : ℕ) : ℝ) - 1) * Real.exp (-(θ * t)) *
        (t ^ n * Real.exp (-(s * t)))
        = (θ ^ (m + 1) / (m.factorial : ℝ)) *
            ((t ^ (((m + 1 : ℕ) : ℝ) - 1) * t ^ n) *
              (Real.exp (-(θ * t)) * Real.exp (-(s * t)))) := by ring
    _ = (θ ^ (m + 1) / (m.factorial : ℝ)) *
          (t ^ (((m + n + 1 : ℕ) : ℝ) - 1) * Real.exp (-((s + θ) * t))) := by
        rw [hpow, ← Real.exp_add]; congr 3; ring

/-- For a $k$-phase Erlang law `gammaMeasure (k : ℝ) θ` ($k \ge 1$, $\theta > 0$) and
$s > -\theta$, $t \mapsto t^n e^{-st}$ is integrable for every $n \in \mathbb{N}$. -/
theorem integrable_pow_mul_exp_neg_gammaMeasure_nat {k : ℕ} {θ s : ℝ} (hk : 1 ≤ k) (hθ : 0 < θ)
    (hs : -θ < s) (n : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ n * Real.exp (-(s * t))) (gammaMeasure (k : ℝ) θ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hk_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi hk_pos hθ]
  simp only [smul_eq_mul]
  exact IntegrableOn.congr_fun
    ((integrableOn_rpow_nat_exp_Ioi (by linarith : 0 < s + θ) (m + n)).const_mul
      (θ ^ (m + 1) / (m.factorial : ℝ)))
    (fun t ht ↦ (gammaWeight_mul_pow_exp m n θ s ht).symm) measurableSet_Ioi

/-- Closed-form Laplace–Stieltjes transform of a $k$-phase Erlang law `gammaMeasure (k : ℝ) θ`
($k \ge 1$, $\theta > 0$) for $s > -\theta$:
$L_{\mathrm{Gamma}(k,\theta)}(s) = \left(\frac{\theta}{s + \theta}\right)^k$. -/
@[simp, grind =]
theorem laplaceStieltjes_gammaMeasure_nat {k : ℕ} {θ s : ℝ} (hk : 1 ≤ k) (hθ : 0 < θ)
    (hs : -θ < s) :
    laplaceStieltjes (gammaMeasure (k : ℝ) θ) s = (θ / (s + θ)) ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsθ : 0 < s + θ := by linarith
  rw [laplaceStieltjes_eq_mgf (measure_Iio_zero_gammaMeasure (k : ℝ) θ),
    TauCeti.Probability.mgf_id_gammaMeasure hk_pos hθ (by linarith : -s < θ)]
  have hbase : 1 - (-s) / θ = (s + θ) / θ := by field_simp [hθ.ne']; ring
  rw [hbase, Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow, inv_div]

/-- Closed-form $n$-th signed moment-transform of a $k$-phase Erlang law `gammaMeasure (k : ℝ) θ`
($k \ge 1$, $\theta > 0$) for $n \in \mathbb{N}$ and $s > -\theta$:
$L_{\mathrm{Gamma}(k,\theta), n}(s)
  = \frac{n!\,\binom{k + n - 1}{k - 1}\theta^k}{(s + \theta)^{k + n}}$. -/
@[simp, grind =]
theorem laplaceStieltjesDeriv_gammaMeasure_nat {k : ℕ} {θ : ℝ} (hk : 1 ≤ k) (hθ : 0 < θ)
    (n : ℕ) {s : ℝ} (hs : -θ < s) :
    laplaceStieltjesDeriv (gammaMeasure (k : ℝ) θ) n s =
      (n.factorial : ℝ) * (Nat.choose (k + n - 1) (k - 1) : ℝ) * θ ^ k / (s + θ) ^ (k + n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hk_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hsθ : 0 < s + θ := by linarith
  rw [laplaceStieltjesDeriv_eq_integral (measure_Iio_zero_gammaMeasure ((m + 1 : ℕ) : ℝ) θ),
    TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hk_pos hθ]
  simp only [smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦ gammaWeight_mul_pow_exp m n θ s ht,
    integral_const_mul, integral_rpow_nat_exp_Ioi hsθ (m + n)]
  have hsub1 : m + 1 + n - 1 = m + n := by omega
  have hsub2 : m + 1 - 1 = m := by omega
  have hadd : m + 1 + n = m + n + 1 := by omega
  rw [hsub1, hsub2, hadd]
  have hchoose : ((m + n).factorial : ℝ) =
      (Nat.choose (m + n) m : ℝ) * (m.factorial : ℝ) * (n.factorial : ℝ) := by
    exact_mod_cast (show Nat.choose (m + n) m * m.factorial * n.factorial = (m + n).factorial by
      simpa [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m n)).symm
  have hmfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [hchoose]
  field_simp [hmfac, hsθ.ne']

private lemma measure_Iio_zero_hyperexponentialMeasure {ι : Type*} [Fintype ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) (r : ι → ℝ) :
    (TauCeti.Probability.hyperexponentialMeasure p r) (Iio 0) = 0 := by
  have hae := TauCeti.Probability.ae_pos_hyperexponentialMeasure p r
  rw [ae_iff] at hae
  exact measure_mono_null (fun _ (hx : _ < 0) ↦ not_lt.mpr hx.le) hae

/-- Under a valid finite hyper-exponential mixture `hyperexponentialMeasure p r`, when
$s > -r_i$ for every active weight $p_i > 0$, $t \mapsto t^n e^{-st}$ is integrable for every
$n \in \mathbb{N}$. -/
theorem integrable_pow_mul_exp_neg_hyperexponentialMeasure {ι : Type*} [Fintype ι]
    {p : Convexity.StdSimplex ℝ≥0 ι} {r : ι → ℝ} {s : ℝ}
    (hr : ∀ i, 0 < p.weights i → 0 < r i) (hs : ∀ i, 0 < p.weights i → -r i < s) (n : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ n * Real.exp (-(s * t)))
      (TauCeti.Probability.hyperexponentialMeasure p r) := by
  rw [TauCeti.Probability.integrable_hyperexponentialMeasure_iff hr]
  exact fun i hi ↦ integrable_pow_mul_exp_neg_expMeasure (hr i hi) (hs i hi) n

/-- Closed-form Laplace–Stieltjes transform of a finite hyper-exponential mixture
`hyperexponentialMeasure p r` when $r_i > 0$ and $s > -r_i$ on all active weights $p_i > 0$:
$L_\mu(s) = \sum_i \frac{p_i r_i}{s + r_i}$. -/
@[simp, grind =]
theorem laplaceStieltjes_hyperexponentialMeasure {ι : Type*} [Fintype ι]
    {p : Convexity.StdSimplex ℝ≥0 ι} {r : ι → ℝ} {s : ℝ}
    (hr : ∀ i, 0 < p.weights i → 0 < r i) (hs : ∀ i, 0 < p.weights i → -r i < s) :
    laplaceStieltjes (TauCeti.Probability.hyperexponentialMeasure p r) s =
      ∑ i, (p.weights i : ℝ) * r i / (s + r i) := by
  rw [laplaceStieltjes_eq_mgf (measure_Iio_zero_hyperexponentialMeasure p r),
    TauCeti.Probability.mgf_id_hyperexponentialMeasure hr (fun i hi ↦ by linarith [hs i hi])]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Closed-form $n$-th signed moment-transform of a finite hyper-exponential mixture
`hyperexponentialMeasure p r` when $r_i > 0$ and $s > -r_i$ on all active weights $p_i > 0$:
$L_{\mu, n}(s) = n! \sum_i \frac{p_i r_i}{(s + r_i)^{n+1}}$. -/
@[simp, grind =]
theorem laplaceStieltjesDeriv_hyperexponentialMeasure {ι : Type*} [Fintype ι]
    {p : Convexity.StdSimplex ℝ≥0 ι} {r : ι → ℝ}
    (hr : ∀ i, 0 < p.weights i → 0 < r i) (n : ℕ) {s : ℝ} (hs : ∀ i, 0 < p.weights i → -r i < s) :
    laplaceStieltjesDeriv (TauCeti.Probability.hyperexponentialMeasure p r) n s =
      (n.factorial : ℝ) * ∑ i, (p.weights i : ℝ) * r i / (s + r i) ^ (n + 1) := by
  have hf := integrable_pow_mul_exp_neg_hyperexponentialMeasure hr hs n
  rw [laplaceStieltjesDeriv_eq_integral (measure_Iio_zero_hyperexponentialMeasure p r),
    TauCeti.Probability.integral_hyperexponentialMeasure hr hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hwi : p.weights i = 0
  · simp [hwi]
  · have hpos : 0 < p.weights i := pos_iff_ne_zero.mpr hwi
    have hcomp := laplaceStieltjesDeriv_expMeasure (hr i hpos) n (hs i hpos)
    rw [laplaceStieltjesDeriv_eq_integral (measure_Iio_zero_expMeasure (r i))] at hcomp
    rw [smul_eq_mul, hcomp]
    ring

end StandardDistributions

end PaperLib.ProbabilityTheory
