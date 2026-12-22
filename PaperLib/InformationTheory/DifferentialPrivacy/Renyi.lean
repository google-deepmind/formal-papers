module

public import PaperLib.InformationTheory.DifferentialPrivacy.Basic
public import PaperLib.InformationTheory.DifferentialPrivacy.GaussianDifferentialPrivacy.Defs
public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.InformationTheory.Renyi.Gaussian

import PaperLib.InformationTheory.DifferentialPrivacy.RenyiMoments
import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Monotonicity

/-!
# Rényi Differential Privacy, Optimal Approximate-DP Conversion, and Subsampling Amplification

This module develops Rényi differential privacy, general-adjacency measure-theoretic differential
privacy, metric privacy, optimal conversion from Rényi differential privacy to $(\varepsilon,
\delta)$-differential privacy, Poisson-subsampled mixture Rényi divergence amplification, and
cumulant-generating-function convexity interpolation, proved unconditionally under standard Lean
axioms:

1. **General-adjacency measure DP, metric privacy, and Rényi differential privacy**:
   `InformationTheory.IsMeasureApproxDP` (factored onto `InformationTheory.IsRelApproxDP`),
   `InformationTheory.IsMetricPrivate`, and `InformationTheory.IsMeasureRenyiDP` (factored onto
   `PaperLib.InformationTheory.IsRelRenyiDP`) on arbitrary measurable outcome spaces, with
   symmetric one-sided event characterizations, bridges to dataset Hamming differential privacy
   (`InformationTheory.IsDifferentiallyPrivate`) and discrete Markov kernels
   (`InformationTheory.IsApproxDP`), post-processing under measurable maps and Markov kernels,
   monotonicity in order and budget, finite-product composition, and the univariate Gaussian
   mechanism (`InformationTheory.isMeasureRenyiDP_gaussianReal`).
2. **Optimal conversion from Rényi DP to $(\varepsilon, \delta)$-DP** (Canonne, Kamath, and
   Steinke, 2022): closed-form privacy curves `InformationTheory.rdpToApproxDPDelta` and
   `InformationTheory.rdpToApproxDPEps`, exact inverse duality, one-sided and two-sided event
   indistinguishability from Rényi divergence bounds
   (`InformationTheory.measureReal_le_exp_mul_add_rdpToApproxDPDelta`,
   `InformationTheory.isApproxIndistinguishable_of_renyiDiv_le`), and infimum conversion across
   sets of supercritical orders (`InformationTheory.IsMeasureRenyiDP.isMeasureApproxDP_sInf`).
3. **Poisson-subsampled mixture amplification and CGF convexity interpolation** (Zhu and Wang,
   2019; Wang, Balle, and Kasiviswanathan, 2019): forward and backward integer-order Rényi
   divergence bounds `InformationTheory.renyiDiv_mixture_le_subsampledRenyiUpper` for mixtures
   $(1 - \gamma) Q + \gamma P$ against $Q$, Kullback–Leibler mixture contraction at order $1$,
   and Hölder log-convexity interpolation of Hellinger integrals and supercritical Rényi
   divergences across real orders.
4. **Sharpness and non-vacuity witnesses**: non-degenerate Gaussian and Dirac mechanisms on `Bool`
   and logistic Bernoulli metric privacy on $\mathbb{R}$.

## Main declarations

* `InformationTheory.IsMeasureApproxDP`, `InformationTheory.IsMetricPrivate`,
  `InformationTheory.IsMeasureRenyiDP`: measure-theoretic $(\varepsilon, \delta)$-DP for general
  adjacency relations, $\varepsilon d_{\mathcal{X}}$-metric privacy, and $(\alpha, \tau)$-Rényi DP.
* `InformationTheory.IsDiscreteMarkovKernel.isMeasureApproxDP_iff_isApproxDP`,
  `InformationTheory.isMeasureApproxDP_adjacentDatasets_iff`: bridges between
  `IsMeasureApproxDP`, finite-outcome `IsApproxDP`, and dataset `IsDifferentiallyPrivate`.
* `InformationTheory.IsMeasureRenyiDP.map`, `InformationTheory.IsMeasureRenyiDP.comp_right`,
  `InformationTheory.IsMeasureRenyiDP.pi`, `InformationTheory.IsMeasureRenyiDP.pi_fin`,
  `InformationTheory.isMeasureRenyiDP_gaussianReal`: post-processing, finite-product composition,
  and Gaussian mechanism Rényi differential privacy.
* `InformationTheory.rdpToApproxDPDelta`, `InformationTheory.rdpToApproxDPEps`,
  `InformationTheory.measureReal_le_exp_mul_add_rdpToApproxDPDelta`,
  `InformationTheory.isApproxIndistinguishable_of_renyiDiv_le`,
  `InformationTheory.IsMeasureRenyiDP.isMeasureApproxDP`,
  `InformationTheory.IsMeasureRenyiDP.isMeasureApproxDP_sInf`: optimal Rényi-to-$(\varepsilon,
  \delta)$ conversion.
* `InformationTheory.subsampledRenyiUpper`,
  `InformationTheory.renyiDiv_mixture_left_le_subsampledRenyiUpper`,
  `InformationTheory.renyiDiv_mixture_right_le_subsampledRenyiUpper`,
  `InformationTheory.renyiDiv_mixture_le_subsampledRenyiUpper`,
  `InformationTheory.klDiv_mixture_left_le`, `InformationTheory.klDiv_mixture_right_le`:
  forward and backward subsampled mixture Rényi and KL amplification bounds.
* `InformationTheory.hellingerIntegral_convex_combo_le`,
  `InformationTheory.renyiDiv_ofReal_convex_combo_le`,
  `InformationTheory.renyiDiv_ofReal_le_of_nat_floor`: Hölder CGF convexity interpolation for
  supercritical Rényi divergences.

## References

* Sayan Biswas, Mark Dras, Pedro Faustini, Natasha Fernandes, Annabelle McIver, et al.,
  *Comparing privacy notions for protection against reconstruction attacks in machine learning*,
  arXiv:2502.04045 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### General-adjacency measure DP, metric privacy, and Rényi differential privacy -/

section PrivacyNotions

section MeasureApproxDP

variable {X Y : Type*} [MeasurableSpace Y]

/-- A randomized mechanism $M : X \to \mathrm{Measure}\,Y$ satisfies measure-theoretic
$(\varepsilon, \delta)$-differential privacy with respect to an adjacency relation $\mathrm{Adj}$
on $X$ if $M(x) \approx_{\varepsilon, \delta} M(x')$ for all adjacent inputs $x, x' \in X$. -/
@[expose] def IsMeasureApproxDP (Adj : X → X → Prop) (M : X → Measure Y) (ε δ : ℝ) : Prop :=
  IsRelApproxDP Adj M ε δ

lemma isMeasureApproxDP_def (Adj : X → X → Prop) (M : X → Measure Y) (ε δ : ℝ) :
    IsMeasureApproxDP Adj M ε δ =
      (∀ ⦃x x' : X⦄, Adj x x' → IsApproxIndistinguishable ε δ (M x) (M x')) := by rfl

@[simp, grind =]
lemma isMeasureApproxDP_iff {Adj : X → X → Prop} {M : X → Measure Y} {ε δ : ℝ} :
    IsMeasureApproxDP Adj M ε δ ↔
      ∀ ⦃x x' : X⦄, Adj x x' → IsApproxIndistinguishable ε δ (M x) (M x') := by rfl

/-- Any input-independent finite-measure mechanism is $(0, 0)$-differentially private. -/
lemma isMeasureApproxDP_const (Adj : X → X → Prop) (P : Measure Y) [IsFiniteMeasure P] :
    IsMeasureApproxDP Adj (fun _ ↦ P) 0 0 :=
  isRelApproxDP_const Adj P

/-- Parameter monotonicity of `InformationTheory.IsMeasureApproxDP`. -/
lemma IsMeasureApproxDP.mono {Adj : X → X → Prop} {M : X → Measure Y} {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (h : IsMeasureApproxDP Adj M ε₁ δ₁) (hε : ε₁ ≤ ε₂) (hδ : δ₁ ≤ δ₂) :
    IsMeasureApproxDP Adj M ε₂ δ₂ :=
  IsRelApproxDP.mono h hε hδ

/-- Post-processing invariance of `InformationTheory.IsMeasureApproxDP` under measurable maps. -/
theorem IsMeasureApproxDP.map {Y' : Type*} [MeasurableSpace Y']
    {Adj : X → X → Prop} {M : X → Measure Y} {ε δ : ℝ}
    (h : IsMeasureApproxDP Adj M ε δ) {f : Y → Y'} (hf : Measurable f) :
    IsMeasureApproxDP Adj (fun x ↦ (M x).map f) ε δ :=
  IsRelApproxDP.map h hf

/-- Under a symmetric adjacency relation and finite output measures, `IsMeasureApproxDP` is
equivalent to the one-sided measurable-event bound $M(x)(S) \le e^\varepsilon M(x')(S) + \delta$. -/
theorem isMeasureApproxDP_iff_forall_measurableSet {Adj : X → X → Prop}
    (hSymm : Std.Symm Adj) (M : X → Measure Y) [∀ x, IsFiniteMeasure (M x)] (ε δ : ℝ) :
    IsMeasureApproxDP Adj M ε δ ↔
      ∀ ⦃x x' : X⦄, Adj x x' → ∀ S : Set Y, MeasurableSet S →
        (M x).real S ≤ Real.exp ε * (M x').real S + δ :=
  isRelApproxDP_iff_forall_measurableSet (fun _ _ h ↦ hSymm.symm _ _ h) M ε δ

/-- On $n$-sample datasets under Hamming-1 replacement adjacency `AdjacentDatasets`,
`IsMeasureApproxDP` coincides with `IsDifferentiallyPrivate`. -/
theorem isMeasureApproxDP_adjacentDatasets_iff {Z : Type*} {n : ℕ}
    (A : (Fin n → Z) → Measure Y) (ε δ : ℝ) :
    IsMeasureApproxDP AdjacentDatasets A ε δ ↔ IsDifferentiallyPrivate A ε δ :=
  (isDifferentiallyPrivate_iff_isRelApproxDP A ε δ).symm

end MeasureApproxDP

section DiscreteBridge

/-- For a discrete Markov kernel on a finite measurable space with measurable singletons and a
symmetric adjacency relation, measure-theoretic `IsMeasureApproxDP` on `hM.toMeasure` is equivalent
to discrete `IsApproxDP`. -/
theorem IsDiscreteMarkovKernel.isMeasureApproxDP_iff_isApproxDP {X Y : Type*}
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {Adj : X → X → Prop} (hSymm : Std.Symm Adj)
    {M : X → Y → ℝ} (hM : IsDiscreteMarkovKernel M) (ε δ : ℝ) :
    IsMeasureApproxDP Adj hM.toMeasure ε δ ↔ IsApproxDP Adj M ε δ := by
  rw [isMeasureApproxDP_iff_forall_measurableSet hSymm, isApproxDP_iff]
  refine ⟨fun h x x' hAdj S ↦ ?_, fun h x x' hAdj E _ ↦ ?_⟩
  · simpa [hM.measureReal_toMeasure_finset] using h hAdj (S : Set Y) S.measurableSet
  · classical
    let S : Finset Y := Finset.univ.filter (· ∈ E)
    have hSE : (S : Set Y) = E := by ext y; simp [S]
    rw [← hSE, hM.measureReal_toMeasure_finset, hM.measureReal_toMeasure_finset]
    exact h hAdj S

end DiscreteBridge

section MetricPrivacy

variable {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace Y]

/-- A randomized mechanism $M : X \to \mathrm{Measure}\,Y$ on a pseudometric input space $(X, d)$
is $\varepsilon$-metric differentially private ($d_{\mathcal{X}}$-private) if
$M(x) \approx_{\varepsilon d(x, x'),\, 0} M(x')$ for all $x, x' \in X$. -/
def IsMetricPrivate (M : X → Measure Y) (ε : ℝ) : Prop :=
  ∀ x x' : X, IsApproxIndistinguishable (ε * dist x x') 0 (M x) (M x')

lemma isMetricPrivate_def (M : X → Measure Y) (ε : ℝ) :
    IsMetricPrivate M ε =
      (∀ x x' : X, IsApproxIndistinguishable (ε * dist x x') 0 (M x) (M x')) := by rfl

@[simp, grind =]
lemma isMetricPrivate_iff {M : X → Measure Y} {ε : ℝ} :
    IsMetricPrivate M ε ↔
      ∀ x x' : X, IsApproxIndistinguishable (ε * dist x x') 0 (M x) (M x') := by rfl

/-- At unit scale $\varepsilon = 1$, metric privacy reduces to
$M(x) \approx_{d(x, x'),\, 0} M(x')$ for all $x, x' \in X$. -/
lemma isMetricPrivate_one_iff {M : X → Measure Y} :
    IsMetricPrivate M 1 ↔ ∀ x x' : X, IsApproxIndistinguishable (dist x x') 0 (M x) (M x') := by
  simp [isMetricPrivate_iff]

/-- Any input-independent finite-measure mechanism is $0$-metric private. -/
lemma isMetricPrivate_const (P : Measure Y) [IsFiniteMeasure P] :
    IsMetricPrivate (fun (_ : X) ↦ P) 0 := by intro _ _; simp

/-- Parameter monotonicity of `InformationTheory.IsMetricPrivate`. -/
lemma IsMetricPrivate.mono {M : X → Measure Y} {ε₁ ε₂ : ℝ}
    (h : IsMetricPrivate M ε₁) (hε : ε₁ ≤ ε₂) : IsMetricPrivate M ε₂ :=
  fun x x' ↦ (h x x').mono (mul_le_mul_of_nonneg_right hε dist_nonneg) le_rfl

/-- Post-processing invariance of `InformationTheory.IsMetricPrivate` under measurable maps. -/
theorem IsMetricPrivate.map {Y' : Type*} [MeasurableSpace Y']
    {M : X → Measure Y} {ε : ℝ} (h : IsMetricPrivate M ε) {f : Y → Y'} (hf : Measurable f) :
    IsMetricPrivate (fun x ↦ (M x).map f) ε :=
  fun x x' ↦ (h x x').map hf

/-- For finite-measure mechanisms, $\varepsilon$-metric privacy is equivalent to the one-sided
event inequality $M(x)(S) \le e^{\varepsilon d(x, x')} M(x')(S)$ over all measurable sets $S$. -/
theorem isMetricPrivate_iff_forall_measurableSet (M : X → Measure Y) [∀ x, IsFiniteMeasure (M x)]
    (ε : ℝ) :
    IsMetricPrivate M ε ↔
      ∀ x x' : X, ∀ S : Set Y, MeasurableSet S →
        (M x).real S ≤ Real.exp (ε * dist x x') * (M x').real S := by
  refine ⟨fun h x x' S hS ↦ by simpa using ((h x x').approxIndistinguishableReal hS).1,
    fun h x x' ↦ (isApproxIndistinguishable_iff_forall _ 0 (M x) (M x')).2 fun S hS ↦ ?_⟩
  rw [approxIndistinguishableReal_iff]
  exact ⟨by simpa using h x x' S hS, by simpa [dist_comm x' x] using h x' x S hS⟩

end MetricPrivacy

section RenyiDP

variable {X Y : Type*} [MeasurableSpace Y]

/-- A randomized mechanism $M : X \to \mathrm{Measure}\,Y$ satisfies $(\alpha, \tau)$-Rényi
differential privacy with respect to $\mathrm{Adj}$ if
$D_\alpha(M(x) \Vert M(x')) \le \tau$ for all adjacent inputs $x, x' \in X$. -/
@[expose] def IsMeasureRenyiDP (Adj : X → X → Prop) (M : X → Measure Y) (α τ : ℝ) : Prop :=
  PaperLib.InformationTheory.IsRelRenyiDP Adj (ENNReal.ofReal α) (ENNReal.ofReal τ) M

lemma isMeasureRenyiDP_def (Adj : X → X → Prop) (M : X → Measure Y) (α τ : ℝ) :
    IsMeasureRenyiDP Adj M α τ =
      (∀ ⦃x x' : X⦄, Adj x x' → renyiDiv (ENNReal.ofReal α) (M x) (M x') ≤ ENNReal.ofReal τ) := by
  rfl

@[simp, grind =]
lemma isMeasureRenyiDP_iff {Adj : X → X → Prop} {M : X → Measure Y} {α τ : ℝ} :
    IsMeasureRenyiDP Adj M α τ ↔
      ∀ ⦃x x' : X⦄, Adj x x' → renyiDiv (ENNReal.ofReal α) (M x) (M x') ≤ ENNReal.ofReal τ := by rfl

/-- Any input-independent probability-measure mechanism satisfies $(\alpha, \tau)$-Rényi DP. -/
lemma isMeasureRenyiDP_const (Adj : X → X → Prop) (P : Measure Y) [IsProbabilityMeasure P]
    (α τ : ℝ) : IsMeasureRenyiDP Adj (fun _ ↦ P) α τ :=
  PaperLib.InformationTheory.isRelRenyiDP_const Adj (ENNReal.ofReal α) (ENNReal.ofReal τ) P

/-- Monotonicity of `InformationTheory.IsMeasureRenyiDP` in the divergence budget $\tau$. -/
lemma IsMeasureRenyiDP.mono_tau {Adj : X → X → Prop} {M : X → Measure Y} {α τ₁ τ₂ : ℝ}
    (h : IsMeasureRenyiDP Adj M α τ₁) (hτ : τ₁ ≤ τ₂) : IsMeasureRenyiDP Adj M α τ₂ :=
  PaperLib.InformationTheory.IsRelRenyiDP.mono h (ENNReal.ofReal_le_ofReal hτ)

/-- Order monotonicity of `InformationTheory.IsMeasureRenyiDP`: if a probability-measure mechanism
is $(\alpha_2, \tau)$-Rényi DP and $\alpha_1 \le \alpha_2$, then it is $(\alpha_1, \tau)$-Rényi DP.
-/
theorem IsMeasureRenyiDP.mono_alpha {Adj : X → X → Prop} {M : X → Measure Y}
    [∀ x, IsProbabilityMeasure (M x)] {α₁ α₂ τ : ℝ}
    (h : IsMeasureRenyiDP Adj M α₂ τ) (hα : α₁ ≤ α₂) : IsMeasureRenyiDP Adj M α₁ τ :=
  fun x x' hAdj ↦ (renyiDiv_mono (μ := M x) (ν := M x') (ENNReal.ofReal_le_ofReal hα)).trans
    (h hAdj)

/-- Deterministic measurable post-processing invariance of `InformationTheory.IsMeasureRenyiDP`. -/
theorem IsMeasureRenyiDP.map {Z : Type*} [MeasurableSpace Z]
    {Adj : X → X → Prop} {M : X → Measure Y} [∀ x, IsProbabilityMeasure (M x)]
    {α τ : ℝ} (h : IsMeasureRenyiDP Adj M α τ) {g : Y → Z} (hg : Measurable g) :
    IsMeasureRenyiDP Adj (fun x ↦ (M x).map g) α τ :=
  fun _ _ hAdj ↦ (renyiDiv_map_le (ENNReal.ofReal α) hg).trans (h hAdj)

/-- Randomized Markov-kernel post-processing invariance of `InformationTheory.IsMeasureRenyiDP`. -/
theorem IsMeasureRenyiDP.comp_right {Z : Type*} [MeasurableSpace Z]
    {Adj : X → X → Prop} {M : X → Measure Y} [∀ x, IsProbabilityMeasure (M x)]
    {α τ : ℝ} (h : IsMeasureRenyiDP Adj M α τ) (κ : Kernel Y Z) [IsMarkovKernel κ] :
    IsMeasureRenyiDP Adj (fun x ↦ κ ∘ₘ M x) α τ :=
  fun _ _ hAdj ↦ (renyiDiv_comp_right_le (ENNReal.ofReal α) κ).trans (h hAdj)

/-- Finite-product composition of Rényi differential privacy across a finite family of independent
mechanisms for $\alpha > 0$ and nonnegative budgets $\tau_i \ge 0$. -/
theorem IsMeasureRenyiDP.pi {ι : Type*} [Fintype ι] {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]
    {Adj : X → X → Prop} {M : ∀ i, X → Measure (Y i)} [∀ i x, IsProbabilityMeasure (M i x)]
    {α : ℝ} (hα : 0 < α) {τ : ι → ℝ} (hτ : ∀ i, 0 ≤ τ i)
    (hM : ∀ i, IsMeasureRenyiDP Adj (M i) α (τ i)) :
    IsMeasureRenyiDP Adj (fun x ↦ Measure.pi (fun i ↦ M i x)) α (∑ i, τ i) := by
  intro x x' hAdj
  rw [renyiDiv_pi _ _ (ENNReal.ofReal_pos.2 hα).ne', ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hτ i]
  exact Finset.sum_le_sum fun i _ ↦ hM i hAdj

/-- Homogeneous finite-product composition of Rényi DP over a `Fintype` index set $\iota$. -/
theorem IsMeasureRenyiDP.pi_const {ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ i, MeasurableSpace (Y i)] {Adj : X → X → Prop} {M : ∀ i, X → Measure (Y i)}
    [∀ i x, IsProbabilityMeasure (M i x)] {α τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ)
    (hM : ∀ i, IsMeasureRenyiDP Adj (M i) α τ) :
    IsMeasureRenyiDP Adj (fun x ↦ Measure.pi (fun i ↦ M i x)) α ((Fintype.card ι : ℝ) * τ) := by
  simpa [Finset.sum_const, nsmul_eq_mul] using IsMeasureRenyiDP.pi hα (fun _ ↦ hτ) hM

/-- $N$-fold homogeneous product composition of Rényi DP indexed by `Fin N`. -/
theorem IsMeasureRenyiDP.pi_fin {N : ℕ} {Y : Fin N → Type*} [∀ i, MeasurableSpace (Y i)]
    {Adj : X → X → Prop} {M : ∀ i, X → Measure (Y i)} [∀ i x, IsProbabilityMeasure (M i x)]
    {α τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) (hM : ∀ i, IsMeasureRenyiDP Adj (M i) α τ) :
    IsMeasureRenyiDP Adj (fun x ↦ Measure.pi (fun i ↦ M i x)) α ((N : ℝ) * τ) := by
  simpa using IsMeasureRenyiDP.pi_const hα hτ hM

/-- **Univariate Gaussian mechanism Rényi differential privacy** (Mironov, 2017): if $f : X \to
\mathbb{R}$ has sensitivity $\Delta$ across $\mathrm{Adj}$, then for every variance $v \ne 0$ and
order $\alpha > 0$, $x \mapsto \mathcal{N}(f(x), v)$ is
$\bigl(\alpha,\, \frac{\alpha \Delta^2}{2 v}\bigr)$-Rényi differentially private. -/
theorem isMeasureRenyiDP_gaussianReal {Adj : X → X → Prop} {f : X → ℝ} {Δ : ℝ}
    (hf : ∀ ⦃x x' : X⦄, Adj x x' → |f x - f x'| ≤ Δ) {v : ℝ≥0} (hv : v ≠ 0)
    {α : ℝ} (hα : 0 < α) :
    IsMeasureRenyiDP Adj (fun x ↦ gaussianReal (f x) v) α (α * Δ ^ 2 / (2 * (v : ℝ))) := by
  intro x x' hAdj
  rw [renyiDiv_gaussianReal_same_var (f x) (f x') hv hα]
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have hsq : (f x - f x') ^ 2 ≤ Δ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf hAdj) 2
  exact ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hα.le) (by positivity))

end RenyiDP

end PrivacyNotions

/-! ### Supercritical Hellinger-to-Rényi conversion helpers -/

section SupercriticalHelpers

private lemma hellingerIntegral_le_of_renyiDiv_le {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α τ : ℝ} (hα : 1 < α) (hτ : 0 ≤ τ)
    (h : renyiDiv (ENNReal.ofReal α) P Q ≤ ENNReal.ofReal τ) :
    P ≪ Q ∧ hellingerIntegral α P Q ≤ ENNReal.ofReal (Real.exp ((α - 1) * τ)) := by
  have hlam : 0 < α - 1 := sub_pos.2 hα
  have hMGF : privacyLogMGF (α - 1) P Q ≤ ENNReal.ofReal ((α - 1) * τ) := by
    rw [privacyLogMGF_def, sub_add_cancel, ENNReal.ofReal_mul hlam.le]
    exact mul_le_mul_right h _
  have hH : hellingerIntegral α P Q ≤ ENNReal.ofReal (Real.exp ((α - 1) * τ)) := by
    simpa [sub_add_cancel] using
      (privacyLogMGF_le_ofReal_iff_hellingerIntegral_le hlam (mul_nonneg hlam.le hτ)).1 hMGF
  refine ⟨?_, hH⟩
  by_contra hnot
  rw [hellingerIntegral_of_one_lt_of_not_ac hα hnot] at hH
  exact absurd hH (not_le_of_gt ENNReal.ofReal_lt_top)

private lemma renyiDiv_ofReal_le_of_hellingerIntegral_le {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α M : ℝ} (hα : 1 < α) (hH : hellingerIntegral α P Q ≤ ENNReal.ofReal M) :
    renyiDiv (ENNReal.ofReal α) P Q ≤ ENNReal.ofReal ((1 / (α - 1)) * Real.log M) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal M := (one_le_hellingerIntegral hα).trans hH
  have hM_pos : 0 < M := by
    by_contra! hM_le; rw [ENNReal.ofReal_of_nonpos hM_le] at h1le; exact absurd h1le (by simp)
  rw [renyiDiv_ofReal hα₀ hα.ne' P Q]
  have hlog : ENNReal.log (hellingerIntegral α P Q) ≤ (Real.log M : EReal) := by
    simpa [ENNReal.log_ofReal_of_pos hM_pos] using ENNReal.log_monotone hH
  have hmul :
      (((α - 1)⁻¹ : ℝ) : EReal) * ENNReal.log (hellingerIntegral α P Q) ≤
        (((1 / (α - 1)) * Real.log M : ℝ) : EReal) :=
    (mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.2 (inv_pos.2 (sub_pos.2 hα)).le)).trans_eq
      (by rw [one_div, ← EReal.coe_mul])
  exact (EReal.toENNReal_le_toENNReal hmul).trans_eq (EReal.real_coe_toENNReal _)

end SupercriticalHelpers

/-! ### Optimal RDP-to-$(\varepsilon, \delta)$-DP conversion (Canonne–Kamath–Steinke, 2022) -/

section OptimalConversion

/-- Closed-form optimal $\delta(\varepsilon)$ conversion from $(\alpha, \tau)$-Rényi differential
privacy to $(\varepsilon, \delta)$-differential privacy (Canonne, Kamath, and Steinke, 2022):
$\delta_{\alpha, \tau}(\varepsilon) = \frac{e^{(\alpha - 1)(\tau - \varepsilon)}}{\alpha - 1}
\bigl(1 - \frac{1}{\alpha}\bigr)^\alpha$. -/
noncomputable def rdpToApproxDPDelta (α τ ε : ℝ) : ℝ :=
  Real.exp ((α - 1) * (τ - ε)) / (α - 1) * (1 - 1 / α) ^ α

lemma rdpToApproxDPDelta_def :
    rdpToApproxDPDelta = fun α τ ε ↦
      Real.exp ((α - 1) * (τ - ε)) / (α - 1) * (1 - 1 / α) ^ α := by rfl

@[simp, grind =]
lemma rdpToApproxDPDelta_apply (α τ ε : ℝ) :
    rdpToApproxDPDelta α τ ε =
      Real.exp ((α - 1) * (τ - ε)) / (α - 1) * (1 - 1 / α) ^ α := by rfl

/-- For every supercritical order $\alpha > 1$, `rdpToApproxDPDelta α τ ε` is strictly positive. -/
lemma rdpToApproxDPDelta_pos {α : ℝ} (hα : 1 < α) (τ ε : ℝ) :
    0 < rdpToApproxDPDelta α τ ε := by
  rw [rdpToApproxDPDelta_apply]
  have h1α : 0 < 1 - 1 / α := sub_pos.2 ((div_lt_one (zero_lt_one.trans hα)).2 hα)
  exact mul_pos (div_pos (Real.exp_pos _) (sub_pos.2 hα)) (Real.rpow_pos_of_pos h1α α)

/-- Closed-form optimal $\varepsilon(\delta)$ conversion from $(\alpha, \tau)$-Rényi differential
privacy to $(\varepsilon, \delta)$-differential privacy (Canonne, Kamath, and Steinke, 2022):
$\varepsilon_{\alpha, \tau}(\delta) = \frac{\alpha}{\alpha - 1} \log\bigl(1 - \frac{1}{\alpha}\bigr)
+ \tau - \frac{1}{\alpha - 1} \log((\alpha - 1)\delta)$. -/
noncomputable def rdpToApproxDPEps (α τ δ : ℝ) : ℝ :=
  α / (α - 1) * Real.log (1 - 1 / α) + τ - 1 / (α - 1) * Real.log ((α - 1) * δ)

lemma rdpToApproxDPEps_def :
    rdpToApproxDPEps = fun α τ δ ↦
      α / (α - 1) * Real.log (1 - 1 / α) + τ - 1 / (α - 1) * Real.log ((α - 1) * δ) := by rfl

@[simp, grind =]
lemma rdpToApproxDPEps_apply (α τ δ : ℝ) :
    rdpToApproxDPEps α τ δ =
      α / (α - 1) * Real.log (1 - 1 / α) + τ - 1 / (α - 1) * Real.log ((α - 1) * δ) := by rfl

/-- Exact algebraic inversion between `rdpToApproxDPDelta` and `rdpToApproxDPEps` for $\alpha > 1$
and $\delta > 0$. -/
theorem rdpToApproxDPDelta_rdpToApproxDPEps {α : ℝ} (hα : 1 < α) (τ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    rdpToApproxDPDelta α τ (rdpToApproxDPEps α τ δ) = δ := by
  rw [rdpToApproxDPDelta_apply, rdpToApproxDPEps_apply]
  have hα1 : 0 < α - 1 := sub_pos.2 hα
  have h1α : 0 < 1 - 1 / α := sub_pos.2 ((div_lt_one (zero_lt_one.trans hα)).2 hα)
  have hexp_arg :
      (α - 1) * (τ - (α / (α - 1) * Real.log (1 - 1 / α) + τ -
        1 / (α - 1) * Real.log ((α - 1) * δ))) =
        Real.log ((α - 1) * δ) - Real.log (1 - 1 / α) * α := by field_simp [hα1.ne']; ring
  rw [hexp_arg, Real.exp_sub, Real.exp_log (mul_pos hα1 hδ), ← Real.rpow_def_of_pos h1α]
  have hrpow_ne : (1 - 1 / α) ^ α ≠ 0 := (Real.rpow_pos_of_pos h1α α).ne'
  field_simp [hα1.ne', hrpow_ne]

/-- Dual threshold equivalence between `rdpToApproxDPDelta` and `rdpToApproxDPEps` for $\alpha > 1$
and $\delta > 0$. -/
theorem rdpToApproxDPDelta_le_iff_rdpToApproxDPEps_le {α : ℝ} (hα : 1 < α) (τ ε : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    rdpToApproxDPDelta α τ ε ≤ δ ↔ rdpToApproxDPEps α τ δ ≤ ε := by
  have hα1 : 0 < α - 1 := sub_pos.2 hα
  have h1α : 0 < 1 - 1 / α := sub_pos.2 ((div_lt_one (zero_lt_one.trans hα)).2 hα)
  have hrpow : 0 < (1 - 1 / α) ^ α := Real.rpow_pos_of_pos h1α α
  nth_rw 1 [← rdpToApproxDPDelta_rdpToApproxDPEps hα τ hδ]
  rw [rdpToApproxDPDelta_apply, rdpToApproxDPDelta_apply, mul_le_mul_iff_left₀ hrpow,
    div_le_div_iff_of_pos_right hα1, Real.exp_le_exp, mul_le_mul_iff_right₀ hα1,
    sub_le_sub_iff_left]

/-- **One-sided optimal Rényi-to-$(\varepsilon, \delta)$ event bound** (Canonne, Kamath, and
Steinke, 2022): for probability measures $P, Q$, $\alpha > 1$, $\tau \ge 0$, and $\varepsilon \in
\mathbb{R}$, if $D_\alpha(P \Vert Q) \le \tau$, then every measurable event $S$ satisfies
$P(S) \le e^\varepsilon Q(S) + \delta_{\alpha, \tau}(\varepsilon)$. -/
theorem measureReal_le_exp_mul_add_rdpToApproxDPDelta {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α τ : ℝ} (hα : 1 < α) (hτ : 0 ≤ τ) (ε : ℝ)
    (hdiv : renyiDiv (ENNReal.ofReal α) P Q ≤ ENNReal.ofReal τ)
    {S : Set Y} (hS : MeasurableSet S) :
    P.real S ≤ Real.exp ε * Q.real S + rdpToApproxDPDelta α τ ε := by
  obtain ⟨hPQ, hH⟩ := hellingerIntegral_le_of_renyiDiv_le hα hτ hdiv
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.2 hα
  rcases (measureReal_nonneg (μ := Q) (s := S)).eq_or_lt with hQ0 | hQ_pos
  · have hQS0 : Q S = 0 := by
      have h := congrArg ENNReal.ofReal hQ0.symm
      rwa [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top Q S), ENNReal.ofReal_zero] at h
    have hPS0 : P.real S = 0 := by simp [Measure.real_def, hPQ hQS0]
    rw [hPS0, ← hQ0, mul_zero, zero_add]
    exact (rdpToApproxDPDelta_pos hα τ ε).le
  have hconc : (P S) ^ α ≤ (Q S) ^ (α - 1) * ENNReal.ofReal (Real.exp ((α - 1) * τ)) :=
    (measure_rpow_le_measure_rpow_mul_hellingerIntegral hα hPQ hS).trans
      (mul_le_mul_of_nonneg_left hH zero_le)
  have hreal_pow : P.real S ^ α ≤ Q.real S ^ (α - 1) * Real.exp ((α - 1) * τ) := by
    have hPS_eq : P S = ENNReal.ofReal (P.real S) :=
      (ENNReal.ofReal_toReal (measure_ne_top P S)).symm
    have hQS_eq : Q S = ENNReal.ofReal (Q.real S) :=
      (ENNReal.ofReal_toReal (measure_ne_top Q S)).symm
    rw [hPS_eq, hQS_eq, ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg hα₀.le,
      ENNReal.ofReal_rpow_of_pos hQ_pos,
      ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hQ_pos _).le] at hconc
    exact (ENNReal.ofReal_le_ofReal_iff (mul_pos (Real.rpow_pos_of_pos hQ_pos _)
      (Real.exp_pos _)).le).1 hconc
  have hP_le : P.real S ≤ Real.exp ((α - 1) * τ / α) * Q.real S ^ ((α - 1) / α) := by
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg measureReal_nonneg α) hreal_pow
      (one_div_nonneg.2 hα₀.le)
    rw [← Real.rpow_mul measureReal_nonneg, mul_one_div_cancel hα₀.ne', Real.rpow_one,
      Real.mul_rpow (Real.rpow_nonneg hQ_pos.le _) (Real.exp_pos _).le,
      ← Real.rpow_mul hQ_pos.le, ← Real.exp_mul] at hr
    simpa [div_eq_mul_inv, mul_comm] using hr
  let w₁ : ℝ := 1 / α
  let w₂ : ℝ := 1 - 1 / α
  have hw₁ : 0 < w₁ := one_div_pos.2 hα₀
  have hw₂ : 0 < w₂ := sub_pos.2 ((div_lt_one hα₀).2 hα)
  have hw₂_eq : w₂ = (α - 1) / α := by
    dsimp [w₂]; field_simp [hα₀.ne']
  let X₁ : ℝ := Real.exp ((α - 1) * (τ - ε)) * w₂ ^ (α - 1)
  let X₂ : ℝ := w₂⁻¹ * Real.exp ε * Q.real S
  have hX₁ : 0 < X₁ := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hw₂ _)
  have hX₂ : 0 < X₂ := mul_pos (mul_pos (inv_pos.2 hw₂) (Real.exp_pos _)) hQ_pos
  have hgm_eq : X₁ ^ w₁ * X₂ ^ w₂ = Real.exp ((α - 1) * τ / α) * Q.real S ^ ((α - 1) / α) := by
    dsimp [X₁, X₂]
    rw [Real.mul_rpow (Real.exp_pos _).le (Real.rpow_pos_of_pos hw₂ _).le,
      Real.mul_rpow (mul_pos (inv_pos.2 hw₂) (Real.exp_pos _)).le hQ_pos.le,
      Real.mul_rpow (inv_pos.2 hw₂).le (Real.exp_pos _).le,
      ← Real.exp_mul, ← Real.exp_mul, ← Real.rpow_mul hw₂.le]
    have hw_exp : (α - 1) * w₁ = w₂ := by rw [hw₂_eq]; dsimp [w₁]; ring
    have hw_cancel : w₂ ^ w₂ * (w₂⁻¹) ^ w₂ = 1 := by
      rw [← Real.mul_rpow hw₂.le (inv_pos.2 hw₂).le, mul_inv_cancel₀ hw₂.ne', Real.one_rpow]
    have hexp_sum : (α - 1) * (τ - ε) * w₁ + ε * w₂ = (α - 1) * τ / α := by
      rw [hw₂_eq]; dsimp [w₁]; field_simp [hα₀.ne']; ring
    calc (Real.exp ((α - 1) * (τ - ε) * w₁) * w₂ ^ ((α - 1) * w₁)) *
          ((w₂⁻¹) ^ w₂ * Real.exp (ε * w₂) * Q.real S ^ w₂)
        = (Real.exp ((α - 1) * (τ - ε) * w₁) * Real.exp (ε * w₂)) *
            (w₂ ^ w₂ * (w₂⁻¹) ^ w₂) * Q.real S ^ w₂ := by rw [hw_exp]; ring
      _ = Real.exp ((α - 1) * τ / α) * Q.real S ^ ((α - 1) / α) := by
          rw [← Real.exp_add, hexp_sum, hw_cancel, mul_one, ← hw₂_eq]
  have ham := Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le hX₁.le hX₂.le
    (add_sub_cancel _ _)
  have ham_rhs : w₁ * X₁ + w₂ * X₂ = Real.exp ε * Q.real S + rdpToApproxDPDelta α τ ε := by
    have hw₂X₂ : w₂ * X₂ = Real.exp ε * Q.real S := by
      dsimp [X₂]; rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hw₂.ne', one_mul]
    have hw₁X₁ : w₁ * X₁ = rdpToApproxDPDelta α τ ε := by
      dsimp [X₁]; rw [rdpToApproxDPDelta_apply]
      have hw_pow : w₂ ^ α = w₂ * w₂ ^ (α - 1) := by
        conv_lhs => rw [show α = 1 + (α - 1) by ring]
        rw [Real.rpow_add hw₂, Real.rpow_one]
      have hw_div : w₁ = w₂ / (α - 1) := by
        rw [hw₂_eq]; dsimp [w₁]; field_simp [hα₀.ne', hα1.ne']
      rw [hw_pow, hw_div]; ring
    rw [hw₁X₁, hw₂X₂, add_comm]
  exact hP_le.trans (hgm_eq ▸ ham.trans_eq ham_rhs)

/-- **Two-sided optimal Rényi-to-$(\varepsilon, \delta)$ indistinguishability**: for probability
measures $P, Q$, $\alpha > 1$, $\tau \ge 0$, and $\varepsilon \in \mathbb{R}$, two-sided Rényi
bounds $D_\alpha(P \Vert Q) \le \tau$ and $D_\alpha(Q \Vert P) \le \tau$ imply
$P \approx_{\varepsilon,\, \delta_{\alpha, \tau}(\varepsilon)} Q$. -/
private theorem isApproxIndistinguishable_of_renyiDiv_le {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α τ : ℝ} (hα : 1 < α) (hτ : 0 ≤ τ) (ε : ℝ)
    (hPQ : renyiDiv (ENNReal.ofReal α) P Q ≤ ENNReal.ofReal τ)
    (hQP : renyiDiv (ENNReal.ofReal α) Q P ≤ ENNReal.ofReal τ) :
    IsApproxIndistinguishable ε (rdpToApproxDPDelta α τ ε) P Q := by
  rw [isApproxIndistinguishable_iff_forall]; intro S hS; rw [approxIndistinguishableReal_iff]
  exact ⟨measureReal_le_exp_mul_add_rdpToApproxDPDelta hα hτ ε hPQ hS,
    measureReal_le_exp_mul_add_rdpToApproxDPDelta hα hτ ε hQP hS⟩

/-- Under a symmetric adjacency relation, any $(\alpha, \tau)$-Rényi differentially private
probability-measure mechanism ($\alpha > 1$, $\tau \ge 0$) satisfies
$(\varepsilon, \delta_{\alpha, \tau}(\varepsilon))$-differential privacy. -/
theorem IsMeasureRenyiDP.isMeasureApproxDP {X Y : Type*} [MeasurableSpace Y]
    {Adj : X → X → Prop} (hSymm : Std.Symm Adj)
    {M : X → Measure Y} [∀ x, IsProbabilityMeasure (M x)]
    {α τ : ℝ} (hα : 1 < α) (hτ : 0 ≤ τ)
    (hRDP : IsMeasureRenyiDP Adj M α τ) (ε : ℝ) :
    IsMeasureApproxDP Adj M ε (rdpToApproxDPDelta α τ ε) :=
  fun _ _ hAdj ↦ isApproxIndistinguishable_of_renyiDiv_le hα hτ ε (hRDP hAdj)
    (hRDP (hSymm.symm _ _ hAdj))

/-- **Infimum Rényi-to-$(\varepsilon, \delta)$ conversion across supercritical orders**: if a
probability-measure mechanism satisfies $(\alpha, \tau(\alpha))$-Rényi DP for every order $\alpha$
in a nonempty set $A \subseteq (1, \infty)$ with $\tau(\alpha) \ge 0$ under a symmetric adjacency
relation, then it is $\bigl(\varepsilon, \inf_{\alpha \in A} \delta_{\alpha, \tau(\alpha)}
(\varepsilon)\bigr)$-differentially private. -/
theorem IsMeasureRenyiDP.isMeasureApproxDP_sInf {X Y : Type*} [MeasurableSpace Y]
    {Adj : X → X → Prop} (hSymm : Std.Symm Adj)
    {M : X → Measure Y} [∀ x, IsProbabilityMeasure (M x)]
    {A : Set ℝ} (hAne : A.Nonempty) (hA : ∀ α ∈ A, 1 < α)
    {τ : ℝ → ℝ} (hτ : ∀ α ∈ A, 0 ≤ τ α)
    (hRDP : ∀ α ∈ A, IsMeasureRenyiDP Adj M α (τ α)) (ε : ℝ) :
    IsMeasureApproxDP Adj M ε (sInf ((fun α ↦ rdpToApproxDPDelta α (τ α) ε) '' A)) := by
  rw [isMeasureApproxDP_iff_forall_measurableSet hSymm]
  intro x x' hAdj S hS
  have hsub : (M x).real S - Real.exp ε * (M x').real S ≤
      sInf ((fun α ↦ rdpToApproxDPDelta α (τ α) ε) '' A) := by
    refine le_csInf (hAne.image _) ?_
    rintro _ ⟨α, hαA, rfl⟩
    linarith [measureReal_le_exp_mul_add_rdpToApproxDPDelta (hA α hαA) (hτ α hαA) ε
      (hRDP α hαA hAdj) hS]
  linarith

end OptimalConversion

/-! ### Poisson-subsampled Rényi divergence amplification (Zhu–Wang, 2019) and KL subsampling -/

section SubsamplingAmplification

/-- Upper bound for the subsampled order-$\alpha$ Rényi divergence of $(1 - \gamma) Q + \gamma P$
versus $Q$ and of $Q$ versus $(1 - \gamma) Q + \gamma P$ at integer order $\alpha \ge 2$ in terms
of two-sided integer-order Rényi bounds $\tau(\ell)$ for $2 \le \ell \le \alpha$ (Zhu and Wang,
2019). -/
noncomputable def subsampledRenyiUpper (γ : ℝ) (α : ℕ) (τ : ℕ → ℝ) : ℝ :=
  (1 / ((α : ℝ) - 1)) * Real.log ((1 - γ) ^ (α - 1) * ((α : ℝ) * γ - γ + 1) +
    (Nat.choose α 2 : ℝ) * γ ^ 2 * (1 - γ) ^ (α - 2) * Real.exp (τ 2) +
    3 * ∑ ℓ ∈ Finset.Icc 3 α,
      (Nat.choose α ℓ : ℝ) * (1 - γ) ^ (α - ℓ) * γ ^ ℓ * Real.exp (((ℓ : ℝ) - 1) * τ ℓ))

lemma subsampledRenyiUpper_def :
    subsampledRenyiUpper = fun (γ : ℝ) (α : ℕ) (τ : ℕ → ℝ) ↦ (1 / ((α : ℝ) - 1)) * Real.log (
        (1 - γ) ^ (α - 1) * ((α : ℝ) * γ - γ + 1) +
        (Nat.choose α 2 : ℝ) * γ ^ 2 * (1 - γ) ^ (α - 2) * Real.exp (τ 2) +
        3 * ∑ ℓ ∈ Finset.Icc 3 α, (Nat.choose α ℓ : ℝ) * (1 - γ) ^ (α - ℓ) * γ ^ ℓ *
            Real.exp (((ℓ : ℝ) - 1) * τ ℓ)) := by rfl

@[simp, grind =]
lemma subsampledRenyiUpper_apply (γ : ℝ) (α : ℕ) (τ : ℕ → ℝ) :
    subsampledRenyiUpper γ α τ =
      (1 / ((α : ℝ) - 1)) * Real.log ((1 - γ) ^ (α - 1) * ((α : ℝ) * γ - γ + 1) +
        (Nat.choose α 2 : ℝ) * γ ^ 2 * (1 - γ) ^ (α - 2) * Real.exp (τ 2) +
        3 * ∑ ℓ ∈ Finset.Icc 3 α, (Nat.choose α ℓ : ℝ) * (1 - γ) ^ (α - ℓ) * γ ^ ℓ *
            Real.exp (((ℓ : ℝ) - 1) * τ ℓ)) := by rfl

private noncomputable def subsampledMomentUpper (γ : ℝ) (α : ℕ) (τ : ℕ → ℝ) : ℝ :=
  (1 - γ) ^ (α - 1) * ((α : ℝ) * γ - γ + 1) +
  (Nat.choose α 2 : ℝ) * γ ^ 2 * (1 - γ) ^ (α - 2) * Real.exp (τ 2) +
  3 * ∑ ℓ ∈ Finset.Icc 3 α,
    (Nat.choose α ℓ : ℝ) * (1 - γ) ^ (α - ℓ) * γ ^ ℓ * Real.exp (((ℓ : ℝ) - 1) * τ ℓ)

private def binomWeight (γ : ℝ) (α ℓ : ℕ) : ℝ := (Nat.choose α ℓ : ℝ) * (1 - γ) ^ (α - ℓ) * γ ^ ℓ

private lemma binomWeight_nonneg {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (α ℓ : ℕ) :
    0 ≤ binomWeight γ α ℓ :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.2 hγ₁) _)) (pow_nonneg hγ₀ _)

private lemma subsampledMomentUpper_zero {α : ℕ} (hα : 2 ≤ α) (τ : ℕ → ℝ) :
    subsampledMomentUpper 0 α τ = 1 := by
  have hsum : ∑ ℓ ∈ Finset.Icc 3 α,
      (Nat.choose α ℓ : ℝ) * (1 - (0 : ℝ)) ^ (α - ℓ) * (0 : ℝ) ^ ℓ *
        Real.exp (((ℓ : ℝ) - 1) * τ ℓ) = 0 :=
    Finset.sum_eq_zero fun ℓ hℓ ↦ by
      simp [zero_pow (show ℓ ≠ 0 by rw [Finset.mem_Icc] at hℓ; omega)]
  dsimp [subsampledMomentUpper]; rw [hsum]; have _ := hα; ring

private lemma exp_le_subsampledMomentUpper_one {α : ℕ} (hα : 2 ≤ α) (τ : ℕ → ℝ) :
    Real.exp (((α : ℝ) - 1) * τ α) ≤ subsampledMomentUpper 1 α τ := by
  dsimp [subsampledMomentUpper]
  rw [sub_self, zero_pow (by omega : α - 1 ≠ 0), zero_mul, zero_add]
  rcases eq_or_lt_of_le hα with rfl | hα3
  · norm_num
  · rw [zero_pow (by omega : α - 2 ≠ 0), mul_zero, zero_mul, zero_add]
    have hmem : α ∈ Finset.Icc 3 α := Finset.mem_Icc.2 ⟨hα3, le_rfl⟩
    have hterm : Real.exp (((α : ℝ) - 1) * τ α) ≤ ∑ ℓ ∈ Finset.Icc 3 α,
        (Nat.choose α ℓ : ℝ) * (0 : ℝ) ^ (α - ℓ) * (1 : ℝ) ^ ℓ * Real.exp (((ℓ : ℝ) - 1) * τ ℓ) :=
      (by simp : Real.exp (((α : ℝ) - 1) * τ α) = _).trans_le
        (Finset.single_le_sum (fun _ _ ↦ by positivity) hmem)
    linarith [Real.exp_pos (((α : ℝ) - 1) * τ α)]

private lemma subsampled_quad_le {p q γ : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    (q - p) ^ 2 / ((1 - γ) * q + γ * p) ≤
      (1 - γ) * ((q - p) ^ 2 / q) + γ * ((q - p) ^ 2 / p) := by
  have hm : 0 < (1 - γ) * q + γ * p := by
    rcases hγ₀.eq_or_lt with rfl | hγ_pos
    · simpa using hq
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hγ₁) hq.le) (mul_pos hγ_pos hp)
  have hinv : 1 / ((1 - γ) * q + γ * p) ≤ (1 - γ) / q + γ / p := by
    rw [div_add_div _ _ hq.ne' hp.ne', div_le_div_iff₀ hm (mul_pos hq hp)]
    nlinarith [sq_nonneg (p - q), mul_nonneg hγ₀ (sub_nonneg.2 hγ₁)]
  have hmul := mul_le_mul_of_nonneg_left hinv (sq_nonneg (q - p))
  rwa [mul_one_div, show (q - p) ^ 2 * ((1 - γ) / q + γ / p) =
    (1 - γ) * ((q - p) ^ 2 / q) + γ * ((q - p) ^ 2 / p) by ring] at hmul

private lemma subsampled_higher_moment_le {p q γ : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ((1 - γ) * q + γ * p) * |1 + (q - p) / ((1 - γ) * q + γ * p)| ^ ℓ ≤
      2 * (q ^ ℓ / p ^ (ℓ - 1)) + p ^ ℓ / q ^ (ℓ - 1) := by
  set m : ℝ := (1 - γ) * q + γ * p
  have hm_pos : 0 < m := by
    rcases hγ₀.eq_or_lt with rfl | hγ_pos
    · dsimp [m]; linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hγ₁) hq.le) (mul_pos hγ_pos hp)
  set X : ℝ := 1 + (q - p) / m
  have hℓ_split : ℓ = (ℓ - 1) + 1 := by omega
  rcases le_or_gt p q with hpq | hqp
  · have hpm : p ≤ m := by dsimp [m]; nlinarith [sub_nonneg.2 hγ₁]
    have hX_nn : 0 ≤ X := add_nonneg zero_le_one (div_nonneg (sub_nonneg.2 hpq) hm_pos.le)
    have hX_le : X ≤ q / p := by
      have hdiv := div_le_div_of_nonneg_left (sub_nonneg.2 hpq) hp hpm
      have hid : 1 + (q - p) / p = q / p := by field_simp [hp.ne']; ring
      dsimp [X]; linarith
    have hmX_le : m * X ≤ 2 * q := by
      have hid : m * X = (2 - γ) * q - (1 - γ) * p := by
        dsimp [X]; field_simp [hm_pos.ne']; dsimp [m]; ring
      rw [hid]; nlinarith [sub_nonneg.2 hγ₁]
    have hpow : |X| ^ ℓ = X * X ^ (ℓ - 1) := by
      rw [abs_of_nonneg hX_nn]; conv_lhs => rw [hℓ_split]
      rw [pow_succ, mul_comm]
    calc m * |X| ^ ℓ = (m * X) * X ^ (ℓ - 1) := by rw [hpow, mul_assoc]
      _ ≤ (2 * q) * (q / p) ^ (ℓ - 1) :=
          mul_le_mul hmX_le (pow_le_pow_left₀ hX_nn hX_le _) (pow_nonneg hX_nn _) (by positivity)
      _ = 2 * (q ^ ℓ / p ^ (ℓ - 1)) := by
          rw [div_pow, mul_assoc, mul_div_assoc']; congr 2
          conv_rhs => rw [hℓ_split]
          rw [pow_succ, mul_comm]
      _ ≤ 2 * (q ^ ℓ / p ^ (ℓ - 1)) + p ^ ℓ / q ^ (ℓ - 1) := le_add_of_nonneg_right (by positivity)
  · rcases le_or_gt 0 X with hX0 | hX_neg
    · have hX_le1 : |X| ≤ 1 := by
        rw [abs_of_nonneg hX0]; dsimp [X]
        linarith [div_neg_of_neg_of_pos (sub_neg.2 hqp) hm_pos]
      have hm_le_p : m ≤ p := by dsimp [m]; nlinarith
      have hp_le : p ≤ p ^ ℓ / q ^ (ℓ - 1) := by
        calc p = p * 1 := (mul_one p).symm
          _ ≤ p * (p / q) ^ (ℓ - 1) :=
              mul_le_mul_of_nonneg_left (one_le_pow₀ ((one_le_div hq).2 hqp.le)) hp.le
          _ = p ^ ℓ / q ^ (ℓ - 1) := by
              rw [div_pow, mul_div_assoc']; congr 1
              conv_rhs => rw [hℓ_split]
              rw [pow_succ, mul_comm]
      calc m * |X| ^ ℓ ≤ m * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg X) hX_le1) hm_pos.le
        _ ≤ p ^ ℓ / q ^ (ℓ - 1) := by linarith
        _ ≤ 2 * (q ^ ℓ / p ^ (ℓ - 1)) + p ^ ℓ / q ^ (ℓ - 1) := le_add_of_nonneg_left (by positivity)
    · have hqm : q ≤ m := by dsimp [m]; nlinarith
      have habs_le : |X| ≤ p / m := by
        rw [abs_of_neg hX_neg, show -X = (p - q) / m - 1 by dsimp [X]; ring]
        linarith [div_le_div_of_nonneg_right (by linarith : p - q ≤ p) hm_pos.le]
      calc m * |X| ^ ℓ ≤ m * (p / m) ^ ℓ :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg X) habs_le _) hm_pos.le
        _ = p ^ ℓ / m ^ (ℓ - 1) := by
            rw [div_pow, show m ^ ℓ = m * m ^ (ℓ - 1) by
              conv_lhs => rw [hℓ_split]
              rw [pow_succ, mul_comm]]
            field_simp [hm_pos.ne']
        _ ≤ p ^ ℓ / q ^ (ℓ - 1) := div_le_div_of_nonneg_left (by positivity) (pow_pos hq _)
              (pow_le_pow_left₀ hq.le hqm _)
        _ ≤ 2 * (q ^ ℓ / p ^ (ℓ - 1)) + p ^ ℓ / q ^ (ℓ - 1) := le_add_of_nonneg_left (by positivity)

private lemma integrable_finset_sum_and_eq {Y ι : Type*} [MeasurableSpace Y]
    {ρ : Measure Y} (s : Finset ι) {f : ι → Y → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ρ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) ρ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂ρ = ∑ i ∈ s, ∫ x, f i x ∂ρ := by classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hInt_s, hEq_s⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hInt_a : Integrable (f a) ρ := hf a (Finset.mem_insert_self a s)
    simp only [Finset.sum_insert ha]
    exact ⟨hInt_a.add hInt_s, by rw [integral_add hInt_a hInt_s, hEq_s]⟩

private lemma hellingerIntegral_nat_eq_lintegral_rnDeriv {Y : Type*} [MeasurableSpace Y]
    {μ ν ρ : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (hμν : μ ≪ ν) (hνρ : ν ≪ ρ) (hν_pos : ∀ᵐ x ∂ρ, 0 < (ν.rnDeriv ρ x).toReal)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    hellingerIntegral (ℓ : ℝ) μ ν =
      ∫⁻ x, ENNReal.ofReal ((μ.rnDeriv ρ x).toReal ^ ℓ / (ν.rnDeriv ρ x).toReal ^ (ℓ - 1)) ∂ρ := by
  have hℓ1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 1 < ℓ by omega)
  have hchain : μ.rnDeriv ρ =ᵐ[ρ] fun x ↦ μ.rnDeriv ν x * ν.rnDeriv ρ x := by
    have hwd := Measure.rnDeriv_withDensity_left_of_absolutelyContinuous hνρ
      (Measure.measurable_rnDeriv μ ν).aemeasurable
    rwa [Measure.withDensity_rnDeriv_eq μ ν hμν] at hwd
  rw [hellingerIntegral_of_one_lt_of_ac hℓ1 hμν,
    ← lintegral_rnDeriv_mul hνρ ((Measure.measurable_rnDeriv μ ν).pow_const (ℓ : ℝ)).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hchain, hν_pos, Measure.rnDeriv_ne_top μ ρ,
    Measure.rnDeriv_ne_top ν ρ] with x hx_ch hx_pos hx_μtop hx_νtop
  have hx_ν0 : ν.rnDeriv ρ x ≠ 0 := fun h0 ↦ by simp [h0] at hx_pos
  have hx_μνtop : μ.rnDeriv ν x ≠ ∞ := fun htop ↦
    hx_μtop (by rw [hx_ch, htop, ENNReal.top_mul hx_ν0])
  have hμx : (μ.rnDeriv ρ x).toReal = (μ.rnDeriv ν x).toReal * (ν.rnDeriv ρ x).toReal := by
    rw [hx_ch, ENNReal.toReal_mul]
  have hlhs : ν.rnDeriv ρ x * μ.rnDeriv ν x ^ (ℓ : ℝ) =
      ENNReal.ofReal ((ν.rnDeriv ρ x).toReal * (μ.rnDeriv ν x).toReal ^ ℓ) := by
    rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_toReal hx_νtop, ← ENNReal.ofReal_toReal hx_μνtop,
      ← ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul hx_pos.le,
      ENNReal.toReal_ofReal hx_pos.le, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  rw [hlhs, hμx]; congr 1
  rw [mul_pow, show (ν.rnDeriv ρ x).toReal ^ ℓ =
      (ν.rnDeriv ρ x).toReal * (ν.rnDeriv ρ x).toReal ^ (ℓ - 1) by
    conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega]
    rw [pow_succ, mul_comm]]
  have hv_pow_ne : (ν.rnDeriv ρ x).toReal ^ (ℓ - 1) ≠ 0 := pow_ne_zero _ hx_pos.ne'
  field_simp [hx_pos.ne', hv_pow_ne]

private lemma integrable_and_integral_le_of_hellingerIntegral_nat_le {Y : Type*}
    [MeasurableSpace Y] {μ ν ρ : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (hμν : μ ≪ ν) (hνρ : ν ≪ ρ) (hν_pos : ∀ᵐ x ∂ρ, 0 < (ν.rnDeriv ρ x).toReal)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {B : ℝ} (hB : 0 ≤ B)
    (hH : hellingerIntegral (ℓ : ℝ) μ ν ≤ ENNReal.ofReal B) :
    Integrable (fun x ↦ (μ.rnDeriv ρ x).toReal ^ ℓ / (ν.rnDeriv ρ x).toReal ^ (ℓ - 1)) ρ ∧
      ∫ x, (μ.rnDeriv ρ x).toReal ^ ℓ / (ν.rnDeriv ρ x).toReal ^ (ℓ - 1) ∂ρ ≤ B := by
  let f : Y → ℝ := fun x ↦ (μ.rnDeriv ρ x).toReal ^ ℓ / (ν.rnDeriv ρ x).toReal ^ (ℓ - 1)
  have hf_meas : Measurable f := ((Measure.measurable_rnDeriv μ ρ).ennreal_toReal.pow_const ℓ).div
      ((Measure.measurable_rnDeriv ν ρ).ennreal_toReal.pow_const (ℓ - 1))
  have hf_nn : ∀ x, 0 ≤ f x := fun _ ↦
    div_nonneg (pow_nonneg ENNReal.toReal_nonneg _) (pow_nonneg ENNReal.toReal_nonneg _)
  have hlint : ∫⁻ x, ENNReal.ofReal (f x) ∂ρ ≤ ENNReal.ofReal B := by
    rwa [← hellingerIntegral_nat_eq_lintegral_rnDeriv hμν hνρ hν_pos hℓ]
  have hInt : Integrable f ρ := ⟨hf_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf_nn)).2
        (hlint.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hInt, (ENNReal.ofReal_le_ofReal_iff hB).1 ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall hf_nn)]

private lemma ae_rnDeriv_ne_zero_of_ac {Y : Type*} [MeasurableSpace Y]
    {μ ν ρ : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (hμρ : μ ≪ ρ) (hνμ : ν ≪ μ) (hρ : ∀ ⦃s : Set Y⦄, μ s = 0 → ν s = 0 → ρ s = 0) :
    ∀ᵐ x ∂ρ, 0 < (μ.rnDeriv ρ x).toReal := by
  have hne0 : ∀ᵐ x ∂ρ, μ.rnDeriv ρ x ≠ 0 := by
    rw [ae_iff]
    have hm : MeasurableSet {x | ¬ μ.rnDeriv ρ x ≠ 0} := by
      simpa [Classical.not_not] using
        measurableSet_eq_fun (Measure.measurable_rnDeriv μ ρ) measurable_const
    have hμ0 : μ {x | ¬ μ.rnDeriv ρ x ≠ 0} = 0 := by
      rw [← Measure.setLIntegral_rnDeriv hμρ,
        setLIntegral_congr_fun hm fun _ hx ↦ Classical.not_not.1 hx]; simp
    exact hρ hμ0 (hνμ hμ0)
  filter_upwards [hne0, Measure.rnDeriv_ne_top μ ρ] with _ h0 ht using ENNReal.toReal_pos h0 ht

private lemma integral_toReal_rnDeriv_prob {Y : Type*} [MeasurableSpace Y]
    {μ ρ : Measure Y} [IsProbabilityMeasure μ] [IsFiniteMeasure ρ] (hμρ : μ ≪ ρ) :
    Integrable (fun x ↦ (μ.rnDeriv ρ x).toReal) ρ ∧ ∫ x, (μ.rnDeriv ρ x).toReal ∂ρ = 1 := by
  have hInt : Integrable (fun x ↦ (μ.rnDeriv ρ x).toReal) ρ := Measure.integrable_toReal_rnDeriv
  have hnn : 0 ≤ᵐ[ρ] fun x ↦ (μ.rnDeriv ρ x).toReal :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg
  have hofReal := ofReal_integral_eq_lintegral_ofReal hInt hnn
  rw [lintegral_congr_ae ((Measure.rnDeriv_ne_top μ ρ).mono fun _ hx ↦ ENNReal.ofReal_toReal hx),
    Measure.lintegral_rnDeriv hμρ, measure_univ] at hofReal
  refine ⟨hInt, ?_⟩
  simpa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)] using
    congrArg ENNReal.toReal hofReal

private lemma binomial_moment_sum_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {α : ℕ} (hα : 2 ≤ α) {τ : ℕ → ℝ} {g : ℕ → ℝ}
    (h01 : g 0 + g 1 = (1 - γ) ^ (α - 1) * ((α : ℝ) * γ - γ + 1))
    (h2 : g 2 ≤ binomWeight γ α 2 * Real.exp (τ 2))
    (h3 : ∀ ℓ ∈ Finset.Icc 3 α, g ℓ ≤ binomWeight γ α ℓ * (3 * Real.exp (((ℓ : ℝ) - 1) * τ ℓ))) :
    ∑ ℓ ∈ Finset.range (α + 1), g ℓ ≤ subsampledMomentUpper γ α τ := by
  have hsplit : Finset.range (α + 1) = Finset.range 3 ∪ Finset.Icc 3 α := by ext ℓ; simp; omega
  have hdisj : Disjoint (Finset.range 3) (Finset.Icc 3 α) := by
    rw [Finset.disjoint_left]; simp; omega
  rw [hsplit, Finset.sum_union hdisj]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h2' : g 2 ≤ (Nat.choose α 2 : ℝ) * γ ^ 2 * (1 - γ) ^ (α - 2) * Real.exp (τ 2) :=
    h2.trans_eq (by dsimp [binomWeight]; ring)
  have h3' : ∑ ℓ ∈ Finset.Icc 3 α, g ℓ ≤ 3 * ∑ ℓ ∈ Finset.Icc 3 α,
      (Nat.choose α ℓ : ℝ) * (1 - γ) ^ (α - ℓ) * γ ^ ℓ * Real.exp (((ℓ : ℝ) - 1) * τ ℓ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun ℓ hℓ ↦ (h3 ℓ hℓ).trans_eq (by dsimp [binomWeight]; ring)
  have _ := binomWeight_nonneg hγ₀ hγ₁ α 2
  dsimp [subsampledMomentUpper]; linarith

private lemma integrable_quad_ratio {Y : Type*} [MeasurableSpace Y] {ρ : Measure Y}
    {u v : Y → ℝ} (hu : Integrable u ρ) (hv : Integrable v ρ)
    (huv2 : Integrable (fun x ↦ u x ^ 2 / v x) ρ) (hv_pos : ∀ᵐ x ∂ρ, 0 < v x) :
    Integrable (fun x ↦ (v x - u x) ^ 2 / v x) ρ ∧
      ∫ x, (v x - u x) ^ 2 / v x ∂ρ =
        (∫ x, u x ^ 2 / v x ∂ρ) - 2 * (∫ x, u x ∂ρ) + ∫ x, v x ∂ρ := by
  have hae : (fun x ↦ (u x ^ 2 / v x - 2 * u x) + v x) =ᵐ[ρ]
      fun x ↦ (v x - u x) ^ 2 / v x := by
    filter_upwards [hv_pos] with x hvx; field_simp [hvx.ne']; ring
  have hsub_int : Integrable (fun x ↦ u x ^ 2 / v x - 2 * u x) ρ :=
    (huv2.sub (hu.const_mul 2)).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hdom_int : Integrable (fun x ↦ (u x ^ 2 / v x - 2 * u x) + v x) ρ :=
    (hsub_int.add hv).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine ⟨hdom_int.congr hae, ?_⟩
  rw [integral_congr_ae hae.symm, integral_add hsub_int hv,
    integral_sub huv2 (hu.const_mul 2), integral_const_mul]

private lemma subsampled_forward_integral_le {Y : Type*} [MeasurableSpace Y] {ρ : Measure Y}
    {p q m : Y → ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {α : ℕ} (hα : 2 ≤ α) {τ : ℕ → ℝ}
    (hp_int : Integrable p ρ) (hp_one : ∫ x, p x ∂ρ = 1)
    (hq_int : Integrable q ρ) (hq_one : ∫ x, q x ∂ρ = 1)
    (hq_pos : ∀ᵐ x ∂ρ, 0 < q x) (hm_ae : ∀ᵐ x ∂ρ, m x = (1 - γ) * q x + γ * p x)
    (hm_nn : ∀ x, 0 ≤ m x ^ α / q x ^ (α - 1))
    (hpq : ∀ ℓ ∈ Finset.Icc 2 α, Integrable (fun x ↦ p x ^ ℓ / q x ^ (ℓ - 1)) ρ ∧
      ∫ x, p x ^ ℓ / q x ^ (ℓ - 1) ∂ρ ≤ Real.exp (((ℓ : ℝ) - 1) * τ ℓ)) :
    ∫⁻ x, ENNReal.ofReal (m x ^ α / q x ^ (α - 1)) ∂ρ ≤
      ENNReal.ofReal (subsampledMomentUpper γ α τ) := by
  let term : ℕ → Y → ℝ := fun ℓ x ↦ if ℓ = 0 then (1 - γ) ^ α * q x
    else if ℓ = 1 then (α : ℝ) * γ * (1 - γ) ^ (α - 1) * p x
    else binomWeight γ α ℓ * (p x ^ ℓ / q x ^ (ℓ - 1))
  have h_ae : (fun x ↦ m x ^ α / q x ^ (α - 1)) =ᵐ[ρ]
      fun x ↦ ∑ ℓ ∈ Finset.range (α + 1), term ℓ x := by
    filter_upwards [hm_ae, hq_pos] with x hmx hqx
    rw [hmx, show (1 - γ) * q x + γ * p x = γ * p x + (1 - γ) * q x by ring,
      add_pow, Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓ_le : ℓ ≤ α := Nat.lt_succ_iff.1 (Finset.mem_range.1 hℓ)
    rcases eq_or_ne ℓ 0 with rfl | hℓ0
    · simp only [term, ↓reduceIte, pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right,
        Nat.cast_one, mul_one, mul_pow]
      rw [show q x ^ α = q x * q x ^ (α - 1) by
        conv_lhs => rw [show α = (α - 1) + 1 by omega]
        rw [pow_succ, mul_comm]]
      have hq_ne : q x ^ (α - 1) ≠ 0 := pow_ne_zero _ hqx.ne'
      field_simp [hq_ne]
    rcases eq_or_ne ℓ 1 with rfl | hℓ1
    · simp only [term, Nat.one_ne_zero, ↓reduceIte, pow_one, Nat.choose_one_right, mul_pow]
      have hq_ne : q x ^ (α - 1) ≠ 0 := pow_ne_zero _ hqx.ne'
      field_simp [hq_ne]
    · simp only [term, binomWeight, hℓ0, hℓ1, ↓reduceIte, mul_pow]
      rw [show q x ^ (α - 1) = q x ^ (α - ℓ) * q x ^ (ℓ - 1) by rw [← pow_add]; congr 1; omega]
      have hq1_ne : q x ^ (α - ℓ) ≠ 0 := pow_ne_zero _ hqx.ne'
      have hq2_ne : q x ^ (ℓ - 1) ≠ 0 := pow_ne_zero _ hqx.ne'
      field_simp [hq1_ne, hq2_ne]
  have h_tint : ∀ ℓ ∈ Finset.range (α + 1), Integrable (term ℓ) ρ := fun ℓ hℓ ↦ by
    rcases eq_or_ne ℓ 0 with rfl | hℓ0; · simpa [term] using hq_int.const_mul _
    rcases eq_or_ne ℓ 1 with rfl | hℓ1; · simpa [term] using hp_int.const_mul _
    simpa [term, hℓ0, hℓ1] using
      (hpq ℓ (Finset.mem_Icc.2 ⟨by omega, Nat.lt_succ_iff.1 (Finset.mem_range.1 hℓ)⟩)).1.const_mul _
  obtain ⟨hsum_int, hsum_eq⟩ := integrable_finset_sum_and_eq (Finset.range (α + 1)) h_tint
  rw [← ofReal_integral_eq_lintegral_ofReal (hsum_int.congr h_ae.symm)
    (Filter.Eventually.of_forall hm_nn)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_congr_ae h_ae, hsum_eq]
  refine binomial_moment_sum_le hγ₀ hγ₁ hα ?_ ?_ ?_
  · simp only [term, ↓reduceIte, Nat.one_ne_zero, integral_const_mul, hq_one, hp_one, mul_one]
    conv_lhs => rw [show (1 - γ) ^ α = (1 - γ) ^ (α - 1) * (1 - γ) by
      conv_lhs => rw [show α = (α - 1) + 1 by omega]
      rw [pow_succ]]
    ring
  · simp only [term, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, Nat.reduceSub, pow_one,
      integral_const_mul]
    have h2b := (hpq 2 (Finset.mem_Icc.2 ⟨le_rfl, hα⟩)).2
    norm_num at h2b
    exact mul_le_mul_of_nonneg_left h2b (binomWeight_nonneg hγ₀ hγ₁ α 2)
  · intro ℓ hℓ
    have hℓ0 : ℓ ≠ 0 := by rw [Finset.mem_Icc] at hℓ; omega
    have hℓ1 : ℓ ≠ 1 := by rw [Finset.mem_Icc] at hℓ; omega
    have hm2 : ℓ ∈ Finset.Icc 2 α :=
      Finset.mem_Icc.2 ⟨by linarith [(Finset.mem_Icc.1 hℓ).1], (Finset.mem_Icc.1 hℓ).2⟩
    simp only [term, hℓ0, hℓ1, ↓reduceIte, integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (by linarith [(hpq ℓ hm2).2, Real.exp_pos (((ℓ : ℝ) - 1) * τ ℓ)])
      (binomWeight_nonneg hγ₀ hγ₁ α ℓ)

private lemma subsampled_backward_integral_le {Y : Type*} [MeasurableSpace Y] {ρ : Measure Y}
    {p q m : Y → ℝ} (hp_m : Measurable p) (hq_m : Measurable q) (hm_m : Measurable m)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {α : ℕ} (hα : 2 ≤ α) {τ : ℕ → ℝ}
    (hp_int : Integrable p ρ) (hp_one : ∫ x, p x ∂ρ = 1)
    (hq_int : Integrable q ρ) (hq_one : ∫ x, q x ∂ρ = 1)
    (hm_int : Integrable m ρ) (hm_one : ∫ x, m x ∂ρ = 1)
    (hp_pos : ∀ᵐ x ∂ρ, 0 < p x) (hq_pos : ∀ᵐ x ∂ρ, 0 < q x) (hm_pos : ∀ᵐ x ∂ρ, 0 < m x)
    (hm_ae : ∀ᵐ x ∂ρ, m x = (1 - γ) * q x + γ * p x)
    (hq_nn : ∀ x, 0 ≤ q x ^ α / m x ^ (α - 1))
    (hpq : ∀ ℓ ∈ Finset.Icc 2 α, (Integrable (fun x ↦ p x ^ ℓ / q x ^ (ℓ - 1)) ρ ∧
        ∫ x, p x ^ ℓ / q x ^ (ℓ - 1) ∂ρ ≤ Real.exp (((ℓ : ℝ) - 1) * τ ℓ)) ∧
      (Integrable (fun x ↦ q x ^ ℓ / p x ^ (ℓ - 1)) ρ ∧
        ∫ x, q x ^ ℓ / p x ^ (ℓ - 1) ∂ρ ≤ Real.exp (((ℓ : ℝ) - 1) * τ ℓ))) :
    ∫⁻ x, ENNReal.ofReal (q x ^ α / m x ^ (α - 1)) ∂ρ ≤
      ENNReal.ofReal (subsampledMomentUpper γ α τ) := by
  let X : Y → ℝ := fun x ↦ 1 + (q x - p x) / m x
  let term : ℕ → Y → ℝ := fun ℓ x ↦ binomWeight γ α ℓ * (m x * X x ^ ℓ)
  have h2_mem : 2 ∈ Finset.Icc 2 α := Finset.mem_Icc.2 ⟨le_rfl, hα⟩
  have h_ae : (fun x ↦ q x ^ α / m x ^ (α - 1)) =ᵐ[ρ]
      fun x ↦ ∑ ℓ ∈ Finset.range (α + 1), term ℓ x := by
    filter_upwards [hm_ae, hm_pos] with x hmx hmx_pos
    have hqm : q x / m x = γ * X x + (1 - γ) := by
      dsimp [X]; field_simp [hmx_pos.ne']; rw [hmx]; ring
    have hpow : q x ^ α / m x ^ (α - 1) = m x * (q x / m x) ^ α := by
      rw [div_pow, show m x ^ α = m x * m x ^ (α - 1) by
        conv_lhs => rw [show α = (α - 1) + 1 by omega]
        rw [pow_succ, mul_comm]]
      have hm_ne : m x ^ (α - 1) ≠ 0 := pow_ne_zero _ hmx_pos.ne'
      field_simp [hmx_pos.ne', hm_ne]
    rw [hpow, hqm, add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by dsimp [term, binomWeight]; rw [mul_pow]; ring
  have hmX0_int : Integrable (fun x ↦ m x * X x ^ 0) ρ := by simpa using hm_int
  have hmX1_ae : (fun x ↦ (m x + q x) - p x) =ᵐ[ρ] fun x ↦ m x * X x ^ 1 := by
    filter_upwards [hm_pos] with x hmx_pos; dsimp [X]; rw [pow_one]; field_simp [hmx_pos.ne']; ring
  have hmX1_sum : Integrable (fun x ↦ m x + q x) ρ :=
    (hm_int.add hq_int).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hmX1_int : Integrable (fun x ↦ m x * X x ^ 1) ρ :=
    ((hmX1_sum.sub hp_int).congr (Filter.Eventually.of_forall fun _ ↦ rfl)).congr hmX1_ae
  have hmX1_val : ∫ x, m x * X x ^ 1 ∂ρ = 1 := by
    rw [integral_congr_ae hmX1_ae.symm, integral_sub hmX1_sum hp_int,
      integral_add hm_int hq_int, hm_one, hq_one, hp_one]; ring
  have hp2q : Integrable (fun x ↦ p x ^ 2 / q x) ρ := by simpa using (hpq 2 h2_mem).1.1
  have hq2p : Integrable (fun x ↦ q x ^ 2 / p x) ρ := by simpa using (hpq 2 h2_mem).2.1
  obtain ⟨hqp2_q_int, hqp2_q_eq⟩ := integrable_quad_ratio hp_int hq_int hp2q hq_pos
  obtain ⟨hqp2_p_int0, hqp2_p_eq0⟩ := integrable_quad_ratio hq_int hp_int hq2p hp_pos
  have hqp2_p_int : Integrable (fun x ↦ (q x - p x) ^ 2 / p x) ρ :=
    hqp2_p_int0.congr (Filter.Eventually.of_forall fun x ↦
      show (p x - q x) ^ 2 / p x = (q x - p x) ^ 2 / p x by ring)
  have hqp2_p_eq : ∫ x, (q x - p x) ^ 2 / p x ∂ρ =
      (∫ x, q x ^ 2 / p x ∂ρ) - 2 * (∫ x, q x ∂ρ) + ∫ x, p x ∂ρ :=
    (integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      show (q x - p x) ^ 2 / p x = (p x - q x) ^ 2 / p x by ring)).trans hqp2_p_eq0
  have hquad_dom : Integrable
      (fun x ↦ (1 - γ) * ((q x - p x) ^ 2 / q x) + γ * ((q x - p x) ^ 2 / p x)) ρ :=
    ((hqp2_q_int.const_mul (1 - γ)).add (hqp2_p_int.const_mul γ)).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hquad_int : Integrable (fun x ↦ (q x - p x) ^ 2 / m x) ρ :=
    hquad_dom.mono' (((hq_m.sub hp_m).pow_const 2).div hm_m).aestronglyMeasurable <| by
      filter_upwards [hm_ae, hp_pos, hq_pos, hm_pos] with x hmx hpx hqx hmx_pos
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hmx_pos.le), hmx]
      exact subsampled_quad_le hpx hqx hγ₀ hγ₁
  have hlin_int : Integrable (fun x ↦ m x + 2 * (q x - p x)) ρ :=
    (hm_int.add ((hq_int.sub hp_int).const_mul 2)).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hmX2_ae : (fun x ↦ (m x + 2 * (q x - p x)) + (q x - p x) ^ 2 / m x) =ᵐ[ρ]
      fun x ↦ m x * X x ^ 2 := by
    filter_upwards [hm_pos] with x hmx_pos; dsimp [X]; field_simp [hmx_pos.ne']; ring
  have hmX2_int : Integrable (fun x ↦ m x * X x ^ 2) ρ :=
    ((hlin_int.add hquad_int).congr (Filter.Eventually.of_forall fun _ ↦ rfl)).congr hmX2_ae
  have hmX2_le : ∫ x, m x * X x ^ 2 ∂ρ ≤ Real.exp (τ 2) := by
    have hqp_sub : Integrable (fun x ↦ q x - p x) ρ :=
      (hq_int.sub hp_int).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [integral_congr_ae hmX2_ae.symm, integral_add hlin_int hquad_int,
      integral_add hm_int (hqp_sub.const_mul 2), integral_const_mul, integral_sub hq_int hp_int,
      hm_one, hq_one, hp_one]
    have hq_le : ∫ x, (q x - p x) ^ 2 / m x ∂ρ ≤
        ∫ x, ((1 - γ) * ((q x - p x) ^ 2 / q x) + γ * ((q x - p x) ^ 2 / p x)) ∂ρ := by
      refine integral_mono_ae hquad_int hquad_dom ?_
      filter_upwards [hm_ae, hp_pos, hq_pos] with x hmx hpx hqx
      rw [hmx]; exact subsampled_quad_le hpx hqx hγ₀ hγ₁
    rw [integral_add (hqp2_q_int.const_mul (1 - γ)) (hqp2_p_int.const_mul γ),
      integral_const_mul, integral_const_mul, hqp2_q_eq, hqp2_p_eq, hp_one, hq_one] at hq_le
    have hb1 : ∫ x, p x ^ 2 / q x ∂ρ ≤ Real.exp (τ 2) := by
      have h := (hpq 2 h2_mem).1.2; norm_num at h; exact h
    have hb2 : ∫ x, q x ^ 2 / p x ∂ρ ≤ Real.exp (τ 2) := by
      have h := (hpq 2 h2_mem).2.2; norm_num at h; exact h
    nlinarith [mul_le_mul_of_nonneg_left hb1 (sub_nonneg.2 hγ₁), mul_le_mul_of_nonneg_left hb2 hγ₀]
  have hmX_high : ∀ ℓ ∈ Finset.Icc 3 α, Integrable (fun x ↦ m x * X x ^ ℓ) ρ ∧
        ∫ x, m x * X x ^ ℓ ∂ρ ≤ 3 * Real.exp (((ℓ : ℝ) - 1) * τ ℓ) := fun ℓ hℓ ↦ by
    have hℓ2 : 2 ≤ ℓ := by linarith [(Finset.mem_Icc.1 hℓ).1]
    have hm2 : ℓ ∈ Finset.Icc 2 α := Finset.mem_Icc.2 ⟨hℓ2, (Finset.mem_Icc.1 hℓ).2⟩
    have hdom_int : Integrable
        (fun x ↦ 2 * (q x ^ ℓ / p x ^ (ℓ - 1)) + p x ^ ℓ / q x ^ (ℓ - 1)) ρ :=
      ((((hpq ℓ hm2).2.1).const_mul 2).add (hpq ℓ hm2).1.1).congr
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hmeas_ℓ : AEStronglyMeasurable (fun x ↦ m x * X x ^ ℓ) ρ := (hm_m.mul
        ((measurable_const.add ((hq_m.sub hp_m).div hm_m)).pow_const ℓ)).aestronglyMeasurable
    have hdom_ae : ∀ᵐ x ∂ρ,
        ‖m x * X x ^ ℓ‖ ≤ 2 * (q x ^ ℓ / p x ^ (ℓ - 1)) + p x ^ ℓ / q x ^ (ℓ - 1) := by
      filter_upwards [hm_ae, hp_pos, hq_pos, hm_pos] with x hmx hpx hqx hmx_pos
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hmx_pos, abs_pow]
      dsimp [X]; rw [hmx]; exact subsampled_higher_moment_le hpx hqx hγ₀ hγ₁ hℓ2
    have hint_ℓ : Integrable (fun x ↦ m x * X x ^ ℓ) ρ := hdom_int.mono' hmeas_ℓ hdom_ae
    refine ⟨hint_ℓ, ?_⟩
    have hle : ∫ x, m x * X x ^ ℓ ∂ρ ≤
        ∫ x, (2 * (q x ^ ℓ / p x ^ (ℓ - 1)) + p x ^ ℓ / q x ^ (ℓ - 1)) ∂ρ := by
      refine integral_mono_ae hint_ℓ hdom_int ?_
      filter_upwards [hdom_ae] with x hx
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hx)
    rw [integral_add (((hpq ℓ hm2).2.1).const_mul 2) (hpq ℓ hm2).1.1, integral_const_mul] at hle
    linarith [(hpq ℓ hm2).2.2, (hpq ℓ hm2).1.2]
  have h_tint : ∀ ℓ ∈ Finset.range (α + 1), Integrable (term ℓ) ρ := fun ℓ hℓ ↦ by
    rcases eq_or_ne ℓ 0 with rfl | hℓ0; · exact hmX0_int.const_mul _
    rcases eq_or_ne ℓ 1 with rfl | hℓ1; · exact hmX1_int.const_mul _
    rcases eq_or_ne ℓ 2 with rfl | hℓ2; · exact hmX2_int.const_mul _
    exact (hmX_high ℓ (Finset.mem_Icc.2
      ⟨by omega, Nat.lt_succ_iff.1 (Finset.mem_range.1 hℓ)⟩)).1.const_mul _
  obtain ⟨hsum_int, hsum_eq⟩ := integrable_finset_sum_and_eq (Finset.range (α + 1)) h_tint
  rw [← ofReal_integral_eq_lintegral_ofReal (hsum_int.congr h_ae.symm)
    (Filter.Eventually.of_forall hq_nn)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_congr_ae h_ae, hsum_eq]
  refine binomial_moment_sum_le hγ₀ hγ₁ hα ?_ ?_ ?_
  · have h0 : ∫ x, term 0 x ∂ρ = (1 - γ) ^ α := by
      dsimp [term, binomWeight]; rw [integral_const_mul]; simp [hm_one]
    have h1 : ∫ x, term 1 x ∂ρ = (α : ℝ) * (1 - γ) ^ (α - 1) * γ := by
      dsimp [term, binomWeight]; rw [integral_const_mul, hmX1_val]; simp
    rw [h0, h1]
    conv_lhs => rw [show (1 - γ) ^ α = (1 - γ) ^ (α - 1) * (1 - γ) by
      conv_lhs => rw [show α = (α - 1) + 1 by omega]
      rw [pow_succ]]
    ring
  · dsimp [term]; rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hmX2_le (binomWeight_nonneg hγ₀ hγ₁ α 2)
  · intro ℓ hℓ
    dsimp [term]; rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hmX_high ℓ hℓ).2 (binomWeight_nonneg hγ₀ hγ₁ α ℓ)

/-- **Zhu–Wang subsampled Rényi divergence amplification (forward AND backward)** (Zhu and Wang,
2019, Theorem 5): for probability measures $P, Q$, subsampling rate $\gamma \in [0, 1]$, integer
order $\alpha \ge 2$, and nonnegative bounds $\tau(\ell) \ge 0$ satisfying
$D_\ell(P \Vert Q) \le \tau(\ell)$ and $D_\ell(Q \Vert P) \le \tau(\ell)$ for all integers
$2 \le \ell \le \alpha$, the Poisson-subsampled mixture $M_\gamma = (1 - \gamma) Q + \gamma P$
satisfies both
$D_\alpha(M_\gamma \Vert Q) \le \mathrm{subsampledRenyiUpper}(\gamma, \alpha, \tau)$ and
$D_\alpha(Q \Vert M_\gamma) \le \mathrm{subsampledRenyiUpper}(\gamma, \alpha, \tau)$. -/
theorem renyiDiv_mixture_le_subsampledRenyiUpper {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {α : ℕ} (hα : 2 ≤ α) {τ : ℕ → ℝ}
    (hτ : ∀ ℓ ∈ Finset.Icc 2 α, 0 ≤ τ ℓ ∧
      renyiDiv (ℓ : ℝ≥0∞) P Q ≤ ENNReal.ofReal (τ ℓ) ∧
      renyiDiv (ℓ : ℝ≥0∞) Q P ≤ ENNReal.ofReal (τ ℓ)) :
    renyiDiv (α : ℝ≥0∞) (ENNReal.ofReal (1 - γ) • Q + ENNReal.ofReal γ • P) Q ≤
        ENNReal.ofReal (subsampledRenyiUpper γ α τ) ∧
      renyiDiv (α : ℝ≥0∞) Q (ENNReal.ofReal (1 - γ) • Q + ENNReal.ofReal γ • P) ≤
        ENNReal.ofReal (subsampledRenyiUpper γ α τ) := by
  rcases hγ with ⟨hγ₀, hγ₁⟩
  rcases hγ₀.eq_or_lt with rfl | hγ_pos
  · have hU0 : subsampledRenyiUpper 0 α τ = 0 := by
      rw [subsampledRenyiUpper_apply]
      change (1 / ((α : ℝ) - 1)) * Real.log (subsampledMomentUpper 0 α τ) = 0
      rw [subsampledMomentUpper_zero hα τ, Real.log_one, mul_zero]
    rw [show ENNReal.ofReal (1 - (0 : ℝ)) • Q + ENNReal.ofReal (0 : ℝ) • P = Q by simp, hU0]; simp
  rcases hγ₁.eq_or_lt with rfl | hγ_lt1
  · obtain ⟨_, hPQα, hQPα⟩ := hτ α (Finset.mem_Icc.2 ⟨hα, le_rfl⟩)
    have hα1_pos : (0 : ℝ) < (α : ℝ) - 1 := sub_pos.2 (by exact_mod_cast (show 1 < α by omega))
    have hle_upper : τ α ≤ subsampledRenyiUpper 1 α τ := by
      rw [subsampledRenyiUpper_apply]
      change τ α ≤ (1 / ((α : ℝ) - 1)) * Real.log (subsampledMomentUpper 1 α τ)
      have hlog_le := Real.log_le_log (Real.exp_pos _) (exp_le_subsampledMomentUpper_one hα τ)
      rw [Real.log_exp] at hlog_le
      calc τ α = (1 / ((α : ℝ) - 1)) * (((α : ℝ) - 1) * τ α) := by field_simp [hα1_pos.ne']
        _ ≤ (1 / ((α : ℝ) - 1)) * Real.log (subsampledMomentUpper 1 α τ) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
    rw [show ENNReal.ofReal (1 - (1 : ℝ)) • Q + ENNReal.ofReal (1 : ℝ) • P = P by simp]
    exact ⟨hPQα.trans (ENNReal.ofReal_le_ofReal hle_upper),
      hQPα.trans (ENNReal.ofReal_le_ofReal hle_upper)⟩
  have h1γ_pos : 0 < 1 - γ := sub_pos.2 hγ_lt1
  let Mγ : Measure Y := ENNReal.ofReal (1 - γ) • Q + ENNReal.ofReal γ • P
  let _ : IsProbabilityMeasure Mγ := ⟨by
    simp only [Mγ, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      ← ENNReal.ofReal_add h1γ_pos.le hγ_pos.le, sub_add_cancel, ENNReal.ofReal_one]⟩
  let _ : IsFiniteMeasure (ENNReal.ofReal (1 - γ) • Q) := ⟨by simp⟩
  let _ : IsFiniteMeasure (ENNReal.ofReal γ • P) := ⟨by simp⟩
  have hH_bounds : ∀ ℓ ∈ Finset.Icc 2 α,
      (P ≪ Q ∧ hellingerIntegral (ℓ : ℝ) P Q ≤ ENNReal.ofReal (Real.exp (((ℓ : ℝ) - 1) * τ ℓ))) ∧
      (Q ≪ P ∧ hellingerIntegral (ℓ : ℝ) Q P ≤ ENNReal.ofReal (Real.exp (((ℓ : ℝ) - 1) * τ ℓ))) :=
    fun ℓ hℓ ↦ by
      obtain ⟨hτℓ, hPQℓ, hQPℓ⟩ := hτ ℓ hℓ
      have hℓ1 : (1 : ℝ) < (ℓ : ℝ) := by
        rw [Finset.mem_Icc] at hℓ; exact_mod_cast (show 1 < ℓ by omega)
      rw [← ENNReal.ofReal_natCast] at hPQℓ hQPℓ
      exact ⟨hellingerIntegral_le_of_renyiDiv_le hℓ1 hτℓ hPQℓ,
        hellingerIntegral_le_of_renyiDiv_le hℓ1 hτℓ hQPℓ⟩
  have h2_mem : 2 ∈ Finset.Icc 2 α := Finset.mem_Icc.2 ⟨le_rfl, hα⟩
  have hPQ : P ≪ Q := (hH_bounds 2 h2_mem).1.1
  have hQP : Q ≪ P := (hH_bounds 2 h2_mem).2.1
  have hMγQ : Mγ ≪ Q := Measure.AbsolutelyContinuous.mk fun A _ hQA ↦ by simp [Mγ, hQA, hPQ hQA]
  have hQMγ : Q ≪ Mγ := Measure.AbsolutelyContinuous.mk fun A _ hMA ↦ by
    simp only [Mγ, add_apply, smul_apply, smul_eq_mul, add_eq_zero, mul_eq_zero,
      (ENNReal.ofReal_pos.2 h1γ_pos).ne', false_or] at hMA
    exact hMA.1
  let ρ : Measure Y := P + Q
  have hPρ : P ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQρ : Q ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' P
  have hMγρ : Mγ ≪ ρ := hMγQ.trans hQρ
  have hp_pos : ∀ᵐ x ∂ρ, 0 < (P.rnDeriv ρ x).toReal :=
    ae_rnDeriv_ne_zero_of_ac hPρ hQP fun _ h1 h2 ↦ by simp [ρ, h1, h2]
  have hq_pos : ∀ᵐ x ∂ρ, 0 < (Q.rnDeriv ρ x).toReal :=
    ae_rnDeriv_ne_zero_of_ac hQρ hPQ fun _ h1 h2 ↦ by simp [ρ, h1, h2]
  obtain ⟨hp_int, hp_one⟩ := integral_toReal_rnDeriv_prob hPρ
  obtain ⟨hq_int, hq_one⟩ := integral_toReal_rnDeriv_prob hQρ
  obtain ⟨hm_int, hm_one⟩ := integral_toReal_rnDeriv_prob hMγρ
  have hm_ae : ∀ᵐ x ∂ρ, (Mγ.rnDeriv ρ x).toReal =
      (1 - γ) * (Q.rnDeriv ρ x).toReal + γ * (P.rnDeriv ρ x).toReal := by
    filter_upwards [Measure.rnDeriv_add' (ENNReal.ofReal (1 - γ) • Q) (ENNReal.ofReal γ • P) ρ,
      Measure.rnDeriv_smul_left_of_ne_top Q ρ (r := ENNReal.ofReal (1 - γ)) ENNReal.ofReal_ne_top,
      Measure.rnDeriv_smul_left_of_ne_top P ρ (r := ENNReal.ofReal γ) ENNReal.ofReal_ne_top,
      Measure.rnDeriv_ne_top Q ρ, Measure.rnDeriv_ne_top P ρ] with x hadd h1 h2 hqt hpt
    dsimp [Mγ] at *
    rw [hadd, h1, h2, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hqt)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hpt),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h1γ_pos.le,
      ENNReal.toReal_ofReal hγ_pos.le]
  have hm_pos : ∀ᵐ x ∂ρ, 0 < (Mγ.rnDeriv ρ x).toReal := by
    filter_upwards [hm_ae, hp_pos, hq_pos] with _ hmx hpx hqx
    rw [hmx]; exact add_pos (mul_pos h1γ_pos hqx) (mul_pos hγ_pos hpx)
  have h_pq_int : ∀ ℓ ∈ Finset.Icc 2 α,
      (Integrable (fun x ↦ (P.rnDeriv ρ x).toReal ^ ℓ / (Q.rnDeriv ρ x).toReal ^ (ℓ - 1)) ρ ∧
        ∫ x, (P.rnDeriv ρ x).toReal ^ ℓ / (Q.rnDeriv ρ x).toReal ^ (ℓ - 1) ∂ρ ≤
          Real.exp (((ℓ : ℝ) - 1) * τ ℓ)) ∧
      (Integrable (fun x ↦ (Q.rnDeriv ρ x).toReal ^ ℓ / (P.rnDeriv ρ x).toReal ^ (ℓ - 1)) ρ ∧
        ∫ x, (Q.rnDeriv ρ x).toReal ^ ℓ / (P.rnDeriv ρ x).toReal ^ (ℓ - 1) ∂ρ ≤
          Real.exp (((ℓ : ℝ) - 1) * τ ℓ)) :=
    fun ℓ hℓ ↦ have hℓ2 : 2 ≤ ℓ := (Finset.mem_Icc.1 hℓ).1
      ⟨integrable_and_integral_le_of_hellingerIntegral_nat_le hPQ hQρ hq_pos hℓ2
          (Real.exp_pos _).le (hH_bounds ℓ hℓ).1.2,
        integrable_and_integral_le_of_hellingerIntegral_nat_le hQP hPρ hp_pos hℓ2
          (Real.exp_pos _).le (hH_bounds ℓ hℓ).2.2⟩
  have hα1 : (1 : ℝ) < (α : ℝ) := by exact_mod_cast (show 1 < α by omega)
  have hH_fwd : hellingerIntegral (α : ℝ) Mγ Q ≤ ENNReal.ofReal (subsampledMomentUpper γ α τ) := by
    rw [hellingerIntegral_nat_eq_lintegral_rnDeriv hMγQ hQρ hq_pos hα]
    exact subsampled_forward_integral_le hγ_pos.le hγ_lt1.le hα hp_int hp_one hq_int hq_one
      hq_pos hm_ae (fun _ ↦ div_nonneg (pow_nonneg ENNReal.toReal_nonneg _)
        (pow_nonneg ENNReal.toReal_nonneg _)) fun ℓ hℓ ↦ (h_pq_int ℓ hℓ).1
  have hH_bwd : hellingerIntegral (α : ℝ) Q Mγ ≤ ENNReal.ofReal (subsampledMomentUpper γ α τ) := by
    rw [hellingerIntegral_nat_eq_lintegral_rnDeriv hQMγ hMγρ hm_pos hα]
    exact subsampled_backward_integral_le
      (Measure.measurable_rnDeriv P ρ).ennreal_toReal
      (Measure.measurable_rnDeriv Q ρ).ennreal_toReal
      (Measure.measurable_rnDeriv Mγ ρ).ennreal_toReal
      hγ_pos.le hγ_lt1.le hα hp_int hp_one hq_int hq_one hm_int hm_one
      hp_pos hq_pos hm_pos hm_ae
      (fun _ ↦ div_nonneg (pow_nonneg ENNReal.toReal_nonneg _)
        (pow_nonneg ENNReal.toReal_nonneg _)) h_pq_int
  rw [← ENNReal.ofReal_natCast]
  exact ⟨renyiDiv_ofReal_le_of_hellingerIntegral_le hα1 hH_fwd,
    renyiDiv_ofReal_le_of_hellingerIntegral_le hα1 hH_bwd⟩

/-- Forward projection of `renyiDiv_mixture_le_subsampledRenyiUpper`:
$D_\alpha((1 - \gamma) Q + \gamma P \Vert Q) \le \mathrm{subsampledRenyiUpper}(\gamma, \alpha,
\tau)$. -/
theorem renyiDiv_mixture_left_le_subsampledRenyiUpper {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {α : ℕ} (hα : 2 ≤ α) {τ : ℕ → ℝ}
    (hτ : ∀ ℓ ∈ Finset.Icc 2 α, 0 ≤ τ ℓ ∧
      renyiDiv (ℓ : ℝ≥0∞) P Q ≤ ENNReal.ofReal (τ ℓ) ∧
      renyiDiv (ℓ : ℝ≥0∞) Q P ≤ ENNReal.ofReal (τ ℓ)) :
    renyiDiv (α : ℝ≥0∞) (ENNReal.ofReal (1 - γ) • Q + ENNReal.ofReal γ • P) Q ≤
      ENNReal.ofReal (subsampledRenyiUpper γ α τ) :=
  (renyiDiv_mixture_le_subsampledRenyiUpper hγ hα hτ).1

/-- Backward projection of `renyiDiv_mixture_le_subsampledRenyiUpper`:
$D_\alpha(Q \Vert (1 - \gamma) Q + \gamma P) \le \mathrm{subsampledRenyiUpper}(\gamma, \alpha,
\tau)$. -/
theorem renyiDiv_mixture_right_le_subsampledRenyiUpper {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {α : ℕ} (hα : 2 ≤ α) {τ : ℕ → ℝ}
    (hτ : ∀ ℓ ∈ Finset.Icc 2 α, 0 ≤ τ ℓ ∧
      renyiDiv (ℓ : ℝ≥0∞) P Q ≤ ENNReal.ofReal (τ ℓ) ∧
      renyiDiv (ℓ : ℝ≥0∞) Q P ≤ ENNReal.ofReal (τ ℓ)) :
    renyiDiv (α : ℝ≥0∞) Q (ENNReal.ofReal (1 - γ) • Q + ENNReal.ofReal γ • P) ≤
      ENNReal.ofReal (subsampledRenyiUpper γ α τ) :=
  (renyiDiv_mixture_le_subsampledRenyiUpper hγ hα hτ).2

/-- **Forward Kullback–Leibler mixture contraction ($\alpha = 1$)**: for probability measures
$P, Q$ and $\gamma \in [0, 1]$,
$D_{\mathrm{KL}}((1 - \gamma) Q + \gamma P \Vert Q) \le \gamma D_{\mathrm{KL}}(P \Vert Q)$. -/
theorem klDiv_mixture_left_le {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    klDiv (ENNReal.ofReal (1 - γ) • Q + ENNReal.ofReal γ • P) Q ≤
      ENNReal.ofReal γ * klDiv P Q := by
  have hQ_split : ENNReal.ofReal (1 - γ) • Q + ENNReal.ofReal γ • Q = Q := by
    rw [← add_smul, ← ENNReal.ofReal_add (sub_nonneg.2 hγ.2) hγ.1, sub_add_cancel,
      ENNReal.ofReal_one, one_smul]
  simpa [hQ_split] using renyiDiv_smul_add_smul_le (P₁ := Q) (P₂ := P) (Q₁ := Q) (Q₂ := Q)
    (sub_nonneg.2 hγ.2) hγ.1 (sub_add_cancel 1 γ) (le_refl (1 : ℝ≥0∞))

/-- **Backward Kullback–Leibler mixture contraction ($\alpha = 1$)**: for probability measures
$P, Q$ and $\gamma \in [0, 1]$,
$D_{\mathrm{KL}}(Q \Vert (1 - \gamma) Q + \gamma P) \le \gamma D_{\mathrm{KL}}(Q \Vert P)$. -/
theorem klDiv_mixture_right_le {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    klDiv Q (ENNReal.ofReal (1 - γ) • Q + ENNReal.ofReal γ • P) ≤
      ENNReal.ofReal γ * klDiv Q P := by
  have hQ_split : ENNReal.ofReal (1 - γ) • Q + ENNReal.ofReal γ • Q = Q := by
    rw [← add_smul, ← ENNReal.ofReal_add (sub_nonneg.2 hγ.2) hγ.1, sub_add_cancel,
      ENNReal.ofReal_one, one_smul]
  simpa [hQ_split] using renyiDiv_smul_add_smul_le (P₁ := Q) (P₂ := Q) (Q₁ := Q) (Q₂ := P)
    (sub_nonneg.2 hγ.2) hγ.1 (sub_add_cancel 1 γ) (le_refl (1 : ℝ≥0∞))

end SubsamplingAmplification

/-! ### Cumulant-generating-function convexity interpolation (Wang–Balle–Kasiviswanathan, 2019) -/

section CGFInterpolation

/-- **Log-convexity of supercritical Hellinger integrals**: for $\sigma$-finite measures $P, Q$,
supercritical orders $a, b > 1$, and $\theta \in [0, 1]$,
$H_{(1 - \theta) a + \theta b}(P \Vert Q) \le
H_a(P \Vert Q)^{1 - \theta} H_b(P \Vert Q)^\theta$. -/
theorem hellingerIntegral_convex_combo_le {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure Y) [SigmaFinite P]
    {a b θ : ℝ} (ha : 1 < a) (hb : 1 < b) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    hellingerIntegral ((1 - θ) * a + θ * b) P Q ≤
      hellingerIntegral a P Q ^ (1 - θ) * hellingerIntegral b P Q ^ θ := by
  rcases hθ with ⟨hθ₀, hθ₁⟩
  rcases hθ₀.eq_or_lt with rfl | hθ_pos; · simp
  rcases hθ₁.eq_or_lt with rfl | hθ_lt1; · simp
  have h1θ_pos : 0 < 1 - θ := sub_pos.2 hθ_lt1
  have hα : 1 < (1 - θ) * a + θ * b := by
    nlinarith [mul_pos h1θ_pos (sub_pos.2 ha), mul_pos hθ_pos (sub_pos.2 hb)]
  by_cases hPQ : P ≪ Q
  · rw [hellingerIntegral_of_one_lt_of_ac hα hPQ, hellingerIntegral_of_one_lt_of_ac ha hPQ,
      hellingerIntegral_of_one_lt_of_ac hb hPQ]
    have hae : (fun x ↦ P.rnDeriv Q x ^ ((1 - θ) * a + θ * b)) =ᵐ[Q]
        fun x ↦ (P.rnDeriv Q x ^ a) ^ (1 - θ) * (P.rnDeriv Q x ^ b) ^ θ :=
      (Measure.rnDeriv_ne_top P Q).mono fun x hx ↦ by
        dsimp
        rcases eq_or_ne (P.rnDeriv Q x) 0 with hx0 | hx0
        · simp [hx0, ENNReal.zero_rpow_of_pos (zero_lt_one.trans hα),
            ENNReal.zero_rpow_of_pos (zero_lt_one.trans ha), ENNReal.zero_rpow_of_pos h1θ_pos,
            ENNReal.zero_rpow_of_pos (zero_lt_one.trans hb), ENNReal.zero_rpow_of_pos hθ_pos]
        · rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm a (1 - θ), mul_comm b θ,
            ← ENNReal.rpow_add _ _ hx0 hx]
    rw [lintegral_congr_ae hae]
    exact ENNReal.lintegral_mul_norm_pow_le
      ((Measure.measurable_rnDeriv P Q).pow_const a).aemeasurable
      ((Measure.measurable_rnDeriv P Q).pow_const b).aemeasurable
      h1θ_pos.le hθ_pos.le (sub_add_cancel 1 θ)
  · rw [hellingerIntegral_of_one_lt_of_not_ac hα hPQ,
      hellingerIntegral_of_one_lt_of_not_ac ha hPQ,
      hellingerIntegral_of_one_lt_of_not_ac hb hPQ,
      ENNReal.top_rpow_of_pos h1θ_pos, ENNReal.top_rpow_of_pos hθ_pos, ENNReal.top_mul_top]

/-- **CGF convexity interpolation for supercritical Rényi divergences** (Wang, Balle, and
Kasiviswanathan, 2019, Corollary 10): for probability measures $P, Q$, orders $a, b > 1$, and
$\theta \in [0, 1]$ with $\alpha = (1 - \theta) a + \theta b$, if $D_a(P \Vert Q) \le \tau_a$ and
$D_b(P \Vert Q) \le \tau_b$ with $\tau_a, \tau_b \ge 0$, then
$D_\alpha(P \Vert Q) \le \frac{(1 - \theta)(a - 1)\tau_a + \theta(b - 1)\tau_b}{\alpha - 1}$. -/
theorem renyiDiv_ofReal_convex_combo_le {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {a b θ τa τb : ℝ} (ha : 1 < a) (hb : 1 < b) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hτa : 0 ≤ τa) (hτb : 0 ≤ τb)
    (hda : renyiDiv (ENNReal.ofReal a) P Q ≤ ENNReal.ofReal τa)
    (hdb : renyiDiv (ENNReal.ofReal b) P Q ≤ ENNReal.ofReal τb) :
    renyiDiv (ENNReal.ofReal ((1 - θ) * a + θ * b)) P Q ≤
      ENNReal.ofReal
        (((1 - θ) * (a - 1) * τa + θ * (b - 1) * τb) / (((1 - θ) * a + θ * b) - 1)) := by
  rcases hθ with ⟨hθ₀, hθ₁⟩
  have hα : 1 < (1 - θ) * a + θ * b := by
    rcases hθ₀.eq_or_lt with rfl | hθ_pos
    · simpa using ha
    · nlinarith [mul_nonneg (sub_nonneg.2 hθ₁) (sub_pos.2 ha).le, mul_pos hθ_pos (sub_pos.2 hb)]
  obtain ⟨_, hHa⟩ := hellingerIntegral_le_of_renyiDiv_le ha hτa hda
  obtain ⟨_, hHb⟩ := hellingerIntegral_le_of_renyiDiv_le hb hτb hdb
  have hHα : hellingerIntegral ((1 - θ) * a + θ * b) P Q ≤
      ENNReal.ofReal (Real.exp ((1 - θ) * (a - 1) * τa + θ * (b - 1) * τb)) := by
    refine (hellingerIntegral_convex_combo_le P Q ha hb ⟨hθ₀, hθ₁⟩).trans ?_
    refine (mul_le_mul' (ENNReal.rpow_le_rpow hHa (sub_nonneg.2 hθ₁))
      (ENNReal.rpow_le_rpow hHb hθ₀)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
      ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (Real.exp_pos _) _).le,
      ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    congr 2; ring
  refine (renyiDiv_ofReal_le_of_hellingerIntegral_le hα hHα).trans_eq ?_
  rw [Real.log_exp]; congr 1; ring

/-- **Integer-bracket interpolation of real-order supercritical Rényi divergence**: for any real
order $\alpha \ge 2$ with integer floor $n = \lfloor \alpha \rfloor_+ \ge 2$ and fractional part
$\theta = \alpha - n \in [0, 1)$, integer-order bounds at $n$ and $n + 1$ interpolate to order
$\alpha$. -/
theorem renyiDiv_ofReal_le_of_nat_floor {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α : ℝ} (hα : 2 ≤ α) {τ : ℕ → ℝ}
    (hτ_floor : 0 ≤ τ ⌊α⌋₊) (hτ_succ : 0 ≤ τ (⌊α⌋₊ + 1))
    (hd_floor : renyiDiv (⌊α⌋₊ : ℝ≥0∞) P Q ≤ ENNReal.ofReal (τ ⌊α⌋₊))
    (hd_succ : renyiDiv ((⌊α⌋₊ + 1 : ℕ) : ℝ≥0∞) P Q ≤ ENNReal.ofReal (τ (⌊α⌋₊ + 1))) :
    renyiDiv (ENNReal.ofReal α) P Q ≤
      ENNReal.ofReal (((1 - (α - (⌊α⌋₊ : ℝ))) * ((⌊α⌋₊ : ℝ) - 1) * τ ⌊α⌋₊ +
        (α - (⌊α⌋₊ : ℝ)) * (⌊α⌋₊ : ℝ) * τ (⌊α⌋₊ + 1)) / (α - 1)) := by
  have hfloor_ge2 : 2 ≤ ⌊α⌋₊ := Nat.le_floor hα
  have ha : 1 < (⌊α⌋₊ : ℝ) := by exact_mod_cast (show 1 < ⌊α⌋₊ by omega)
  have hb : 1 < ((⌊α⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < ⌊α⌋₊ + 1 by omega)
  have hθ₀ : 0 ≤ α - (⌊α⌋₊ : ℝ) := sub_nonneg.2 (Nat.floor_le (by linarith))
  have hθ₁ : α - (⌊α⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one α]
  rw [← ENNReal.ofReal_natCast] at hd_floor hd_succ
  have hconv := renyiDiv_ofReal_convex_combo_le ha hb ⟨hθ₀, hθ₁⟩ hτ_floor hτ_succ hd_floor hd_succ
  have hcombo : (1 - (α - (⌊α⌋₊ : ℝ))) * (⌊α⌋₊ : ℝ) +
      (α - (⌊α⌋₊ : ℝ)) * ((⌊α⌋₊ + 1 : ℕ) : ℝ) = α := by push_cast; ring
  have hb_sub : ((⌊α⌋₊ + 1 : ℕ) : ℝ) - 1 = (⌊α⌋₊ : ℝ) := by push_cast; ring
  rwa [hcombo, hb_sub] at hconv

end CGFInterpolation

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete positive witness on `Bool`: the unit-variance Gaussian mechanism $b \mapsto
\mathcal{N}(\mathbf{1}_b, 1)$ is $(2, 1)$-Rényi differentially private under `(· ≠ ·)`. -/
theorem isMeasureRenyiDP_bool_gaussianReal :
    IsMeasureRenyiDP (· ≠ ·) (fun b : Bool ↦ gaussianReal (if b then 1 else 0) 1) 2 1 := by
  simpa using isMeasureRenyiDP_gaussianReal (Adj := (· ≠ ·))
    (f := fun b : Bool ↦ if b then (1 : ℝ) else 0) (Δ := 1)
    (fun x x' _ ↦ by cases x <;> cases x' <;> norm_num) one_ne_zero zero_lt_two

/-- Sharpness witness on `Bool`: the unit-variance Gaussian mechanism $b \mapsto
\mathcal{N}(\mathbf{1}_b, 1)$ is not $(2, 1/2)$-Rényi differentially private under `(· ≠ ·)`. -/
theorem not_isMeasureRenyiDP_bool_gaussianReal_two_half :
    ¬ IsMeasureRenyiDP (· ≠ ·) (fun b : Bool ↦ gaussianReal (if b then 1 else 0) 1) 2 (1 / 2) := by
  intro h; have hle := h (show true ≠ false by decide)
  simp only [ite_true, Bool.false_eq_true, ite_false,
    renyiDiv_gaussianReal_same_var 1 0 (v := 1) one_ne_zero (q := 2) zero_lt_two] at hle
  norm_num at hle

/-- Singularity witness on `Bool`: the noiseless Dirac mechanism $b \mapsto \delta_b$ fails
$(2, \tau)$-Rényi differential privacy for every finite budget $\tau \in \mathbb{R}$. -/
theorem not_isMeasureRenyiDP_bool_dirac_two (τ : ℝ) :
    ¬ IsMeasureRenyiDP (· ≠ ·) (Measure.dirac : Bool → Measure Bool) 2 τ := by
  intro h; have hle := h (show true ≠ false by decide)
  have hnot_ac : ¬ (Measure.dirac true ≪ Measure.dirac false) := fun hac ↦
    one_ne_zero ((by simp : Measure.dirac true ({true} : Set Bool) = 1).symm.trans (hac (by simp)))
  rw [renyiDiv_ofReal zero_lt_two (by norm_num),
    hellingerIntegral_of_one_lt_of_not_ac one_lt_two hnot_ac,
    show ((2 : ℝ) - 1)⁻¹ = 1 by norm_num, EReal.coe_one, one_mul, ENNReal.log_top,
    EReal.toENNReal_top] at hle
  exact absurd hle (not_le_of_gt ENNReal.ofReal_lt_top)

private noncomputable def logisticBernoulli (x : ℝ) : Measure Bool :=
  ENNReal.ofReal ((1 + Real.exp (-x))⁻¹) • Measure.dirac true +
    ENNReal.ofReal ((1 + Real.exp x)⁻¹) • Measure.dirac false

private instance instIsProbabilityMeasureLogisticBernoulli (x : ℝ) :
    IsProbabilityMeasure (logisticBernoulli x) := ⟨by
  have hp1 : 0 ≤ (1 + Real.exp (-x))⁻¹ := inv_nonneg.2 (by positivity)
  have hp2 : 0 ≤ (1 + Real.exp x)⁻¹ := inv_nonneg.2 (by positivity)
  have hsum : (1 + Real.exp (-x))⁻¹ + (1 + Real.exp x)⁻¹ = 1 := by
    rw [Real.exp_neg]
    have hexp_pos : 0 < Real.exp x := Real.exp_pos x
    have h1_ne : 1 + (Real.exp x)⁻¹ ≠ 0 := by positivity
    have h2_ne : 1 + Real.exp x ≠ 0 := by positivity
    field_simp [hexp_pos.ne', h1_ne, h2_ne]; ring
  simp [logisticBernoulli, ← ENNReal.ofReal_add hp1 hp2, hsum]⟩

private lemma inv_one_add_exp_le_mul {u v d : ℝ} (hd : 0 ≤ d) (huv : v ≤ d + u) :
    (1 + Real.exp u)⁻¹ ≤ Real.exp d * (1 + Real.exp v)⁻¹ := by
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h2 : Real.exp v ≤ Real.exp d * Real.exp u := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 huv
  linarith [Real.one_le_exp hd]

/-- Non-vacuity witness for `IsMetricPrivate`: there exists a non-constant probability-measure
mechanism $M : \mathbb{R} \to \mathrm{Measure}\,\mathrm{Bool}$ that is $1$-metric private on
$\mathbb{R}$. -/
theorem exists_real_bool_isMetricPrivate_ne :
    ∃ M : ℝ → Measure Bool, (∀ x, IsProbabilityMeasure (M x)) ∧ M 0 ≠ M 1 ∧
      IsMetricPrivate M 1 := by
  refine ⟨logisticBernoulli, instIsProbabilityMeasureLogisticBernoulli, ?_, ?_⟩
  · intro heq; have hval := congrArg (fun μ : Measure Bool ↦ μ.real {true}) heq
    have hp1 : 0 ≤ (1 + Real.exp (-(1 : ℝ)))⁻¹ := by positivity
    simp [logisticBernoulli, Measure.real_def, ENNReal.toReal_ofReal hp1] at hval
    exact (fun h1 : Real.exp (-1 : ℝ) = 1 ↦ by have := congrArg Real.log h1; simp at this)
      hval.symm
  · rw [isMetricPrivate_iff_forall_measurableSet]
    intro x x' S _
    have htrue := inv_one_add_exp_le_mul (abs_nonneg (x - x'))
      (by linarith [le_abs_self (x - x')] : -x' ≤ |x - x'| + -x)
    have hfalse := inv_one_add_exp_le_mul (abs_nonneg (x - x'))
      (by linarith [neg_le_abs (x - x')] : x' ≤ |x - x'| + x)
    rw [one_mul, Real.dist_eq, measureReal_eq_sum_singleton (logisticBernoulli x) S,
      measureReal_eq_sum_singleton (logisticBernoulli x') S,
      Fintype.sum_bool, Fintype.sum_bool, mul_add]
    have h_ind_t : S.indicator (fun y ↦ (logisticBernoulli x).real {y}) true ≤
        Real.exp |x - x'| * S.indicator (fun y ↦ (logisticBernoulli x').real {y}) true := by
      by_cases ht : true ∈ S
      · have hp1 : 0 ≤ (1 + Real.exp (-x))⁻¹ := by positivity
        have hp2 : 0 ≤ (1 + Real.exp (-x'))⁻¹ := by positivity
        simpa [ht, logisticBernoulli, Measure.real_def, ENNReal.toReal_ofReal hp1,
          ENNReal.toReal_ofReal hp2] using htrue
      · simp [ht]
    have h_ind_f : S.indicator (fun y ↦ (logisticBernoulli x).real {y}) false ≤
        Real.exp |x - x'| * S.indicator (fun y ↦ (logisticBernoulli x').real {y}) false := by
      by_cases hf : false ∈ S
      · have hp1 : 0 ≤ (1 + Real.exp x)⁻¹ := by positivity
        have hp2 : 0 ≤ (1 + Real.exp x')⁻¹ := by positivity
        simpa [hf, logisticBernoulli, Measure.real_def, ENNReal.toReal_ofReal hp1,
          ENNReal.toReal_ofReal hp2] using hfalse
      · simp [hf]
    exact add_le_add h_ind_t h_ind_f

/-- Negative witness for `IsMetricPrivate`: the noiseless Dirac mechanism $x \mapsto \delta_x$ on
$\mathbb{R}$ fails $\varepsilon$-metric privacy for every $\varepsilon \in \mathbb{R}$. -/
theorem not_isMetricPrivate_dirac_real (ε : ℝ) :
    ¬ IsMetricPrivate (Measure.dirac : ℝ → Measure ℝ) ε := by
  intro h; have hle := ((h 0 1).approxIndistinguishableReal (MeasurableSet.singleton (0 : ℝ))).1
  simp [Measure.real_def] at hle; linarith

end Witnesses

end InformationTheory
