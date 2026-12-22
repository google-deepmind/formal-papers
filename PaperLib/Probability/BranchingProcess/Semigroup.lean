module

public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.Probability.GeneratingFunction

import Mathlib.Analysis.PSeries
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Moments.ConvolutionPower

/-!
# Galton–Watson Compound Random Sums, Transition Semigroups, and First-Moment Propagation

This module formalizes the compound random-sum, transition-semigroup, and first-moment theory
 of the reusable
`PaperLib.Probability.BranchingProcess` development directly on canonical probability measures
`MeasureTheory.Measure ℕ` (equipped with the discrete $\sigma$-algebra), additive convolution powers
`MeasureTheory.Measure.convolutionPower`, measure-theoretic bind, and univariate probability
generating functions `TauCeti.Probability.pgf`:

1. **Compound random-sum laws and Galton–Watson transition kernels**:
   `ProbabilityTheory.compoundRandomSumMeasure`, the $n$-step transition kernel
   `ProbabilityTheory.gwTransitionMeasure` from $i$ ancestors, and the single-ancestor
   descendant law `ProbabilityTheory.gwDescendantMeasure`, with probability-measure closure,
   Dirac unit laws, convolution distributivity, convolution-power compatibility, bind associativity,
   ancestor-count branching additivity, left composition recursion, and the Chapman–Kolmogorov
   semigroup equation.
2. **Probability generating function composition and functional iteration**:
   composition identity $G_{\mathcal{C}(\nu, \mu)}(s) = G_\nu(G_\mu(s))$ on $[-1, 1]$, functional
   iteration $G_{\nu_n(\mu)}(s) = G_\mu^{\circ n}(s)$ and $G_{P_n(\mu, i)}(s) =
   (G_\mu^{\circ n}(s))^i$ on $[-1, 1]$, and exact polynomial evaluation of
   `ProbabilityTheory.binaryOffspringMeasure` on all of $\mathbb{R}$.
3. **Offspring mean propagation, criticality regimes, and heavy-tailed benchmark**:
   Bochner first moment `ProbabilityTheory.offspringMean`, the finite-mean mixin class
   `ProbabilityTheory.HasFiniteOffspringMean`, criticality classes
   `ProbabilityTheory.IsSubcriticalOffspring`, `ProbabilityTheory.IsCriticalOffspring`, and
   `ProbabilityTheory.IsSupercriticalOffspring`, closure and Wald/branching expectation identities
   across convolution powers, compound random sums, and Galton–Watson transition measures, finite
   means and criticality realizations of `ProbabilityTheory.binaryOffspringMeasure`, and the
   heavy-tailed telescoping probability measure `ProbabilityTheory.heavyTailOffspringMeasure` with
   infinite first moment.

## Main declarations

- `ProbabilityTheory.compoundRandomSumMeasure`: compound random-sum measure $\mathcal{C}(\nu, \mu) =
  \nu.\mathrm{bind}(\mu^{\ast \cdot})$ on $\mathbb{N}$.
- `ProbabilityTheory.gwTransitionMeasure`, `ProbabilityTheory.gwDescendantMeasure`: $n$-step
  Galton–Watson transition measure $P_n(\mu, i)$ and single-ancestor descendant measure
  $\nu_n(\mu) = P_n(\mu, 1)$.
- `ProbabilityTheory.offspringMean`, `ProbabilityTheory.HasFiniteOffspringMean`,
  `ProbabilityTheory.IsSubcriticalOffspring`, `ProbabilityTheory.IsCriticalOffspring`,
  `ProbabilityTheory.IsSupercriticalOffspring`: Bochner first moment, finite-mean class, and
  criticality regime classes on `Measure ℕ`.
- `ProbabilityTheory.binaryOffspringMeasure`, `ProbabilityTheory.heavyTailOffspringMeasure`:
  at-most-binary measure $\pi_{p_0, p_1, p_2}$ and heavy-tailed telescoping probability law
  $\mu_{\mathrm{tail}}$ on $\mathbb{N}$.
- `ProbabilityTheory.compoundRandomSumMeasure_conv_left`,
  `ProbabilityTheory.compoundRandomSumMeasure_convolutionPower_left`,
  `ProbabilityTheory.compoundRandomSumMeasure_assoc`,
  `ProbabilityTheory.gwTransitionMeasure_eq_convolutionPower_gwDescendantMeasure`,
  `ProbabilityTheory.gwTransitionMeasure_add_ancestors`,
  `ProbabilityTheory.gwDescendantMeasure_succ_eq_compoundRandomSumMeasure_left`,
  `ProbabilityTheory.gwTransitionMeasure_add`: branching algebra and Chapman–Kolmogorov semigroup
  identities.
- `ProbabilityTheory.pgf_compoundRandomSumMeasure`, `ProbabilityTheory.pgf_gwDescendantMeasure`,
  `ProbabilityTheory.pgf_gwTransitionMeasure`, `ProbabilityTheory.pgf_binaryOffspringMeasure`:
  generating-function composition, iteration, and quadratic evaluation.
- `ProbabilityTheory.offspringMean_convolutionPower`,
  `ProbabilityTheory.offspringMean_compoundRandomSumMeasure`,
  `ProbabilityTheory.offspringMean_gwDescendantMeasure`,
  `ProbabilityTheory.offspringMean_gwTransitionMeasure`,
  `ProbabilityTheory.offspringMean_binaryOffspringMeasure`,
  `ProbabilityTheory.not_hasFiniteOffspringMean_heavyTailOffspringMeasure`: first-moment propagation
  and heavy-tailed separation.

## References

* Azam Imomov, Misliddin Murtazaev, *On explicit form of the Kolmogorov constant in the theory
  of Galton-Watson Branching Processes*, arXiv:2205.03024 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

namespace ProbabilityTheory

/-! ### 1. Compound random-sum measures and Galton–Watson transition semigroups -/

section CompoundAndTransition

/-- The compound random-sum measure $\mathcal{C}(\nu, \mu) = \int_{\mathbb{N}} \mu^{\ast m}\,
\mathrm{d}\nu(m)$ on $\mathbb{N}$, defined as the measure-theoretic bind of $\nu$ against the
additive convolution-power kernel $m \mapsto \mu^{\ast m}$. -/
def compoundRandomSumMeasure (ν μ : Measure ℕ) : Measure ℕ :=
  ν.bind μ.convolutionPower

/-- Definitional unfolding of `ProbabilityTheory.compoundRandomSumMeasure`. -/
theorem compoundRandomSumMeasure_def (ν μ : Measure ℕ) :
    compoundRandomSumMeasure ν μ = ν.bind μ.convolutionPower := rfl

/-- Evaluation of `ProbabilityTheory.compoundRandomSumMeasure` on an arbitrary subset $A \subseteq
\mathbb{N}$: $\mathcal{C}(\nu, \mu)(A) = \sum_{m=0}^\infty \nu(\{m\})\,\mu^{\ast m}(A)$. -/
@[simp, grind =]
theorem compoundRandomSumMeasure_apply (ν μ : Measure ℕ) (A : Set ℕ) :
    compoundRandomSumMeasure ν μ A = ∑' m : ℕ, ν {m} * μ.convolutionPower m A := by
  rw [compoundRandomSumMeasure_def,
    Measure.bind_apply .of_discrete (measurable_of_countable _).aemeasurable, lintegral_countable']
  exact tsum_congr fun m ↦ mul_comm _ _

/-- When $\nu$ and $\mu$ are probability measures on $\mathbb{N}$, their compound random-sum law
$\mathcal{C}(\nu, \mu)$ is a probability measure on $\mathbb{N}$. -/
instance instIsProbabilityMeasureCompoundRandomSumMeasure (ν μ : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (compoundRandomSumMeasure ν μ) :=
  isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
    (Eventually.of_forall fun _ ↦ inferInstance)

/-- Compounding on the left with the point mass $\delta_m$ recovers the $m$-fold additive
convolution power $\mu^{\ast m}$. -/
@[simp, grind =]
theorem compoundRandomSumMeasure_dirac_left (m : ℕ) (μ : Measure ℕ) :
    compoundRandomSumMeasure (Measure.dirac m) μ = μ.convolutionPower m := by
  rw [compoundRandomSumMeasure_def, Measure.dirac_bind (measurable_of_countable _) m]

/-- Compounding on the right with the unit point mass $\delta_1$ acts as the identity on every
measure $\nu$ on $\mathbb{N}$. -/
@[simp, grind =]
theorem compoundRandomSumMeasure_dirac_one_right (ν : Measure ℕ) :
    compoundRandomSumMeasure ν (Measure.dirac 1) = ν := by
  have hpow : (Measure.dirac (1 : ℕ)).convolutionPower = Measure.dirac := by
    funext m
    simpa using Measure.convolutionPower_dirac (1 : ℕ) m
  rw [compoundRandomSumMeasure_def, hpow, Measure.bind_dirac]

/-- Compounding with the zero measure on the left yields the zero measure. -/
@[simp, grind =]
theorem compoundRandomSumMeasure_zero_left (μ : Measure ℕ) :
    compoundRandomSumMeasure 0 μ = 0 := by
  simp [compoundRandomSumMeasure_def]

/-- Additive convolution in the mixing measure distributes across
`ProbabilityTheory.compoundRandomSumMeasure`:
$\mathcal{C}(\nu \ast \rho, \mu) = \mathcal{C}(\nu, \mu) \ast \mathcal{C}(\rho, \mu)$. -/
theorem compoundRandomSumMeasure_conv_left (ν ρ μ : Measure ℕ) [SFinite μ] :
    compoundRandomSumMeasure (ν ∗ ρ) μ =
      compoundRandomSumMeasure ν μ ∗ compoundRandomSumMeasure ρ μ := by
  rw [compoundRandomSumMeasure_def, compoundRandomSumMeasure_def, compoundRandomSumMeasure_def]
  exact (Measure.bind_conv_bind (Measure.convolutionPower_add μ) ν ρ).symm

/-- Convolution powers of the mixing measure commute with
`ProbabilityTheory.compoundRandomSumMeasure`:
$\mathcal{C}(\nu^{\ast k}, \mu) = (\mathcal{C}(\nu, \mu))^{\ast k}$. -/
theorem compoundRandomSumMeasure_convolutionPower_left (ν μ : Measure ℕ) [SFinite μ] (k : ℕ) :
    compoundRandomSumMeasure (ν.convolutionPower k) μ =
      (compoundRandomSumMeasure ν μ).convolutionPower k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Measure.convolutionPower_succ, compoundRandomSumMeasure_conv_left, ih,
      Measure.convolutionPower_succ]

/-- Associativity of `ProbabilityTheory.compoundRandomSumMeasure` for s-finite inner law $\mu$:
$\mathcal{C}(\mathcal{C}(\nu, \rho), \mu) = \mathcal{C}(\nu, \mathcal{C}(\rho, \mu))$. -/
theorem compoundRandomSumMeasure_assoc (ν ρ μ : Measure ℕ) [SFinite μ] :
    compoundRandomSumMeasure (compoundRandomSumMeasure ν ρ) μ =
      compoundRandomSumMeasure ν (compoundRandomSumMeasure ρ μ) := by
  rw [compoundRandomSumMeasure_def, compoundRandomSumMeasure_def,
    Measure.bind_bind (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aemeasurable,
    compoundRandomSumMeasure_def]
  congr 1
  funext m
  rw [← compoundRandomSumMeasure_def, compoundRandomSumMeasure_convolutionPower_left]

/-- The $n$-step Galton–Watson transition measure $P_n(\mu, i)$ on $\mathbb{N}$ starting from
$i \in \mathbb{N}$ ancestors under offspring measure $\mu$, defined recursively by
$P_0(\mu, i) = \delta_i$ and $P_{n+1}(\mu, i) = \mathcal{C}(P_n(\mu, i), \mu)$. -/
def gwTransitionMeasure (μ : Measure ℕ) (i : ℕ) : ℕ → Measure ℕ
  | 0 => Measure.dirac i
  | n + 1 => compoundRandomSumMeasure (gwTransitionMeasure μ i n) μ

/-- At generation $n = 0$, the transition measure $P_0(\mu, i)$ is the point mass $\delta_i$. -/
@[simp, grind =]
theorem gwTransitionMeasure_zero (μ : Measure ℕ) (i : ℕ) :
    gwTransitionMeasure μ i 0 = Measure.dirac i := rfl

/-- One-step recursion for `ProbabilityTheory.gwTransitionMeasure`:
$P_{n+1}(\mu, i) = \mathcal{C}(P_n(\mu, i), \mu)$. -/
@[simp, grind =]
theorem gwTransitionMeasure_succ (μ : Measure ℕ) (i n : ℕ) :
    gwTransitionMeasure μ i (n + 1) =
      compoundRandomSumMeasure (gwTransitionMeasure μ i n) μ := rfl

/-- The generation-$n$ single-ancestor descendant measure $\nu_n(\mu) = P_n(\mu, 1)$ on
$\mathbb{N}$. -/
def gwDescendantMeasure (μ : Measure ℕ) (n : ℕ) : Measure ℕ :=
  gwTransitionMeasure μ 1 n

/-- Definitional unfolding of `ProbabilityTheory.gwDescendantMeasure`. -/
theorem gwDescendantMeasure_def (μ : Measure ℕ) (n : ℕ) :
    gwDescendantMeasure μ n = gwTransitionMeasure μ 1 n := rfl

/-- At generation $n = 0$, the single-ancestor descendant law $\nu_0(\mu)$ is $\delta_1$. -/
@[simp, grind =]
theorem gwDescendantMeasure_zero (μ : Measure ℕ) :
    gwDescendantMeasure μ 0 = Measure.dirac 1 := rfl

/-- One-step recursion for `ProbabilityTheory.gwDescendantMeasure`:
$\nu_{n+1}(\mu) = \mathcal{C}(\nu_n(\mu), \mu)$. -/
@[simp, grind =]
theorem gwDescendantMeasure_succ (μ : Measure ℕ) (n : ℕ) :
    gwDescendantMeasure μ (n + 1) =
      compoundRandomSumMeasure (gwDescendantMeasure μ n) μ := rfl

/-- At generation $n = 1$, the single-ancestor descendant law of an s-finite measure $\mu$ is $\mu$
itself. -/
theorem gwDescendantMeasure_one (μ : Measure ℕ) [SFinite μ] :
    gwDescendantMeasure μ 1 = μ := by
  rw [gwDescendantMeasure_succ, gwDescendantMeasure_zero, compoundRandomSumMeasure_dirac_left,
    Measure.convolutionPower_one]

/-- Under a probability measure $\mu$ on $\mathbb{N}$, the $n$-step transition measure
$P_n(\mu, i)$ is a probability measure for every $i, n \in \mathbb{N}$. -/
instance instIsProbabilityMeasureGwTransitionMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (i n : ℕ) : IsProbabilityMeasure (gwTransitionMeasure μ i n) := by
  induction n with
  | zero => rw [gwTransitionMeasure_zero]; infer_instance
  | succ n ih => rw [gwTransitionMeasure_succ]; infer_instance

/-- Under a probability measure $\mu$ on $\mathbb{N}$, the generation-$n$ descendant measure
$\nu_n(\mu)$ is a probability measure for every $n \in \mathbb{N}$. -/
instance instIsProbabilityMeasureGwDescendantMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n : ℕ) : IsProbabilityMeasure (gwDescendantMeasure μ n) := by
  rw [gwDescendantMeasure_def]; infer_instance

/-- Branching property of the Galton–Watson transition measure: starting from $i$ ancestors, the
generation-$n$ distribution equals the $i$-fold convolution power of $\nu_n(\mu)$. -/
theorem gwTransitionMeasure_eq_convolutionPower_gwDescendantMeasure (μ : Measure ℕ) [SFinite μ]
    (i n : ℕ) :
    gwTransitionMeasure μ i n = (gwDescendantMeasure μ n).convolutionPower i := by
  induction n with
  | zero =>
    rw [gwTransitionMeasure_zero, gwDescendantMeasure_zero]
    simpa using (Measure.convolutionPower_dirac (1 : ℕ) i).symm
  | succ n ih =>
    rw [gwTransitionMeasure_succ, gwDescendantMeasure_succ, ih,
      compoundRandomSumMeasure_convolutionPower_left]

/-- Zero-ancestor absorption of `ProbabilityTheory.gwTransitionMeasure`:
$P_n(\mu, 0) = \delta_0$. -/
@[simp, grind =]
theorem gwTransitionMeasure_zero_ancestors (μ : Measure ℕ) [SFinite μ] (n : ℕ) :
    gwTransitionMeasure μ 0 n = Measure.dirac 0 := by
  rw [gwTransitionMeasure_eq_convolutionPower_gwDescendantMeasure, Measure.convolutionPower_zero]

/-- S-finiteness of `ProbabilityTheory.gwDescendantMeasure` when $\mu$ is s-finite. -/
private lemma sfinite_gwDescendantMeasure (μ : Measure ℕ) [SFinite μ] (n : ℕ) :
    SFinite (gwDescendantMeasure μ n) := by
  induction n with
  | zero => rw [gwDescendantMeasure_zero]; infer_instance
  | succ n ih =>
    let K : ℕ → Measure ℕ := μ.convolutionPower
    have hKm : Measurable K := measurable_of_countable K
    rw [gwDescendantMeasure_succ, compoundRandomSumMeasure_def,
      ← (gwDescendantMeasure μ n).sum_smul_dirac, Measure.bind_sum _ _ hKm.aemeasurable]
    simp_rw [Measure.bind_smul _ _ hKm.aemeasurable, Measure.dirac_bind hKm]
    infer_instance

/-- Additive branching property in the initial ancestor count:
$P_n(\mu, i_1 + i_2) = P_n(\mu, i_1) \ast P_n(\mu, i_2)$. -/
theorem gwTransitionMeasure_add_ancestors (μ : Measure ℕ) [SFinite μ] (i₁ i₂ n : ℕ) :
    gwTransitionMeasure μ (i₁ + i₂) n =
      gwTransitionMeasure μ i₁ n ∗ gwTransitionMeasure μ i₂ n := by
  have : SFinite (gwDescendantMeasure μ n) := sfinite_gwDescendantMeasure μ n
  simp_rw [gwTransitionMeasure_eq_convolutionPower_gwDescendantMeasure,
    Measure.convolutionPower_add]

/-- Left composition recursion for single-ancestor descendant laws:
$\nu_{n+1}(\mu) = \mathcal{C}(\mu, \nu_n(\mu))$. -/
theorem gwDescendantMeasure_succ_eq_compoundRandomSumMeasure_left (μ : Measure ℕ) [SFinite μ]
    (n : ℕ) :
    gwDescendantMeasure μ (n + 1) = compoundRandomSumMeasure μ (gwDescendantMeasure μ n) := by
  induction n with
  | zero =>
    rw [gwDescendantMeasure_succ, gwDescendantMeasure_zero, compoundRandomSumMeasure_dirac_left,
      Measure.convolutionPower_one, compoundRandomSumMeasure_dirac_one_right]
  | succ n ih =>
    rw [gwDescendantMeasure_succ (n := n + 1)]
    nth_rw 2 [gwDescendantMeasure_succ]
    rw [ih, compoundRandomSumMeasure_assoc]

/-- Chapman–Kolmogorov semigroup equation for `ProbabilityTheory.gwTransitionMeasure`:
$P_{m+n}(\mu, i) = \int_{\mathbb{N}} P_n(\mu, k)\,\mathrm{d}P_m(\mu, i)(k)$. -/
theorem gwTransitionMeasure_add (μ : Measure ℕ) [SFinite μ] (i m n : ℕ) :
    gwTransitionMeasure μ i (m + n) =
      (gwTransitionMeasure μ i m).bind (fun k ↦ gwTransitionMeasure μ k n) := by
  have hcomp : gwTransitionMeasure μ i (m + n) =
      compoundRandomSumMeasure (gwTransitionMeasure μ i m) (gwDescendantMeasure μ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.add_succ, gwTransitionMeasure_succ, gwDescendantMeasure_succ, ih,
        compoundRandomSumMeasure_assoc]
  rw [hcomp, compoundRandomSumMeasure_def]
  congr 1
  funext k
  exact (gwTransitionMeasure_eq_convolutionPower_gwDescendantMeasure μ k n).symm

end CompoundAndTransition

/-! ### 2. At-most-binary and heavy-tailed measures, and PGF composition/iteration -/

section GeneratingFunctions

/-- The at-most-binary measure $\pi_{p_0, p_1, p_2} = p_0 \delta_0 + p_1 \delta_1 + p_2 \delta_2$
on $\mathbb{N}$ associated with real weights $p_0, p_1, p_2 \in \mathbb{R}$ (clamped via
`ENNReal.ofReal`). -/
def binaryOffspringMeasure (p₀ p₁ p₂ : ℝ) : Measure ℕ :=
  ENNReal.ofReal p₀ • Measure.dirac 0 +
    ENNReal.ofReal p₁ • Measure.dirac 1 +
    ENNReal.ofReal p₂ • Measure.dirac 2

/-- Definitional unfolding of `ProbabilityTheory.binaryOffspringMeasure`. -/
theorem binaryOffspringMeasure_def (p₀ p₁ p₂ : ℝ) :
    binaryOffspringMeasure p₀ p₁ p₂ =
      ENNReal.ofReal p₀ • Measure.dirac 0 +
        ENNReal.ofReal p₁ • Measure.dirac 1 +
        ENNReal.ofReal p₂ • Measure.dirac 2 := rfl

/-- Evaluation of `ProbabilityTheory.binaryOffspringMeasure` on a set $A \subseteq \mathbb{N}$. -/
@[simp, grind =]
theorem binaryOffspringMeasure_apply (p₀ p₁ p₂ : ℝ) (A : Set ℕ) :
    binaryOffspringMeasure p₀ p₁ p₂ A =
      ENNReal.ofReal p₀ * A.indicator 1 0 +
        ENNReal.ofReal p₁ * A.indicator 1 1 +
        ENNReal.ofReal p₂ * A.indicator 1 2 := by
  simp [binaryOffspringMeasure_def]

/-- When $p_0, p_1, p_2 \ge 0$ and $p_0 + p_1 + p_2 = 1$,
`ProbabilityTheory.binaryOffspringMeasure` is a probability measure on $\mathbb{N}$. -/
theorem isProbabilityMeasure_binaryOffspringMeasure {p₀ p₁ p₂ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) (hsum : p₀ + p₁ + p₂ = 1) :
    IsProbabilityMeasure (binaryOffspringMeasure p₀ p₁ p₂) where
  measure_univ := by
    rw [binaryOffspringMeasure_apply]
    simp only [indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add hp₀ hp₁, ← ENNReal.ofReal_add (add_nonneg hp₀ hp₁) hp₂, hsum,
      ENNReal.ofReal_one]

/-- Every `ProbabilityTheory.binaryOffspringMeasure` is a finite measure on $\mathbb{N}$. -/
instance instIsFiniteMeasureBinaryOffspringMeasure (p₀ p₁ p₂ : ℝ) :
    IsFiniteMeasure (binaryOffspringMeasure p₀ p₁ p₂) where
  measure_univ_lt_top := by
    rw [binaryOffspringMeasure_apply]
    simp only [indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩,
        ENNReal.ofReal_lt_top⟩

/-- The heavy-tailed telescoping measure $\mu_{\mathrm{tail}} = \sum_{k=0}^\infty
\frac{1}{(k + 1)(k + 2)}\,\delta_k$ on $\mathbb{N}$. -/
def heavyTailOffspringMeasure : Measure ℕ :=
  Measure.sum fun k : ℕ ↦ ENNReal.ofReal (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) • Measure.dirac k

/-- Definitional unfolding of `ProbabilityTheory.heavyTailOffspringMeasure`. -/
theorem heavyTailOffspringMeasure_def :
    heavyTailOffspringMeasure =
      Measure.sum fun k : ℕ ↦
        ENNReal.ofReal (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) • Measure.dirac k := rfl

/-- Singleton evaluation of `ProbabilityTheory.heavyTailOffspringMeasure`. -/
@[simp, grind =]
theorem heavyTailOffspringMeasure_singleton (k : ℕ) :
    heavyTailOffspringMeasure {k} = ENNReal.ofReal (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
  rw [heavyTailOffspringMeasure_def, Measure.sum_apply _ (measurableSet_singleton k),
    tsum_eq_single k]
  · simp [Measure.dirac_apply_of_mem (mem_singleton k)]
  · intro j hjk
    simp [Measure.dirac_apply' _ (measurableSet_singleton k), Ne.symm hjk]

/-- Real singleton evaluation of `ProbabilityTheory.heavyTailOffspringMeasure`. -/
@[simp, grind =]
theorem heavyTailOffspringMeasure_real_singleton (k : ℕ) :
    heavyTailOffspringMeasure.real {k} = 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  rw [Measure.real, heavyTailOffspringMeasure_singleton, ENNReal.toReal_ofReal (by positivity)]

/-- On $[-1, 1]$, the probability generating function of an $m$-fold convolution power of a
probability measure $\mu$ on $\mathbb{N}$ equals $(G_\mu(s))^m$. -/
theorem pgf_convolutionPower_of_abs_le_one (μ : Measure ℕ) [IsProbabilityMeasure μ] (m : ℕ)
    {s : ℝ} (hs : |s| ≤ 1) :
    TauCeti.Probability.pgf id (μ.convolutionPower m) s = (TauCeti.Probability.pgf id μ s) ^ m := by
  induction m with
  | zero => simp [TauCeti.Probability.pgf_def]
  | succ m ih =>
    rw [Measure.convolutionPower_succ, Measure.pgf_conv_of_abs_le_one _ _ hs, ih, pow_succ]

/-- For a probability measure $\mu$ on $\mathbb{N}$ and $|s| \le 1$, $|G_\mu(s)| \le 1$. -/
theorem abs_pgf_le_one (μ : Measure ℕ) [IsProbabilityMeasure μ] {s : ℝ} (hs : |s| ≤ 1) :
    |TauCeti.Probability.pgf id μ s| ≤ 1 := by
  rw [TauCeti.Probability.pgf_def, ← Real.norm_eq_abs]
  have hb : ∀ k : ℕ, ‖s ^ (id k)‖ ≤ (1 : ℝ) := fun k ↦ by
    simpa only [Real.norm_eq_abs, abs_pow, id_eq] using pow_le_one₀ (abs_nonneg s) hs
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (C := (1 : ℝ)) (Eventually.of_forall hb)

/-- Generating-function composition for compound random sums: for probability measures $\nu, \mu$
on $\mathbb{N}$ and $s \in [-1, 1]$, $G_{\mathcal{C}(\nu, \mu)}(s) = G_\nu(G_\mu(s))$. -/
theorem pgf_compoundRandomSumMeasure (ν μ : Measure ℕ) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    TauCeti.Probability.pgf id (compoundRandomSumMeasure ν μ) s =
      TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ s) := by
  have habs : |s| ≤ 1 := abs_le.mpr hs
  have hint : Integrable (fun k : ℕ ↦ s ^ (id k)) (compoundRandomSumMeasure ν μ) :=
    TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id habs
  rw [TauCeti.Probability.pgf_def, compoundRandomSumMeasure_def,
    Measure.integral_bind (measurable_of_countable _).aemeasurable hint]
  have hterm : ∀ m : ℕ, (∫ k : ℕ, s ^ (id k) ∂μ.convolutionPower m) =
      (TauCeti.Probability.pgf id μ s) ^ (id m) := fun m ↦ by
    rw [← TauCeti.Probability.pgf_def, pgf_convolutionPower_of_abs_le_one μ m habs, id_eq]
  simp_rw [hterm, ← TauCeti.Probability.pgf_def]

/-- Functional iteration identity for the generation-$n$ single-ancestor descendant generating
function: for any probability measure $\mu$ on $\mathbb{N}$, $n \in \mathbb{N}$, and
$s \in [-1, 1]$, $G_{\nu_n(\mu)}(s) = G_\mu^{\circ n}(s)$. -/
theorem pgf_gwDescendantMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    TauCeti.Probability.pgf id (gwDescendantMeasure μ n) s =
      (TauCeti.Probability.pgf id μ)^[n] s := by
  induction n generalizing s with
  | zero => simp [TauCeti.Probability.pgf_def]
  | succ n ih =>
    have hmem : TauCeti.Probability.pgf id μ s ∈ Icc (-1 : ℝ) 1 :=
      abs_le.mp (abs_pgf_le_one μ (abs_le.mpr hs))
    rw [gwDescendantMeasure_succ, pgf_compoundRandomSumMeasure _ _ hs,
      Function.iterate_succ_apply, ih hmem]

/-- Generating function of the $n$-step Galton–Watson transition law starting from $i$ ancestors:
for any probability measure $\mu$ on $\mathbb{N}$, $i, n \in \mathbb{N}$, and $s \in [-1, 1]$,
$G_{P_n(\mu, i)}(s) = (G_\mu^{\circ n}(s))^i$. -/
theorem pgf_gwTransitionMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ] (i n : ℕ) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    TauCeti.Probability.pgf id (gwTransitionMeasure μ i n) s =
      ((TauCeti.Probability.pgf id μ)^[n] s) ^ i := by
  rw [gwTransitionMeasure_eq_convolutionPower_gwDescendantMeasure,
    pgf_convolutionPower_of_abs_le_one _ i (abs_le.mpr hs), pgf_gwDescendantMeasure μ n hs]

private lemma integral_binaryOffspringMeasure {p₀ p₁ p₂ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) (f : ℕ → ℝ) :
    ∫ k : ℕ, f k ∂binaryOffspringMeasure p₀ p₁ p₂ = p₀ * f 0 + p₁ * f 1 + p₂ * f 2 := by
  have hi0 : Integrable f (ENNReal.ofReal p₀ • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi1 : Integrable f (ENNReal.ofReal p₁ • Measure.dirac 1) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi2 : Integrable f (ENNReal.ofReal p₂ • Measure.dirac 2) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [binaryOffspringMeasure_def, integral_add_measure (hi0.add_measure hi1) hi2,
    integral_add_measure hi0 hi1]
  simp [integral_smul_measure, ENNReal.toReal_ofReal hp₀, ENNReal.toReal_ofReal hp₁,
    ENNReal.toReal_ofReal hp₂]

/-- Quadratic probability generating function of `ProbabilityTheory.binaryOffspringMeasure`:
for all $p_0, p_1, p_2 \ge 0$ and $s \in \mathbb{R}$,
$G_{\pi_{p_0, p_1, p_2}}(s) = p_0 + p_1 s + p_2 s^2$. -/
@[simp, grind =]
theorem pgf_binaryOffspringMeasure {p₀ p₁ p₂ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (s : ℝ) :
    TauCeti.Probability.pgf id (binaryOffspringMeasure p₀ p₁ p₂) s =
      p₀ + p₁ * s + p₂ * s ^ 2 := by
  rw [TauCeti.Probability.pgf_def, integral_binaryOffspringMeasure hp₀ hp₁ hp₂]
  simp

end GeneratingFunctions

/-! ### 3. Offspring mean, criticality regimes, and first-moment propagation -/

section MomentsAndCriticality

/-- The offspring mean $m(\mu) = \int_{\mathbb{N}} k\,\mathrm{d}\mu(k) \in \mathbb{R}$ of a measure
$\mu$ on $\mathbb{N}$. -/
def offspringMean (μ : Measure ℕ) : ℝ :=
  ∫ k : ℕ, (k : ℝ) ∂μ

/-- Definitional unfolding of `ProbabilityTheory.offspringMean`. -/
theorem offspringMean_def (μ : Measure ℕ) :
    offspringMean μ = ∫ k : ℕ, (k : ℝ) ∂μ := rfl

/-- The offspring mean of the zero measure is $0$. -/
@[simp, grind =]
theorem offspringMean_zero : offspringMean 0 = 0 := by
  simp [offspringMean_def]

/-- The offspring mean of a Dirac point mass $\delta_m$ is $m$. -/
@[simp, grind =]
theorem offspringMean_dirac (m : ℕ) : offspringMean (Measure.dirac m) = m := by
  simp [offspringMean_def]

/-- For every measure $\mu$ on $\mathbb{N}$, the Bochner integral `ProbabilityTheory.offspringMean`
is nonnegative. -/
theorem offspringMean_nonneg (μ : Measure ℕ) : 0 ≤ offspringMean μ :=
  integral_nonneg fun k ↦ Nat.cast_nonneg k

/-- Predicate class asserting that $\mu$ is a finite-mean offspring law on $\mathbb{N}$: $\mu$ is a
probability measure on $\mathbb{N}$ and $k \mapsto (k : \mathbb{R})$ is $\mu$-integrable. -/
class HasFiniteOffspringMean (μ : Measure ℕ) : Prop where
  /-- Underlying probability-measure property of a finite-mean offspring law. -/
  toIsProbabilityMeasure : IsProbabilityMeasure μ
  /-- Bochner integrability of $k \mapsto (k : \mathbb{R})$ with respect to $\mu$. -/
  integrable_natCast : Integrable (fun k : ℕ ↦ (k : ℝ)) μ

attribute [instance] HasFiniteOffspringMean.toIsProbabilityMeasure

/-- Characterization of `ProbabilityTheory.HasFiniteOffspringMean`. -/
@[simp, grind =]
theorem hasFiniteOffspringMean_iff (μ : Measure ℕ) :
    HasFiniteOffspringMean μ ↔
      IsProbabilityMeasure μ ∧ Integrable (fun k : ℕ ↦ (k : ℝ)) μ :=
  ⟨fun h ↦ ⟨h.toIsProbabilityMeasure, h.integrable_natCast⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Every Dirac point mass $\delta_m$ on $\mathbb{N}$ has finite offspring mean. -/
instance instHasFiniteOffspringMeanDirac (m : ℕ) :
    HasFiniteOffspringMean (Measure.dirac m) where
  toIsProbabilityMeasure := inferInstance
  integrable_natCast := integrable_dirac (by simp)

/-- Predicate class asserting that $\mu$ is a subcritical finite-mean offspring law
($m(\mu) < 1$). -/
class IsSubcriticalOffspring (μ : Measure ℕ) : Prop where
  /-- Underlying finite-mean property. -/
  toHasFiniteOffspringMean : HasFiniteOffspringMean μ
  /-- Subcritical mean inequality $m(\mu) < 1$. -/
  offspringMean_lt_one : offspringMean μ < 1

attribute [instance] IsSubcriticalOffspring.toHasFiniteOffspringMean

/-- Characterization of `ProbabilityTheory.IsSubcriticalOffspring`. -/
@[simp, grind =]
theorem isSubcriticalOffspring_iff (μ : Measure ℕ) :
    IsSubcriticalOffspring μ ↔ HasFiniteOffspringMean μ ∧ offspringMean μ < 1 :=
  ⟨fun h ↦ ⟨h.toHasFiniteOffspringMean, h.offspringMean_lt_one⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Predicate class asserting that $\mu$ is a critical finite-mean offspring law ($m(\mu) = 1$). -/
class IsCriticalOffspring (μ : Measure ℕ) : Prop where
  /-- Underlying finite-mean property. -/
  toHasFiniteOffspringMean : HasFiniteOffspringMean μ
  /-- Critical mean identity $m(\mu) = 1$. -/
  offspringMean_eq_one : offspringMean μ = 1

attribute [instance] IsCriticalOffspring.toHasFiniteOffspringMean

/-- Characterization of `ProbabilityTheory.IsCriticalOffspring`. -/
@[simp, grind =]
theorem isCriticalOffspring_iff (μ : Measure ℕ) :
    IsCriticalOffspring μ ↔ HasFiniteOffspringMean μ ∧ offspringMean μ = 1 :=
  ⟨fun h ↦ ⟨h.toHasFiniteOffspringMean, h.offspringMean_eq_one⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Predicate class asserting that $\mu$ is a supercritical finite-mean offspring law
($1 < m(\mu)$). -/
class IsSupercriticalOffspring (μ : Measure ℕ) : Prop where
  /-- Underlying finite-mean property. -/
  toHasFiniteOffspringMean : HasFiniteOffspringMean μ
  /-- Supercritical mean inequality $1 < m(\mu)$. -/
  one_lt_offspringMean : 1 < offspringMean μ

attribute [instance] IsSupercriticalOffspring.toHasFiniteOffspringMean

/-- Characterization of `ProbabilityTheory.IsSupercriticalOffspring`. -/
@[simp, grind =]
theorem isSupercriticalOffspring_iff (μ : Measure ℕ) :
    IsSupercriticalOffspring μ ↔ HasFiniteOffspringMean μ ∧ 1 < offspringMean μ :=
  ⟨fun h ↦ ⟨h.toHasFiniteOffspringMean, h.one_lt_offspringMean⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Closure of `ProbabilityTheory.HasFiniteOffspringMean` under additive convolution powers. -/
instance instHasFiniteOffspringMeanConvolutionPower (μ : Measure ℕ) [hμ : HasFiniteOffspringMean μ]
    (n : ℕ) : HasFiniteOffspringMean (μ.convolutionPower n) where
  toIsProbabilityMeasure := inferInstance
  integrable_natCast := by
    let f : ℕ →+ ℝ := Nat.castAddMonoidHom ℝ
    have hf : Measurable f := measurable_of_countable f
    have hmap : Integrable id (μ.map f) :=
      (integrable_map_measure aestronglyMeasurable_id hf.aemeasurable).mpr hμ.integrable_natCast
    have hpow : Integrable id ((μ.convolutionPower n).map f) := by
      rw [Measure.map_convolutionPower μ f hf n]
      exact Measure.integrable_id_convolutionPower hmap n
    exact (integrable_map_measure aestronglyMeasurable_id hf.aemeasurable).mp hpow

/-- First moment of an $n$-fold additive convolution power: $m(\mu^{\ast n}) = n\,m(\mu)$. -/
theorem offspringMean_convolutionPower (μ : Measure ℕ) [hμ : HasFiniteOffspringMean μ] (n : ℕ) :
    offspringMean (μ.convolutionPower n) = (n : ℝ) * offspringMean μ := by
  let f : ℕ →+ ℝ := Nat.castAddMonoidHom ℝ
  have hf : Measurable f := measurable_of_countable f
  have hmap : Integrable id (μ.map f) :=
    (integrable_map_measure aestronglyMeasurable_id hf.aemeasurable).mpr hμ.integrable_natCast
  have hid : (fun k : ℕ ↦ (k : ℝ)) = fun k : ℕ ↦ id (f k) := rfl
  rw [offspringMean_def, offspringMean_def, hid,
    ← integral_map hf.aemeasurable aestronglyMeasurable_id,
    ← integral_map hf.aemeasurable aestronglyMeasurable_id,
    Measure.map_convolutionPower μ f hf n]
  simpa only [id_def, nsmul_eq_mul] using Measure.integral_id_convolutionPower hmap n

/-- Closure of `ProbabilityTheory.HasFiniteOffspringMean` under
`ProbabilityTheory.compoundRandomSumMeasure`. -/
instance instHasFiniteOffspringMeanCompoundRandomSumMeasure (ν μ : Measure ℕ)
    [hν : HasFiniteOffspringMean ν] [hμ : HasFiniteOffspringMean μ] :
    HasFiniteOffspringMean (compoundRandomSumMeasure ν μ) where
  toIsProbabilityMeasure := inferInstance
  integrable_natCast := by
    rw [compoundRandomSumMeasure_def, Measure.integrable_bind_iff
      (measurable_of_countable _).aemeasurable (by fun_prop)]
    refine ⟨Eventually.of_forall fun m ↦
      (instHasFiniteOffspringMeanConvolutionPower μ m).integrable_natCast, ?_⟩
    have hnorm : (fun m : ℕ ↦ ∫ k : ℕ, ‖(k : ℝ)‖ ∂μ.convolutionPower m) =
        fun m : ℕ ↦ (m : ℝ) * offspringMean μ := by
      funext m
      have hcongr : (fun k : ℕ ↦ ‖(k : ℝ)‖) = fun k : ℕ ↦ (k : ℝ) := by funext k; simp
      rw [hcongr, ← offspringMean_def, offspringMean_convolutionPower μ m]
    rw [hnorm]
    exact hν.integrable_natCast.mul_const _

/-- Wald's identity for `ProbabilityTheory.compoundRandomSumMeasure`:
$m(\mathcal{C}(\nu, \mu)) = m(\nu)\,m(\mu)$. -/
theorem offspringMean_compoundRandomSumMeasure (ν μ : Measure ℕ)
    [HasFiniteOffspringMean ν] [HasFiniteOffspringMean μ] :
    offspringMean (compoundRandomSumMeasure ν μ) = offspringMean ν * offspringMean μ := by
  have hint := (instHasFiniteOffspringMeanCompoundRandomSumMeasure ν μ).integrable_natCast
  rw [offspringMean_def, compoundRandomSumMeasure_def,
    Measure.integral_bind (measurable_of_countable _).aemeasurable hint]
  simp_rw [← offspringMean_def, offspringMean_convolutionPower μ, integral_mul_const]
  rw [← offspringMean_def]

/-- Closure of `ProbabilityTheory.HasFiniteOffspringMean` under
`ProbabilityTheory.gwDescendantMeasure`. -/
instance instHasFiniteOffspringMeanGwDescendantMeasure (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (n : ℕ) : HasFiniteOffspringMean (gwDescendantMeasure μ n) := by
  induction n with
  | zero => rw [gwDescendantMeasure_zero]; infer_instance
  | succ n ih => rw [gwDescendantMeasure_succ]; infer_instance

/-- Closure of `ProbabilityTheory.HasFiniteOffspringMean` under
`ProbabilityTheory.gwTransitionMeasure`. -/
instance instHasFiniteOffspringMeanGwTransitionMeasure (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (i n : ℕ) : HasFiniteOffspringMean (gwTransitionMeasure μ i n) := by
  rw [gwTransitionMeasure_eq_convolutionPower_gwDescendantMeasure]
  infer_instance

/-- First-moment propagation for single-ancestor descendant laws:
$m(\nu_n(\mu)) = m(\mu)^n$. -/
theorem offspringMean_gwDescendantMeasure (μ : Measure ℕ) [HasFiniteOffspringMean μ] (n : ℕ) :
    offspringMean (gwDescendantMeasure μ n) = (offspringMean μ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [gwDescendantMeasure_succ, offspringMean_compoundRandomSumMeasure, ih, pow_succ]

/-- First-moment propagation for $i$-ancestor Galton–Watson transition laws:
$m(P_n(\mu, i)) = i\,m(\mu)^n$. -/
theorem offspringMean_gwTransitionMeasure (μ : Measure ℕ) [HasFiniteOffspringMean μ] (i n : ℕ) :
    offspringMean (gwTransitionMeasure μ i n) = (i : ℝ) * (offspringMean μ) ^ n := by
  rw [gwTransitionMeasure_eq_convolutionPower_gwDescendantMeasure, offspringMean_convolutionPower,
    offspringMean_gwDescendantMeasure]

/-- For $p_0, p_1, p_2 \ge 0$, the offspring mean of `ProbabilityTheory.binaryOffspringMeasure`
equals $p_1 + 2 p_2$. -/
@[simp, grind =]
theorem offspringMean_binaryOffspringMeasure {p₀ p₁ p₂ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) :
    offspringMean (binaryOffspringMeasure p₀ p₁ p₂) = p₁ + 2 * p₂ := by
  rw [offspringMean_def, integral_binaryOffspringMeasure hp₀ hp₁ hp₂]
  norm_num
  ring

/-- When $p_0, p_1, p_2 \ge 0$ and $p_0 + p_1 + p_2 = 1$,
`ProbabilityTheory.binaryOffspringMeasure` is a finite-mean offspring law. -/
theorem hasFiniteOffspringMean_binaryOffspringMeasure {p₀ p₁ p₂ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) (hsum : p₀ + p₁ + p₂ = 1) :
    HasFiniteOffspringMean (binaryOffspringMeasure p₀ p₁ p₂) where
  toIsProbabilityMeasure := isProbabilityMeasure_binaryOffspringMeasure hp₀ hp₁ hp₂ hsum
  integrable_natCast := by
    rw [binaryOffspringMeasure_def]
    exact (((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- Subcriticality criterion for `ProbabilityTheory.binaryOffspringMeasure` when $p_0, p_1, p_2 \ge
0$, $p_0 + p_1 + p_2 = 1$, and $p_1 + 2 p_2 < 1$. -/
theorem isSubcriticalOffspring_binaryOffspringMeasure {p₀ p₁ p₂ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) (hsum : p₀ + p₁ + p₂ = 1) (hlt : p₁ + 2 * p₂ < 1) :
    IsSubcriticalOffspring (binaryOffspringMeasure p₀ p₁ p₂) where
  toHasFiniteOffspringMean := hasFiniteOffspringMean_binaryOffspringMeasure hp₀ hp₁ hp₂ hsum
  offspringMean_lt_one := by rwa [offspringMean_binaryOffspringMeasure hp₀ hp₁ hp₂]

/-- Criticality criterion for `ProbabilityTheory.binaryOffspringMeasure` when $p_0, p_1, p_2 \ge
0$, $p_0 + p_1 + p_2 = 1$, and $p_1 + 2 p_2 = 1$. -/
theorem isCriticalOffspring_binaryOffspringMeasure {p₀ p₁ p₂ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) (hsum : p₀ + p₁ + p₂ = 1) (heq : p₁ + 2 * p₂ = 1) :
    IsCriticalOffspring (binaryOffspringMeasure p₀ p₁ p₂) where
  toHasFiniteOffspringMean := hasFiniteOffspringMean_binaryOffspringMeasure hp₀ hp₁ hp₂ hsum
  offspringMean_eq_one := by rwa [offspringMean_binaryOffspringMeasure hp₀ hp₁ hp₂]

/-- Supercriticality criterion for `ProbabilityTheory.binaryOffspringMeasure` when $p_0, p_1, p_2
\ge 0$, $p_0 + p_1 + p_2 = 1$, and $1 < p_1 + 2 p_2$. -/
theorem isSupercriticalOffspring_binaryOffspringMeasure {p₀ p₁ p₂ : ℝ} (hp₀ : 0 ≤ p₀)
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hsum : p₀ + p₁ + p₂ = 1) (hgt : 1 < p₁ + 2 * p₂) :
    IsSupercriticalOffspring (binaryOffspringMeasure p₀ p₁ p₂) where
  toHasFiniteOffspringMean := hasFiniteOffspringMean_binaryOffspringMeasure hp₀ hp₁ hp₂ hsum
  one_lt_offspringMean := by rwa [offspringMean_binaryOffspringMeasure hp₀ hp₁ hp₂]

private lemma hasSum_heavyTail_weights :
    HasSum (fun k : ℕ ↦ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by positivity]
  have hterm : ∀ k : ℕ, 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
      1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1) := fun k ↦ by
    push_cast
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp [h1, h2]
    ring
  simp_rw [hterm, Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1))]
  simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- The heavy-tailed telescoping measure $\mu_{\mathrm{tail}}$ is a probability measure on
$\mathbb{N}$. -/
instance instIsProbabilityMeasureHeavyTailOffspringMeasure :
    IsProbabilityMeasure heavyTailOffspringMeasure where
  measure_univ := by
    rw [heavyTailOffspringMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hasSum_heavyTail_weights.summable,
      hasSum_heavyTail_weights.tsum_eq, ENNReal.ofReal_one]

/-- The heavy-tailed telescoping probability measure $\mu_{\mathrm{tail}}$ does not have finite
offspring mean. -/
theorem not_hasFiniteOffspringMean_heavyTailOffspringMeasure :
    ¬ HasFiniteOffspringMean heavyTailOffspringMeasure := by
  intro h
  have hsum : Summable (fun k : ℕ ↦ heavyTailOffspringMeasure.real {k} * ‖(k : ℝ)‖) :=
    summable_measureReal_mul_norm_of_integrable h.integrable_natCast
  have hshift : Summable (fun k : ℕ ↦
      heavyTailOffspringMeasure.real {k + 1} * ‖((k + 1 : ℕ) : ℝ)‖) :=
    (summable_nat_add_iff 1).mpr hsum
  have hhar : Summable (fun k : ℕ ↦ (1 / 3 : ℝ) * (((k + 3 : ℕ) : ℝ)⁻¹)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hshift
    rw [heavyTailOffspringMeasure_real_singleton (k + 1), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hpos1 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hpos2 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
    push_cast
    rw [← one_div]
    field_simp [hpos1.ne', hpos2.ne']
    nlinarith
  have hhar2 : Summable (fun k : ℕ ↦ ((k + 3 : ℕ) : ℝ)⁻¹) := by simpa using hhar.mul_left 3
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 3).mp hhar2)

/-! ### 4. Non-vacuity and non-tautology witnesses -/

/-- Non-vacuity and non-tautology witnesses for `ProbabilityTheory.HasFiniteOffspringMean` among
probability measures on $\mathbb{N}$. -/
theorem exists_hasFiniteOffspringMean_and_not :
    (∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧ HasFiniteOffspringMean μ) ∧
      (∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧ ¬ HasFiniteOffspringMean μ) :=
  ⟨⟨binaryOffspringMeasure (1 / 2) 0 (1 / 2),
      isProbabilityMeasure_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by ring),
      hasFiniteOffspringMean_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by ring)⟩,
    ⟨heavyTailOffspringMeasure, inferInstance,
      not_hasFiniteOffspringMean_heavyTailOffspringMeasure⟩⟩

/-- Non-vacuity and non-tautology witnesses for `ProbabilityTheory.IsSubcriticalOffspring` on
`binaryOffspringMeasure`. -/
theorem exists_isSubcriticalOffspring_and_not :
    (∃ μ : Measure ℕ, IsSubcriticalOffspring μ) ∧
      (∃ μ : Measure ℕ, HasFiniteOffspringMean μ ∧ ¬ IsSubcriticalOffspring μ) :=
  ⟨⟨binaryOffspringMeasure (3 / 4) 0 (1 / 4),
      isSubcriticalOffspring_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by ring)
        (by norm_num)⟩,
    ⟨binaryOffspringMeasure (1 / 2) 0 (1 / 2),
      hasFiniteOffspringMean_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by ring),
      fun h ↦ by
        have hlt := h.offspringMean_lt_one
        rw [offspringMean_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num)] at hlt
        norm_num at hlt⟩⟩

/-- Non-vacuity and non-tautology witnesses for `ProbabilityTheory.IsCriticalOffspring` on
`binaryOffspringMeasure`. -/
theorem exists_isCriticalOffspring_and_not :
    (∃ μ : Measure ℕ, IsCriticalOffspring μ) ∧
      (∃ μ : Measure ℕ, HasFiniteOffspringMean μ ∧ ¬ IsCriticalOffspring μ) :=
  ⟨⟨binaryOffspringMeasure (1 / 2) 0 (1 / 2),
      isCriticalOffspring_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by ring)
        (by norm_num)⟩,
    ⟨binaryOffspringMeasure (3 / 4) 0 (1 / 4),
      hasFiniteOffspringMean_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by ring),
      fun h ↦ by
        have heq := h.offspringMean_eq_one
        rw [offspringMean_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num)] at heq
        norm_num at heq⟩⟩

/-- Non-vacuity and non-tautology witnesses for `ProbabilityTheory.IsSupercriticalOffspring` on
`binaryOffspringMeasure`. -/
theorem exists_isSupercriticalOffspring_and_not :
    (∃ μ : Measure ℕ, IsSupercriticalOffspring μ) ∧
      (∃ μ : Measure ℕ, HasFiniteOffspringMean μ ∧ ¬ IsSupercriticalOffspring μ) :=
  ⟨⟨binaryOffspringMeasure (1 / 4) 0 (3 / 4),
      isSupercriticalOffspring_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by ring)
        (by norm_num)⟩,
    ⟨binaryOffspringMeasure (1 / 2) 0 (1 / 2),
      hasFiniteOffspringMean_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by ring),
      fun h ↦ by
        have hgt := h.one_lt_offspringMean
        rw [offspringMean_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num)] at hgt
        norm_num at hgt⟩⟩

end MomentsAndCriticality

end ProbabilityTheory
