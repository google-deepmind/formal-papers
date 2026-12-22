module

public import PaperLib.Probability.Kernel.Mixture
public import PaperLib.Probability.MarkovProcess.PoissonSemigroup
public import TauCeti.Probability.Kernel.Invariance
public import TauCeti.Probability.MarkovChain.Examples.Cycle

import TauCeti.Probability.MarkovChain.Equilibrium

/-!
# Lazy Transition Kernels: Stationarity, Reversibility, and Aperiodicity

For a transition kernel $\kappa$ on a measurable space $S$ and $\alpha \in \mathbb{R}$, the
$\alpha$-lazy kernel $\kappa_{\mathrm{lazy},\alpha} = \alpha\,\mathrm{id} + (1 - \alpha)\,\kappa$
mixes `ProbabilityTheory.Kernel.id` with $\kappa$ via `ProbabilityTheory.binaryMixtureKernel`. For
$\alpha \in (0, 1)$, lazy damping injects positive one-step holding probability at every state,
eliminating periodicity while preserving stationary measures, detailed balance (reversibility),
reachability, and counting-measure irreducibility.

## Main declarations

- `ProbabilityTheory.Kernel.lazyKernel`, `ProbabilityTheory.Kernel.stdLazyKernel`: the
  $\alpha$-lazy and $\frac{1}{2}$-lazy kernels, with set/singleton evaluation, boundary, Lebesgue
  integral, and `ProbabilityTheory.markovStepOp` expectation formulas.
- `ProbabilityTheory.Kernel.isMarkovKernel_lazyKernel`,
  `ProbabilityTheory.Kernel.instIsFiniteKernelLazyKernel`,
  `ProbabilityTheory.Kernel.instIsSFiniteKernelLazyKernel`: Markov, finite, and s-finite closure.
- `ProbabilityTheory.Kernel.invariant_lazyKernel_iff`,
  `ProbabilityTheory.Kernel.isReversible_lazyKernel_iff`,
  `ProbabilityTheory.Kernel.invariant_lazyKernel_iff_of_sigmaFinite`,
  `ProbabilityTheory.Kernel.isReversible_lazyKernel_iff_of_sigmaFinite`: preservation and exact
  $\alpha < 1$ characterizations of invariant and reversible measures.
- `ProbabilityTheory.Kernel.lazyKernel_pow_apply`,
  `ProbabilityTheory.Kernel.lazyKernel_pow_apply_set`: binomial expansion of $n$-step powers.
- `ProbabilityTheory.Kernel.isAperiodic_lazyKernel`,
  `ProbabilityTheory.Kernel.reaches_lazyKernel_iff`,
  `ProbabilityTheory.Kernel.communicates_lazyKernel_iff`,
  `ProbabilityTheory.Kernel.isIrreducible_count_lazyKernel_iff`: aperiodicity and
  reachability/communication/irreducibility equivalences.
- `ProbabilityTheory.Kernel.not_isAperiodic_cycleKernel_two`,
  `ProbabilityTheory.Kernel.isAperiodic_stdLazyKernel_cycleKernel_two`,
  `ProbabilityTheory.Kernel.tendsto_tvDist_stdLazyKernel_cycleKernel_two`,
  `ProbabilityTheory.Kernel.invariant_lazyKernel_one_dirac_and_not_invariant_cycleKernel_two`:
  non-vacuity and $\alpha < 1$ sharpness witnesses on `Fin 2`.

## References

* Kazuki Okamura, *Asymptotic estimates for multiple point ranges of transient random walks on
  graphs*, arXiv:2606.00648 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory.Kernel

section DefinitionsAndIntegrals

variable {S : Type*} [MeasurableSpace S]

/-- The $\alpha$-lazy kernel $\kappa_{\mathrm{lazy},\alpha} = \alpha\,\mathrm{id} +
(1 - \alpha)\,\kappa$, via `ProbabilityTheory.binaryMixtureKernel` and `Kernel.id`. -/
noncomputable def lazyKernel (κ : Kernel S S) (α : ℝ) : Kernel S S :=
  ProbabilityTheory.binaryMixtureKernel α Kernel.id κ

/-- Definitional unfolding of `ProbabilityTheory.Kernel.lazyKernel`. -/
lemma lazyKernel_def (κ : Kernel S S) (α : ℝ) :
    κ.lazyKernel α = ProbabilityTheory.binaryMixtureKernel α Kernel.id κ := rfl

/-- The standard lazy kernel $\kappa_{\mathrm{lazy}} = \frac{1}{2}\,\mathrm{id} +
\frac{1}{2}\,\kappa$ on $S$. -/
noncomputable def stdLazyKernel (κ : Kernel S S) : Kernel S S := κ.lazyKernel (1 / 2)

/-- Definitional unfolding of `ProbabilityTheory.Kernel.stdLazyKernel`. -/
lemma stdLazyKernel_def (κ : Kernel S S) : κ.stdLazyKernel = κ.lazyKernel (1 / 2) := rfl

/-- Pointwise measure evaluation of `ProbabilityTheory.Kernel.lazyKernel`. -/
@[simp, grind =]
lemma lazyKernel_apply (κ : Kernel S S) (α : ℝ) (x : S) :
    κ.lazyKernel α x = ENNReal.ofReal α • Measure.dirac x + ENNReal.ofReal (1 - α) • κ x := by
  rw [lazyKernel_def, binaryMixtureKernel_apply, binaryMixtureMeasure_def, Kernel.id_apply]

/-- Set evaluation of `ProbabilityTheory.Kernel.lazyKernel` on an arbitrary $A \subseteq S$. -/
lemma lazyKernel_apply_set (κ : Kernel S S) (α : ℝ) (x : S) (A : Set S) :
    κ.lazyKernel α x A = ENNReal.ofReal α * Measure.dirac x A + ENNReal.ofReal (1 - α) * κ x A := by
  simp [lazyKernel_apply]

/-- Pointwise measure evaluation of `ProbabilityTheory.Kernel.stdLazyKernel`. -/
@[simp, grind =]
lemma stdLazyKernel_apply (κ : Kernel S S) (x : S) :
    κ.stdLazyKernel x = (1 / 2 : ℝ≥0∞) • Measure.dirac x + (1 / 2 : ℝ≥0∞) • κ x := by
  rw [stdLazyKernel_def, lazyKernel_apply, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring,
    ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-- Set evaluation of `ProbabilityTheory.Kernel.stdLazyKernel` on an arbitrary $A \subseteq S$. -/
lemma stdLazyKernel_apply_set (κ : Kernel S S) (x : S) (A : Set S) :
    κ.stdLazyKernel x A = (1 / 2 : ℝ≥0∞) * Measure.dirac x A + (1 / 2 : ℝ≥0∞) * κ x A := by
  simp [stdLazyKernel_apply]

/-- Singleton evaluation of `ProbabilityTheory.Kernel.lazyKernel` under measurable singletons. -/
lemma lazyKernel_apply_singleton [MeasurableSingletonClass S] (κ : Kernel S S) (α : ℝ)
    (x y : S) [Decidable (x = y)] :
    κ.lazyKernel α x {y} =
      (if x = y then ENNReal.ofReal α else 0) + ENNReal.ofReal (1 - α) * κ x {y} := by
  rw [lazyKernel_apply_set, Measure.dirac_apply]
  split_ifs with hxy
  · rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr hxy), Pi.one_apply, mul_one]
  · rw [Set.indicator_of_notMem (fun h ↦ hxy (Set.mem_singleton_iff.mp h)), mul_zero]

/-- Diagonal singleton evaluation $\kappa_{\mathrm{lazy},\alpha}(x, \{x\})$ on any space. -/
lemma lazyKernel_apply_singleton_self (κ : Kernel S S) (α : ℝ) (x : S) :
    κ.lazyKernel α x {x} = ENNReal.ofReal α + ENNReal.ofReal (1 - α) * κ x {x} := by
  rw [lazyKernel_apply_set, Measure.dirac_apply_of_mem (Set.mem_singleton x), mul_one]

/-- Off-diagonal singleton evaluation $\kappa_{\mathrm{lazy},\alpha}(x, \{y\})$ for $x \ne y$. -/
lemma lazyKernel_apply_singleton_of_ne [MeasurableSingletonClass S] (κ : Kernel S S) (α : ℝ)
    {x y : S} (hxy : x ≠ y) :
    κ.lazyKernel α x {y} = ENNReal.ofReal (1 - α) * κ x {y} := by
  classical rw [lazyKernel_apply_singleton, ite_eq_right hxy, zero_add]

/-- Singleton evaluation of `ProbabilityTheory.Kernel.stdLazyKernel` under measurable singletons. -/
lemma stdLazyKernel_apply_singleton [MeasurableSingletonClass S] (κ : Kernel S S) (x y : S)
    [Decidable (x = y)] :
    κ.stdLazyKernel x {y} =
      (if x = y then (1 / 2 : ℝ≥0∞) else 0) + (1 / 2 : ℝ≥0∞) * κ x {y} := by
  rw [stdLazyKernel_def, lazyKernel_apply_singleton, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring,
    ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-- Diagonal singleton evaluation $\kappa_{\mathrm{lazy}}(x, \{x\})$ on any measurable space. -/
lemma stdLazyKernel_apply_singleton_self (κ : Kernel S S) (x : S) :
    κ.stdLazyKernel x {x} = (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) * κ x {x} := by
  rw [stdLazyKernel_apply_set, Measure.dirac_apply_of_mem (Set.mem_singleton x), mul_one]

/-- Off-diagonal singleton evaluation $\kappa_{\mathrm{lazy}}(x, \{y\})$ for $x \ne y$. -/
lemma stdLazyKernel_apply_singleton_of_ne [MeasurableSingletonClass S] (κ : Kernel S S)
    {x y : S} (hxy : x ≠ y) : κ.stdLazyKernel x {y} = (1 / 2 : ℝ≥0∞) * κ x {y} := by
  classical rw [stdLazyKernel_apply_singleton, ite_eq_right hxy, zero_add]

/-- At $\alpha = 0$, the lazy kernel coincides with the original kernel $\kappa$. -/
@[simp]
lemma lazyKernel_zero (κ : Kernel S S) : κ.lazyKernel 0 = κ := by ext x A; simp

/-- At $\alpha = 1$, the lazy kernel coincides with `ProbabilityTheory.Kernel.id`. -/
@[simp]
lemma lazyKernel_one (κ : Kernel S S) : κ.lazyKernel 1 = Kernel.id := by
  ext x A; simp [Kernel.id_apply]

/-- Lebesgue integral of a measurable nonnegative function against `lazyKernel`. -/
lemma lintegral_lazyKernel (κ : Kernel S S) (α : ℝ) (x : S) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(κ.lazyKernel α x) =
      ENNReal.ofReal α * f x + ENNReal.ofReal (1 - α) * ∫⁻ y, f y ∂(κ x) := by
  rw [lazyKernel_apply, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' x hf, smul_eq_mul, smul_eq_mul]

/-- Lebesgue integral of a measurable nonnegative function against `stdLazyKernel`. -/
lemma lintegral_stdLazyKernel (κ : Kernel S S) (x : S) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(κ.stdLazyKernel x) = (1 / 2 : ℝ≥0∞) * f x + (1 / 2 : ℝ≥0∞) * ∫⁻ y, f y ∂(κ x) := by
  rw [stdLazyKernel_def, lintegral_lazyKernel κ (1 / 2) x hf, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring,
    ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-- For $\alpha \in [0, 1]$ and measurable $f : S \to \mathbb{R}$ integrable for $\kappa(x, \cdot)$,
$(P_{\kappa_{\mathrm{lazy},\alpha}} f)(x) = \alpha f(x) + (1 - \alpha) (P_\kappa f)(x)$. -/
theorem markovStepOp_lazyKernel (κ : Kernel S S) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {f : S → ℝ} (hf : Measurable f) {x : S} (hint : Integrable f (κ x)) :
    markovStepOp (κ.lazyKernel α) f x = α * f x + (1 - α) * markovStepOp κ f x := by
  have h1 : Integrable f (ENNReal.ofReal α • Measure.dirac x) :=
    (integrable_dirac' hf.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal (1 - α) • κ x) := hint.smul_measure ENNReal.ofReal_ne_top
  rw [markovStepOp_apply, lazyKernel_apply, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, integral_dirac' f x hf.stronglyMeasurable, ENNReal.toReal_ofReal hα₀,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hα₁), smul_eq_mul, smul_eq_mul, ← markovStepOp_apply]

/-- For measurable $f : S \to \mathbb{R}$ integrable under $\kappa(x, \cdot)$,
$(P_{\kappa_{\mathrm{lazy}}} f)(x) = \frac{1}{2} f(x) + \frac{1}{2} (P_\kappa f)(x)$. -/
theorem markovStepOp_stdLazyKernel (κ : Kernel S S) {f : S → ℝ} (hf : Measurable f)
    {x : S} (hint : Integrable f (κ x)) :
    markovStepOp κ.stdLazyKernel f x = (1 / 2) * f x + (1 / 2) * markovStepOp κ f x := by
  rw [stdLazyKernel_def, markovStepOp_lazyKernel κ (by norm_num) (by norm_num) hf hint]; ring

/-- On a finite discrete space with finite $\kappa$ and $\alpha \in [0, 1]$,
$(P_{\kappa_{\mathrm{lazy},\alpha}} f)(x) = \alpha f(x) + (1 - \alpha) (P_\kappa f)(x)$. -/
theorem markovStepOp_lazyKernel_of_finite [Finite S] [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsFiniteKernel κ] {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (f : S → ℝ) (x : S) :
    markovStepOp (κ.lazyKernel α) f x = α * f x + (1 - α) * markovStepOp κ f x :=
  markovStepOp_lazyKernel κ hα₀ hα₁ (measurable_of_finite f) Integrable.of_finite

/-- On a finite discrete space with finite $\kappa$,
$(P_{\kappa_{\mathrm{lazy}}} f)(x) = \frac{1}{2} f(x) + \frac{1}{2} (P_\kappa f)(x)$. -/
theorem markovStepOp_stdLazyKernel_of_finite [Finite S] [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsFiniteKernel κ] (f : S → ℝ) (x : S) :
    markovStepOp κ.stdLazyKernel f x = (1 / 2) * f x + (1 / 2) * markovStepOp κ f x :=
  markovStepOp_stdLazyKernel κ (measurable_of_finite f) Integrable.of_finite

end DefinitionsAndIntegrals

section StationarityAndReversibility

variable {S : Type*} [MeasurableSpace S]

/-- Markov closure of $\kappa_{\mathrm{lazy},\alpha}$ for $\alpha \in [0, 1]$. -/
theorem isMarkovKernel_lazyKernel {κ : Kernel S S} [IsMarkovKernel κ] {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) : IsMarkovKernel (κ.lazyKernel α) := by
  rw [lazyKernel_def]; exact isMarkovKernel_binaryMixtureKernel hα₀ hα₁ Kernel.id κ

/-- The standard lazy kernel $\kappa_{\mathrm{lazy}}$ of a Markov kernel is a Markov kernel. -/
instance instIsMarkovKernelStdLazyKernel (κ : Kernel S S) [IsMarkovKernel κ] :
    IsMarkovKernel κ.stdLazyKernel :=
  isMarkovKernel_lazyKernel (by norm_num) (by norm_num)

/-- Finite-kernel closure of $\kappa_{\mathrm{lazy},\alpha}$ for all $\alpha \in \mathbb{R}$. -/
instance instIsFiniteKernelLazyKernel (κ : Kernel S S) [IsFiniteKernel κ] (α : ℝ) :
    IsFiniteKernel (κ.lazyKernel α) where
  exists_univ_le :=
    ⟨ENNReal.ofReal α + ENNReal.ofReal (1 - α) * κ.bound,
      ENNReal.add_lt_top.mpr
        ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top κ.bound_lt_top⟩,
      fun x ↦ by
        rw [lazyKernel_apply_set, Measure.dirac_apply_of_mem (Set.mem_univ x), mul_one]
        gcongr; exact κ.measure_le_bound x Set.univ⟩

/-- The standard lazy kernel of a finite kernel is a finite kernel. -/
instance instIsFiniteKernelStdLazyKernel (κ : Kernel S S) [IsFiniteKernel κ] :
    IsFiniteKernel κ.stdLazyKernel := by rw [stdLazyKernel_def]; infer_instance

/-- S-finite-kernel closure of $\kappa_{\mathrm{lazy},\alpha}$ for all $\alpha \in \mathbb{R}$. -/
instance instIsSFiniteKernelLazyKernel (κ : Kernel S S) [IsSFiniteKernel κ] (α : ℝ) :
    IsSFiniteKernel (κ.lazyKernel α) := by
  have h1 : IsSFiniteKernel (ProbabilityTheory.binaryMixtureKernel α Kernel.id (0 : Kernel S S)) :=
    have : IsFiniteKernel (ProbabilityTheory.binaryMixtureKernel α Kernel.id (0 : Kernel S S)) :=
      ⟨⟨ENNReal.ofReal α, ENNReal.ofReal_lt_top, fun x ↦ by
        simp [Kernel.id_apply, Measure.dirac_apply_of_mem (Set.mem_univ x)]⟩⟩
    inferInstance
  have h2 : IsSFiniteKernel (ProbabilityTheory.binaryMixtureKernel (1 - α) κ 0) := by
    refine ⟨⟨fun n ↦ ProbabilityTheory.binaryMixtureKernel (1 - α) (Kernel.seq κ n) 0,
      fun n ↦ ⟨⟨ENNReal.ofReal (1 - α) * (Kernel.seq κ n).bound,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Kernel.seq κ n).bound_lt_top,
        fun x ↦ by
          simp only [binaryMixtureKernel_apply, binaryMixtureMeasure_apply, zero_apply, mul_zero,
            add_zero]
          gcongr; exact (Kernel.seq κ n).measure_le_bound x Set.univ⟩⟩, ?_⟩⟩
    ext x A hA; rw [Kernel.sum_apply' _ x hA]
    simp only [binaryMixtureKernel_apply, binaryMixtureMeasure_apply, zero_apply, mul_zero,
      add_zero]
    rw [ENNReal.tsum_mul_left, ← Kernel.sum_apply' (Kernel.seq κ) x hA, Kernel.kernel_sum_seq]
  have heq : κ.lazyKernel α = ProbabilityTheory.binaryMixtureKernel α Kernel.id 0 +
      ProbabilityTheory.binaryMixtureKernel (1 - α) κ 0 := by ext x A; simp [Kernel.id_apply]
  rw [heq]; exact IsSFiniteKernel.add _ _

/-- The standard lazy kernel of an s-finite kernel is an s-finite kernel. -/
instance instIsSFiniteKernelStdLazyKernel (κ : Kernel S S) [IsSFiniteKernel κ] :
    IsSFiniteKernel κ.stdLazyKernel := by rw [stdLazyKernel_def]; infer_instance

/-- Pushforward of an arbitrary measure $\mu$ through $\kappa_{\mathrm{lazy},\alpha}$. -/
theorem lazyKernel_comp_measure (κ : Kernel S S) (α : ℝ) (μ : Measure S) :
    κ.lazyKernel α ∘ₘ μ = ENNReal.ofReal α • μ + ENNReal.ofReal (1 - α) • (κ ∘ₘ μ) := by
  ext B hB
  rw [Measure.bind_apply hB (κ.lazyKernel α).aemeasurable, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul]
  have hpt : (fun x : S ↦ κ.lazyKernel α x B) =
      fun x : S ↦ ENNReal.ofReal α * B.indicator 1 x + ENNReal.ofReal (1 - α) * κ x B := by
    ext x; rw [lazyKernel_apply_set, Measure.dirac_apply' x hB]
  rw [hpt, lintegral_add_left (f := fun x : S ↦ ENNReal.ofReal α * B.indicator 1 x)
      (measurable_const.mul (measurable_one.indicator hB)),
    lintegral_const_mul _ (measurable_one.indicator hB), lintegral_indicator_one hB,
    lintegral_const_mul _ (κ.measurable_coe hB), Measure.bind_apply hB κ.aemeasurable]

/-- Any $\kappa$-invariant measure is invariant under $\kappa_{\mathrm{lazy},\alpha}$ for
$\alpha \in [0, 1]$. -/
theorem Invariant.lazyKernel {κ : Kernel S S} {μ : Measure S} (hμ : κ.Invariant μ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) : (κ.lazyKernel α).Invariant μ := by
  rw [Invariant, lazyKernel_comp_measure, hμ.def, ← add_smul,
    ← ENNReal.ofReal_add hα₀ (sub_nonneg.mpr hα₁), add_sub_cancel, ENNReal.ofReal_one, one_smul]

/-- Any $\kappa$-invariant measure $\mu$ is invariant under $\kappa_{\mathrm{lazy}}$. -/
theorem Invariant.stdLazyKernel {κ : Kernel S S} {μ : Measure S} (hμ : κ.Invariant μ) :
    κ.stdLazyKernel.Invariant μ := hμ.lazyKernel (by norm_num) (by norm_num)

private lemma setLIntegral_lazyKernel_apply (κ : Kernel S S) (α : ℝ) (μ : Measure S)
    {A B : Set S} (hB : MeasurableSet B) :
    ∫⁻ x in A, κ.lazyKernel α x B ∂μ =
      ENNReal.ofReal α * μ (A ∩ B) + ENNReal.ofReal (1 - α) * ∫⁻ x in A, κ x B ∂μ := by
  simp_rw [lazyKernel_apply_set, Measure.dirac_apply' _ hB]
  rw [lintegral_add_left ((measurable_one.indicator hB).const_mul _),
    lintegral_const_mul _ (measurable_one.indicator hB), setLIntegral_indicator hB,
    lintegral_const_mul _ (κ.measurable_coe hB), Set.inter_comm B A]
  simp

/-- If $\kappa$ is reversible with respect to $\mu$, then $\kappa_{\mathrm{lazy},\alpha}$ is
reversible with respect to $\mu$ for every $\alpha \in \mathbb{R}$. -/
theorem IsReversible.lazyKernel {κ : Kernel S S} {μ : Measure S} (hμ : κ.IsReversible μ) (α : ℝ) :
    (κ.lazyKernel α).IsReversible μ := by
  intro A B hA hB
  rw [setLIntegral_lazyKernel_apply κ α μ hB, setLIntegral_lazyKernel_apply κ α μ hA,
    Set.inter_comm A B, hμ hA hB]

/-- Reversibility with respect to $\mu$ is preserved by standard lazy damping. -/
theorem IsReversible.stdLazyKernel {κ : Kernel S S} {μ : Measure S} (hμ : κ.IsReversible μ) :
    κ.stdLazyKernel.IsReversible μ := hμ.lazyKernel (1 / 2)

/-- For a finite measure $\mu$ and $\alpha \in [0, 1)$, $\mu$ is invariant under
$\kappa_{\mathrm{lazy},\alpha}$ if and only if $\mu$ is invariant under $\kappa$. -/
theorem invariant_lazyKernel_iff {κ : Kernel S S} {μ : Measure S} [IsFiniteMeasure μ]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) : (κ.lazyKernel α).Invariant μ ↔ κ.Invariant μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.lazyKernel hα₀ hα₁.le⟩
  rw [Invariant] at h ⊢; ext B hB
  have hval : (κ.lazyKernel α ∘ₘ μ) B = (ENNReal.ofReal α • μ + ENNReal.ofReal (1 - α) • μ) B := by
    rw [h, ← add_smul, ← ENNReal.ofReal_add hα₀ (sub_nonneg.mpr hα₁.le), add_sub_cancel,
      ENNReal.ofReal_one, one_smul]
  rw [lazyKernel_comp_measure] at hval; simp only [add_apply, smul_apply, smul_eq_mul] at hval
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (sub_pos.mpr hα₁)).ne'
    ENNReal.ofReal_ne_top).mp
    ((ENNReal.add_right_inj (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ B))).mp
      hval)

/-- A finite measure $\mu$ is invariant under $\kappa_{\mathrm{lazy}}$ iff under $\kappa$. -/
@[simp]
theorem invariant_stdLazyKernel_iff {κ : Kernel S S} {μ : Measure S} [IsFiniteMeasure μ] :
    κ.stdLazyKernel.Invariant μ ↔ κ.Invariant μ :=
  invariant_lazyKernel_iff (by norm_num) (by norm_num)

/-- For a finite measure $\mu$ and $\alpha < 1$, $\kappa_{\mathrm{lazy},\alpha}$ is reversible with
respect to $\mu$ if and only if $\kappa$ is reversible with respect to $\mu$. -/
theorem isReversible_lazyKernel_iff {κ : Kernel S S} {μ : Measure S} [IsFiniteMeasure μ]
    {α : ℝ} (hα₁ : α < 1) : (κ.lazyKernel α).IsReversible μ ↔ κ.IsReversible μ := by
  refine ⟨fun h A B hA hB ↦ ?_, fun h ↦ h.lazyKernel α⟩
  have hval := h hA hB
  rw [setLIntegral_lazyKernel_apply κ α μ hB, setLIntegral_lazyKernel_apply κ α μ hA,
    Set.inter_comm B A] at hval
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (sub_pos.mpr hα₁)).ne'
    ENNReal.ofReal_ne_top).mp
    ((ENNReal.add_right_inj
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ (A ∩ B)))).mp hval)

/-- A finite measure $\mu$ makes $\kappa_{\mathrm{lazy}}$ reversible iff it makes $\kappa$
reversible. -/
@[simp]
theorem isReversible_stdLazyKernel_iff {κ : Kernel S S} {μ : Measure S} [IsFiniteMeasure μ] :
    κ.stdLazyKernel.IsReversible μ ↔ κ.IsReversible μ := isReversible_lazyKernel_iff (by norm_num)

/-- On a countable measurable space, a $\sigma$-finite measure $\mu$ is invariant under
$\kappa_{\mathrm{lazy},\alpha}$ ($\alpha \in [0, 1)$) iff invariant under $\kappa$. -/
theorem invariant_lazyKernel_iff_of_sigmaFinite [Countable S]
    {κ : Kernel S S} {μ : Measure S} [SigmaFinite μ] {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    (κ.lazyKernel α).Invariant μ ↔ κ.Invariant μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.lazyKernel hα₀ hα₁.le⟩
  rw [Invariant, Measure.ext_iff_singleton] at h ⊢; intro y
  have hy : (κ.lazyKernel α ∘ₘ μ) {y} =
      ENNReal.ofReal α * μ {y} + ENNReal.ofReal (1 - α) * μ {y} := by
    rw [h y, ← add_mul, ← ENNReal.ofReal_add hα₀ (sub_nonneg.mpr hα₁.le), add_sub_cancel,
      ENNReal.ofReal_one, one_mul]
  rw [lazyKernel_comp_measure] at hy; simp only [add_apply, smul_apply, smul_eq_mul] at hy
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (sub_pos.mpr hα₁)).ne'
    ENNReal.ofReal_ne_top).mp
    ((ENNReal.add_right_inj
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_singleton_lt_top.ne)).mp hy)

/-- On a countable space with measurable singletons, $\kappa_{\mathrm{lazy},\alpha}$ ($\alpha < 1$)
is reversible with respect to any measure $\mu$ iff $\kappa$ is reversible with respect to $\mu$. -/
theorem isReversible_lazyKernel_iff_of_countable [Countable S] [MeasurableSingletonClass S]
    {κ : Kernel S S} {μ : Measure S} {α : ℝ} (hα₁ : α < 1) :
    (κ.lazyKernel α).IsReversible μ ↔ κ.IsReversible μ := by
  refine ⟨fun h ↦ isReversible_iff_singleton.mpr fun x y ↦ ?_, fun h ↦ h.lazyKernel α⟩
  have hxy := isReversible_iff_singleton.mp h x y
  by_cases hne : x = y
  · subst hne; rfl
  · rw [lazyKernel_apply_singleton_of_ne κ α hne,
      lazyKernel_apply_singleton_of_ne κ α (Ne.symm hne)] at hxy
    have hxy' : ENNReal.ofReal (1 - α) * (μ {x} * κ x {y}) =
        ENNReal.ofReal (1 - α) * (μ {y} * κ y {x}) := by
      calc ENNReal.ofReal (1 - α) * (μ {x} * κ x {y})
          = μ {x} * (ENNReal.ofReal (1 - α) * κ x {y}) := by ring
        _ = μ {y} * (ENNReal.ofReal (1 - α) * κ y {x}) := hxy
        _ = ENNReal.ofReal (1 - α) * (μ {y} * κ y {x}) := by ring
    exact (ENNReal.mul_right_inj
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr hα₁)).ne' ENNReal.ofReal_ne_top).mp hxy'

/-- For any $\sigma$-finite measure $\mu$ on $S$ and $\alpha < 1$, $\kappa_{\mathrm{lazy},\alpha}$
is reversible with respect to $\mu$ if and only if $\kappa$ is reversible with respect to $\mu$. -/
theorem isReversible_lazyKernel_iff_of_sigmaFinite
    {κ : Kernel S S} {μ : Measure S} [SigmaFinite μ] {α : ℝ} (hα₁ : α < 1) :
    (κ.lazyKernel α).IsReversible μ ↔ κ.IsReversible μ := by
  refine ⟨fun h A B hA hB ↦ ?_, fun h ↦ h.lazyKernel α⟩
  let D : ℕ → Set S := disjointed (spanningSets μ)
  have hD_meas : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed (measurableSet_spanningSets μ)
  have hD_disj : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed (spanningSets μ)
  have hD_univ : ⋃ n, D n = Set.univ := by rw [iUnion_disjointed, iUnion_spanningSets]
  have hA_eq : A = ⋃ n, A ∩ D n := by rw [← Set.inter_iUnion, hD_univ, Set.inter_univ]
  have hB_eq : B = ⋃ m, B ∩ D m := by rw [← Set.inter_iUnion, hD_univ, Set.inter_univ]
  have hmeasA : ∀ n, MeasurableSet (A ∩ D n) := fun n ↦ hA.inter (hD_meas n)
  have hmeasB : ∀ m, MeasurableSet (B ∩ D m) := fun m ↦ hB.inter (hD_meas m)
  have hdisjA : Pairwise (Function.onFun Disjoint fun n ↦ A ∩ D n) :=
    fun _ _ hne ↦ (hD_disj hne).mono Set.inter_subset_right Set.inter_subset_right
  have hdisjB : Pairwise (Function.onFun Disjoint fun m ↦ B ∩ D m) :=
    fun _ _ hne ↦ (hD_disj hne).mono Set.inter_subset_right Set.inter_subset_right
  have hfin : ∀ n m, ∫⁻ x in A ∩ D n, κ x (B ∩ D m) ∂μ =
      ∫⁻ x in B ∩ D m, κ x (A ∩ D n) ∂μ := fun n m ↦ by
    have hval := h (hmeasA n) (hmeasB m)
    rw [setLIntegral_lazyKernel_apply κ α μ (hmeasB m),
      setLIntegral_lazyKernel_apply κ α μ (hmeasA n),
      Set.inter_comm (B ∩ D m) (A ∩ D n)] at hval
    have hlt : μ ((A ∩ D n) ∩ (B ∩ D m)) < ∞ :=
      (measure_mono (Set.inter_subset_left.trans
        (Set.inter_subset_right.trans (disjointed_subset _ n)))).trans_lt
        (measure_spanningSets_lt_top μ n)
    exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (sub_pos.mpr hα₁)).ne'
      ENNReal.ofReal_ne_top).mp
      ((ENNReal.add_right_inj (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlt.ne)).mp hval)
  calc ∫⁻ x in A, κ x B ∂μ
      = ∑' n, ∫⁻ x in A ∩ D n, κ x B ∂μ := by
        conv_lhs => rw [hA_eq]
        exact lintegral_iUnion hmeasA hdisjA _
    _ = ∑' n, ∑' m, ∫⁻ x in A ∩ D n, κ x (B ∩ D m) ∂μ :=
        tsum_congr fun n ↦ by
          simp_rw [show ∀ x, κ x B = ∑' m, κ x (B ∩ D m) from fun x ↦ by
            conv_lhs => rw [hB_eq]
            exact measure_iUnion hdisjB hmeasB]
          exact lintegral_tsum fun m ↦ (κ.measurable_coe (hmeasB m)).aemeasurable
    _ = ∑' m, ∑' n, ∫⁻ x in B ∩ D m, κ x (A ∩ D n) ∂μ := by
        rw [tsum_comm]; simp_rw [hfin]
    _ = ∑' m, ∫⁻ x in B ∩ D m, κ x A ∂μ :=
        tsum_congr fun m ↦ by
          simp_rw [show ∀ x, κ x A = ∑' n, κ x (A ∩ D n) from fun x ↦ by
            conv_lhs => rw [hA_eq]
            exact measure_iUnion hdisjA hmeasA]
          exact (lintegral_tsum fun n ↦ (κ.measurable_coe (hmeasA n)).aemeasurable).symm
    _ = ∫⁻ x in B, κ x A ∂μ := by
        conv_rhs => rw [hB_eq]
        exact (lintegral_iUnion hmeasB hdisjB _).symm

end StationarityAndReversibility

section PowersAperiodicityAndReachability

variable {S : Type*} [MeasurableSpace S]

/-- Binomial expansion of $n$-step lazy transition measures:
$(\kappa_{\mathrm{lazy},\alpha}^n)(x) = \sum_{k=0}^n \binom{n}{k} \alpha_+^{n-k}
(1 - \alpha)_+^k (\kappa^k)(x)$. -/
theorem lazyKernel_pow_apply (κ : Kernel S S) (α : ℝ) (n : ℕ) (x : S) :
    (κ.lazyKernel α ^ n) x = ∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℝ≥0∞) * ENNReal.ofReal α ^ (n - k) * ENNReal.ofReal (1 - α) ^ k) •
        ((κ ^ k) x) := by
  induction n generalizing x with
  | zero => simp [one_def]
  | succ n ih =>
    ext A hA
    rw [show (κ.lazyKernel α ^ (n + 1)) x A =
        ∫⁻ y, (κ.lazyKernel α ^ n) y A ∂(κ.lazyKernel α x) by
      rw [Nat.add_comm n 1, pow_add_apply_eq_lintegral _ 1 n x hA, pow_one],
      lintegral_lazyKernel _ _ _ ((κ.lazyKernel α ^ n).measurable_coe hA)]
    simp_rw [ih, sum_apply, smul_apply, smul_eq_mul]
    have hlin : ∫⁻ y, (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ≥0∞) * ENNReal.ofReal α ^ (n - k) * ENNReal.ofReal (1 - α) ^ k *
          (κ ^ k) y A) ∂(κ x) = ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ≥0∞) * ENNReal.ofReal α ^ (n - k) * ENNReal.ofReal (1 - α) ^ k) *
          (κ ^ (k + 1)) x A := by
      rw [lintegral_finsetSum (Finset.range (n + 1))
        (f := fun k y ↦ (n.choose k : ℝ≥0∞) * ENNReal.ofReal α ^ (n - k) *
          ENNReal.ofReal (1 - α) ^ k * (κ ^ k) y A)
        (fun k _ ↦ measurable_const.mul ((κ ^ k).measurable_coe hA))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [lintegral_const_mul _ ((κ ^ k).measurable_coe hA),
        show ∫⁻ y, (κ ^ k) y A ∂(κ x) = (κ ^ (k + 1)) x A by
          simpa only [pow_one, Nat.add_comm 1 k] using
            (pow_add_apply_eq_lintegral κ 1 k x hA).symm]
    rw [hlin, Finset.mul_sum, Finset.mul_sum,
      Finset.sum_range_succ' (f := fun k ↦ ENNReal.ofReal α *
        ((n.choose k : ℝ≥0∞) * ENNReal.ofReal α ^ (n - k) *
          ENNReal.ofReal (1 - α) ^ k * (κ ^ k) x A)),
      Finset.sum_range_succ (f := fun k ↦ ENNReal.ofReal (1 - α) *
        ((n.choose k : ℝ≥0∞) * ENNReal.ofReal α ^ (n - k) *
          ENNReal.ofReal (1 - α) ^ k * (κ ^ (k + 1)) x A))]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_zero, mul_one,
      Nat.sub_self, Nat.choose_self]
    have hmid :
        (∑ k ∈ Finset.range n, ENNReal.ofReal α *
          ((n.choose (k + 1) : ℝ≥0∞) * ENNReal.ofReal α ^ (n - (k + 1)) *
            ENNReal.ofReal (1 - α) ^ (k + 1) * (κ ^ (k + 1)) x A)) +
        (∑ k ∈ Finset.range n, ENNReal.ofReal (1 - α) *
          ((n.choose k : ℝ≥0∞) * ENNReal.ofReal α ^ (n - k) * ENNReal.ofReal (1 - α) ^ k *
            (κ ^ (k + 1)) x A)) =
        ∑ k ∈ Finset.range n, (((n + 1).choose (k + 1) : ℝ≥0∞) *
          ENNReal.ofReal α ^ (n + 1 - (k + 1)) * ENNReal.ofReal (1 - α) ^ (k + 1) *
            (κ ^ (k + 1)) x A) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      rw [Nat.succ_sub_succ_eq_sub n k, Nat.choose_succ_succ, Nat.cast_add,
        show n - k = (n - (k + 1)) + 1 by omega, _root_.pow_succ, _root_.pow_succ]
      ring
    rw [Finset.sum_range_succ' (f := fun k ↦ ((n + 1).choose k : ℝ≥0∞) *
          ENNReal.ofReal α ^ (n + 1 - k) * ENNReal.ofReal (1 - α) ^ k * (κ ^ k) x A),
      Finset.sum_range_succ (f := fun k ↦ ((n + 1).choose (k + 1) : ℝ≥0∞) *
          ENNReal.ofReal α ^ (n + 1 - (k + 1)) * ENNReal.ofReal (1 - α) ^ (k + 1) *
          (κ ^ (k + 1)) x A)]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_zero, mul_one,
      Nat.sub_self, Nat.choose_self]
    rw [← hmid]; simp only [_root_.pow_succ]; ring

/-- Set evaluation of the binomial expansion of $n$-step lazy transition powers. -/
theorem lazyKernel_pow_apply_set (κ : Kernel S S) (α : ℝ) (n : ℕ) (x : S) (A : Set S) :
    (κ.lazyKernel α ^ n) x A = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ≥0∞) * ENNReal.ofReal α ^ (n - k) * ENNReal.ofReal (1 - α) ^ k *
        (κ ^ k) x A := by simp [lazyKernel_pow_apply]

/-- Binomial expansion of $n$-step powers of $\kappa_{\mathrm{lazy}}$ on any $A \subseteq S$:
$(\kappa_{\mathrm{lazy}}^n)(x, A) = 2^{-n} \sum_{k=0}^n \binom{n}{k} (\kappa^k)(x, A)$. -/
theorem stdLazyKernel_pow_apply_set (κ : Kernel S S) (n : ℕ) (x : S) (A : Set S) :
    (κ.stdLazyKernel ^ n) x A =
      (1 / 2 : ℝ≥0∞) ^ n * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ≥0∞) * (κ ^ k) x A := by
  rw [stdLazyKernel_def, lazyKernel_pow_apply_set, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring,
    ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hpow : (1 / 2 : ℝ≥0∞) ^ (n - k) * (1 / 2 : ℝ≥0∞) ^ k = (1 / 2 : ℝ≥0∞) ^ n := by
    rw [← _root_.pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  calc (n.choose k : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (n - k) * (1 / 2 : ℝ≥0∞) ^ k * (κ ^ k) x A
      = ((1 / 2 : ℝ≥0∞) ^ (n - k) * (1 / 2 : ℝ≥0∞) ^ k) *
          ((n.choose k : ℝ≥0∞) * (κ ^ k) x A) := by ring
    _ = (1 / 2 : ℝ≥0∞) ^ n * ((n.choose k : ℝ≥0∞) * (κ ^ k) x A) := by rw [hpow]

/-- The one-step holding mass $\kappa_{\mathrm{lazy},\alpha}(x, \{x\})$ is at least $\alpha_+$. -/
theorem ofReal_le_lazyKernel_apply_singleton_self (κ : Kernel S S) (α : ℝ) (x : S) :
    ENNReal.ofReal α ≤ κ.lazyKernel α x {x} := by
  rw [lazyKernel_apply_singleton_self]; exact le_self_add

/-- For $\alpha > 0$, $\kappa_{\mathrm{lazy},\alpha}$ assigns positive one-step mass to $\{x\}$. -/
theorem lazyKernel_apply_singleton_self_pos (κ : Kernel S S) {α : ℝ} (hα₀ : 0 < α) (x : S) :
    0 < κ.lazyKernel α x {x} :=
  (ENNReal.ofReal_pos.mpr hα₀).trans_le (ofReal_le_lazyKernel_apply_singleton_self κ α x)

/-- For $\alpha > 0$, every state $x \in S$ has period $1$ under $\kappa_{\mathrm{lazy},\alpha}$. -/
theorem period_lazyKernel_eq_one (κ : Kernel S S) {α : ℝ} (hα₀ : 0 < α) (x : S) :
    (κ.lazyKernel α).period x = 1 :=
  period_eq_one_of_pos_apply (lazyKernel_apply_singleton_self_pos κ hα₀ x)

/-- For $\alpha > 0$, the $\alpha$-lazy kernel $\kappa_{\mathrm{lazy},\alpha}$ is aperiodic. -/
theorem isAperiodic_lazyKernel (κ : Kernel S S) {α : ℝ} (hα₀ : 0 < α) :
    (κ.lazyKernel α).IsAperiodic :=
  isAperiodic_iff.mpr fun x ↦ period_lazyKernel_eq_one κ hα₀ x

/-- Every state has period $1$ under the standard lazy kernel $\kappa_{\mathrm{lazy}}$. -/
@[simp]
theorem period_stdLazyKernel_eq_one (κ : Kernel S S) (x : S) : κ.stdLazyKernel.period x = 1 :=
  period_lazyKernel_eq_one κ (by norm_num) x

/-- For every kernel $\kappa$, the standard lazy kernel $\kappa_{\mathrm{lazy}}$ is aperiodic. -/
theorem isAperiodic_stdLazyKernel (κ : Kernel S S) : κ.stdLazyKernel.IsAperiodic :=
  isAperiodic_lazyKernel κ (by norm_num)

/-- For $\alpha < 1$, $x$ reaches $y$ under $\kappa_{\mathrm{lazy},\alpha}$ iff under $\kappa$. -/
theorem reaches_lazyKernel_iff (κ : Kernel S S) {α : ℝ} (hα₁ : α < 1) (x y : S) :
    (κ.lazyKernel α).Reaches x y ↔ κ.Reaches x y := by
  rw [reaches_def, reaches_def]
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩⟩
  · rw [lazyKernel_pow_apply_set] at hn
    by_contra! hzero
    exact hn.ne' (Finset.sum_eq_zero fun k _ ↦ by rw [nonpos_iff_eq_zero.mp (hzero k), mul_zero])
  · rw [lazyKernel_pow_apply_set]
    have hpos : 0 < ENNReal.ofReal (1 - α) ^ n * (κ ^ n) x {y} :=
      ENNReal.mul_pos (pow_ne_zero n (ENNReal.ofReal_pos.mpr (sub_pos.mpr hα₁)).ne') hn.ne'
    have hterm : ENNReal.ofReal (1 - α) ^ n * (κ ^ n) x {y} =
        (n.choose n : ℝ≥0∞) * ENNReal.ofReal α ^ (n - n) * ENNReal.ofReal (1 - α) ^ n *
          (κ ^ n) x {y} := by simp
    exact hpos.trans_le (hterm ▸ Finset.single_le_sum
      (f := fun k ↦ (n.choose k : ℝ≥0∞) * ENNReal.ofReal α ^ (n - k) *
        ENNReal.ofReal (1 - α) ^ k * (κ ^ k) x {y})
      (fun k _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n)))

/-- State $x$ reaches $y$ under $\kappa_{\mathrm{lazy}}$ iff $x$ reaches $y$ under $\kappa$. -/
@[simp]
theorem reaches_stdLazyKernel_iff (κ : Kernel S S) (x y : S) :
    κ.stdLazyKernel.Reaches x y ↔ κ.Reaches x y :=
  reaches_lazyKernel_iff κ (by norm_num) x y

/-- For $\alpha < 1$, $x$ and $y$ communicate under $\kappa_{\mathrm{lazy},\alpha}$ iff under
$\kappa$. -/
theorem communicates_lazyKernel_iff (κ : Kernel S S) {α : ℝ} (hα₁ : α < 1) (x y : S) :
    (κ.lazyKernel α).Communicates x y ↔ κ.Communicates x y := by
  rw [communicates_def, communicates_def, reaches_lazyKernel_iff κ hα₁,
    reaches_lazyKernel_iff κ hα₁]

/-- States $x$ and $y$ communicate under $\kappa_{\mathrm{lazy}}$ iff under $\kappa$. -/
@[simp]
theorem communicates_stdLazyKernel_iff (κ : Kernel S S) (x y : S) :
    κ.stdLazyKernel.Communicates x y ↔ κ.Communicates x y :=
  communicates_lazyKernel_iff κ (by norm_num) x y

/-- For $\alpha < 1$, counting-measure irreducibility of $\kappa_{\mathrm{lazy},\alpha}$ is
equivalent to counting-measure irreducibility of $\kappa$. -/
theorem isIrreducible_count_lazyKernel_iff (κ : Kernel S S) {α : ℝ} (hα₁ : α < 1) :
    IsIrreducible Measure.count (κ.lazyKernel α) ↔ IsIrreducible Measure.count κ := by
  simp_rw [isIrreducible_count_iff_forall_reaches, reaches_lazyKernel_iff κ hα₁]

/-- Counting-measure irreducibility of $\kappa_{\mathrm{lazy}}$ matches that of $\kappa$. -/
@[simp]
theorem isIrreducible_count_stdLazyKernel_iff (κ : Kernel S S) :
    IsIrreducible Measure.count κ.stdLazyKernel ↔ IsIrreducible Measure.count κ :=
  isIrreducible_count_lazyKernel_iff κ (by norm_num)

/-- Counting-measure irreducibility is preserved by $\alpha$-lazy damping for $\alpha < 1$. -/
theorem isIrreducible_count_lazyKernel (κ : Kernel S S) [IsIrreducible Measure.count κ]
    {α : ℝ} (hα₁ : α < 1) : IsIrreducible Measure.count (κ.lazyKernel α) :=
  (isIrreducible_count_lazyKernel_iff κ hα₁).mpr inferInstance

/-- Standard lazy damping preserves counting-measure irreducibility. -/
instance instIsIrreducibleCountStdLazyKernel (κ : Kernel S S) [IsIrreducible Measure.count κ] :
    IsIrreducible Measure.count κ.stdLazyKernel :=
  isIrreducible_count_lazyKernel κ (by norm_num)

end PowersAperiodicityAndReachability

section Witnesses

/-- Non-tautology witness on `Fin 2`: `TauCeti.Probability.cycleKernel 2` is not aperiodic. -/
theorem not_isAperiodic_cycleKernel_two : ¬ (TauCeti.Probability.cycleKernel 2).IsAperiodic := by
  simp

/-- Non-vacuity witness on `Fin 2`: standard lazy damping makes `cycleKernel 2` aperiodic. -/
theorem isAperiodic_stdLazyKernel_cycleKernel_two :
    (TauCeti.Probability.cycleKernel 2).stdLazyKernel.IsAperiodic :=
  isAperiodic_stdLazyKernel _

/-- Convergence witness on `Fin 2`: $n$-step laws of `(cycleKernel 2).stdLazyKernel` from any
probability law $\nu$ converge in total variation to `uniformOn Set.univ`. -/
theorem tendsto_tvDist_stdLazyKernel_cycleKernel_two (ν : Measure (Fin 2))
    [IsProbabilityMeasure ν] :
    Tendsto (fun n : ℕ ↦
      tvDist (((TauCeti.Probability.cycleKernel 2).stdLazyKernel ^ n) ∘ₘ ν)
        (uniformOn (Set.univ : Set (Fin 2)))) atTop (𝓝 0) :=
  (TauCeti.Probability.cycleKernel_invariant_uniformOn 2).stdLazyKernel.tendsto_tvDist_pow_comp
    isAperiodic_stdLazyKernel_cycleKernel_two ν

/-- Sharpness of $\alpha < 1$ in `invariant_lazyKernel_iff`: `(cycleKernel 2).lazyKernel 1`
leaves `Measure.dirac 0` invariant whereas `cycleKernel 2` does not. -/
theorem invariant_lazyKernel_one_dirac_and_not_invariant_cycleKernel_two :
    ((TauCeti.Probability.cycleKernel 2).lazyKernel 1).Invariant (Measure.dirac (0 : Fin 2)) ∧
      ¬ (TauCeti.Probability.cycleKernel 2).Invariant (Measure.dirac (0 : Fin 2)) := by
  refine ⟨by rw [lazyKernel_one, Invariant]; exact Measure.id_comp, fun hinv ↦ ?_⟩
  have h0 : ((TauCeti.Probability.cycleKernel 2) ∘ₘ Measure.dirac (0 : Fin 2)) {(0 : Fin 2)} =
      Measure.dirac (0 : Fin 2) {(0 : Fin 2)} := by rw [hinv.def]
  have hlhs : ((TauCeti.Probability.cycleKernel 2) ∘ₘ Measure.dirac (0 : Fin 2)) {(0 : Fin 2)} =
      0 := by
    rw [Measure.dirac_bind (Kernel.measurable _), TauCeti.Probability.cycleKernel_apply]; simp
  simp [hlhs] at h0

end Witnesses

end ProbabilityTheory.Kernel
