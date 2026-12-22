module

public import PaperLib.Probability.Kernel.WeakFeller
public import PaperLib.Probability.MarkovChain.KernelConvergence
public import PaperLib.Topology.FixedPoint.ProbabilityMeasure

import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Random-Map Feller Kernels and the Discrete-Time Krylov–Bogolyubov Theorem

This module connects weak-Feller and Feller transition kernels, develops stochastic-recursion
(random-map) Markov kernels $x \mapsto (\Phi(x, \cdot))_* \mu_\xi$ and their Feller continuity via
Lebesgue dominated convergence, establishes weak continuity of kernel pushforward on
`MeasureTheory.ProbabilityMeasure`, and proves the discrete-time Krylov–Bogolyubov stationary
measure existence theorems (both via Tychonoff's fixed-point theorem on compact convex sets of
probability measures and via weak cluster points of Cesàro empirical averages), together with a
positive stochastic-contraction witness on $[0, 1]$ and sharpness counterexamples dropping
compactness or Feller continuity:

1. **Weak-Feller bridge, bounded-continuous pullback, and semigroup closure**:
   equivalence `isWeakFellerKernel_iff_isFellerKernel` on spaces with measurable open sets, bounded
   continuous pullback `kernelPullbackBCF` with sup-norm contraction `norm_kernelPullbackBCF_le`,
   and closure of `IsFellerKernel` under kernel composition (`instIsFellerKernelComp`) and finite
   powers (`instIsFellerKernelPow`).
2. **Stochastic-recursion / random-map Markov kernels** (`ProbabilityTheory.randomMapKernel`):
   pushforward kernel $x \mapsto (\Phi(x, \cdot))_* \mu_\xi$ associated with an s-finite noise
   measure $\mu_\xi$ and jointly measurable transition map $\Phi : E \times \Omega \to E$, its
   bridge to `(Kernel.id ×ₖ Kernel.const E μ_ξ).map Φ`, Bochner expectation formula, product-measure
   invariance equivalence `randomMapKernel_invariant_iff`, and Feller continuity
   `isFellerKernel_randomMapKernel` under $\mu_\xi$-almost-everywhere continuous state sections on
   first-countable spaces.
3. **Weak continuity of kernel pushforward and Krylov–Bogolyubov stationarity**:
   bundled pushforward `bindProbMeasure`, weak continuity `continuous_bindProbMeasure`, existence of
   invariant measures in forward-invariant compact convex subsets
   (`exists_invariant_mem_of_isCompact_convex`) and on compact state spaces
   (`exists_invariant_isProbabilityMeasure`), and the Cesàro empirical-average telescoping bound
   `abs_integral_bindProbMeasure_cesaroProbMeasure_sub_le` and cluster-point stationarity theorem
   `invariant_of_mapClusterPt_cesaroProbMeasure`.
4. **Concrete `[Nontrivial]` witnesses and hypothesis-sharpness counterexamples**:
   the random dyadic contraction on $[0, 1]$ (`dyadicContractionKernel`), the unit shift on
   $\mathbb{R}$ showing necessity of compactness (`realShiftKernel`), and the discontinuous
   halving-with-reset map on $[0, 1]$ showing necessity of Feller continuity
   (`compactJumpKernel`).

## Main declarations

* `ProbabilityTheory.isWeakFellerKernel_iff_isFellerKernel`,
  `ProbabilityTheory.kernelPullbackBCF`, `ProbabilityTheory.norm_kernelPullbackBCF_le`,
  `ProbabilityTheory.instIsFellerKernelComp`, `ProbabilityTheory.instIsFellerKernelPow`:
  weak-Feller bridge, bounded-continuous expectation pullback, and composition/power closure.
* `ProbabilityTheory.randomMapKernel`, `ProbabilityTheory.randomMapKernel_apply`,
  `ProbabilityTheory.randomMapKernel_eq_map_prod`, `ProbabilityTheory.integral_randomMapKernel_bcf`,
  `ProbabilityTheory.randomMapKernel_invariant_iff`,
  `ProbabilityTheory.isFellerKernel_randomMapKernel`:
  random-map transition kernels, product-measure stationarity, and Feller continuity.
* `ProbabilityTheory.bindProbMeasure`, `ProbabilityTheory.continuous_bindProbMeasure`,
  `ProbabilityTheory.exists_invariant_mem_of_isCompact_convex`,
  `ProbabilityTheory.exists_invariant_isProbabilityMeasure_of_compactSpace_probabilityMeasure`,
  `ProbabilityTheory.exists_invariant_isProbabilityMeasure`,
  `ProbabilityTheory.cesaroProbMeasure`,
  `ProbabilityTheory.abs_integral_bindProbMeasure_cesaroProbMeasure_sub_le`,
  `ProbabilityTheory.invariant_of_mapClusterPt_cesaroProbMeasure`:
  weak pushforward continuity, discrete-time Krylov–Bogolyubov theorems, and Cesàro cluster-point
  stationarity.
* `ProbabilityTheory.dyadicContractionKernel`,
  `ProbabilityTheory.exists_invariant_dyadicContractionKernel`,
  `ProbabilityTheory.realShiftKernel`,
  `ProbabilityTheory.not_exists_invariant_isProbabilityMeasure_realShiftKernel`,
  `ProbabilityTheory.compactJumpKernel`,
  `ProbabilityTheory.not_isFellerKernel_compactJumpKernel`,
  `ProbabilityTheory.not_exists_invariant_isProbabilityMeasure_compactJumpKernel`:
  stochastic contraction witness on $[0, 1]$ and sharpness counterexamples.

## References

* Melvin Drent, Poulad Moradi, Joachim Arts, *Efficient Emission Reduction Through Dynamic
  Supply Mode Selection*, arXiv:2207.11099 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Weak-Feller bridge, bounded-continuous pullback, and semigroup closure -/

section FellerBridgeAndClosure

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]

/-- Every `IsWeakFellerKernel` on $E$ satisfies `IsFellerKernel`. -/
theorem IsWeakFellerKernel.isFellerKernel {κ : Kernel E E} (h : IsWeakFellerKernel κ) :
    IsFellerKernel κ :=
  ⟨h.continuous_integral⟩

/-- On a topological measurable space $E$ whose $\sigma$-algebra contains all open sets, every
finite `IsFellerKernel` satisfies `IsWeakFellerKernel`. -/
theorem IsFellerKernel.isWeakFellerKernel [OpensMeasurableSpace E] {κ : Kernel E E}
    [IsFiniteKernel κ] [h : IsFellerKernel κ] : IsWeakFellerKernel κ :=
  isWeakFellerKernel_iff_forall_continuous.mpr h.continuous_integral

/-- **Weak-Feller / Feller equivalence**: on a topological measurable space $E$ with measurable open
sets, a finite transition kernel $\kappa$ on $E$ satisfies `IsWeakFellerKernel` if and only if it
satisfies `IsFellerKernel`. -/
theorem isWeakFellerKernel_iff_isFellerKernel [OpensMeasurableSpace E] {κ : Kernel E E}
    [IsFiniteKernel κ] : IsWeakFellerKernel κ ↔ IsFellerKernel κ :=
  isWeakFellerKernel_iff_forall_continuous.trans isFellerKernel_iff.symm

/-- For a Feller Markov kernel $\kappa$ on $E$ and a bounded continuous function
$f \in C_b(E, \mathbb{R})$, `kernelPullbackBCF κ f` is the bounded continuous expectation function
$x \mapsto \int_E f(y)\,\kappa(x, \mathrm{d}y)$ in $C_b(E, \mathbb{R})$. -/
noncomputable def kernelPullbackBCF (κ : Kernel E E) [IsMarkovKernel κ] [IsFellerKernel κ]
    (f : E →ᵇ ℝ) : E →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ ∫ y, f y ∂κ x)
    (IsFellerKernel.continuous_integral f) ‖f‖ fun x ↦ by
      have h := norm_integral_le_of_norm_le_const (μ := κ x)
        (Eventually.of_forall fun y ↦ f.norm_coe_le_norm y)
      simpa using h

/-- Definitional unfolding of `ProbabilityTheory.kernelPullbackBCF`. -/
theorem kernelPullbackBCF_def (κ : Kernel E E) [IsMarkovKernel κ] [IsFellerKernel κ]
    (f : E →ᵇ ℝ) :
    kernelPullbackBCF κ f = BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x ↦ ∫ y, f y ∂κ x) (IsFellerKernel.continuous_integral f) ‖f‖ (fun x ↦ by
        have h := norm_integral_le_of_norm_le_const (μ := κ x)
          (Eventually.of_forall fun y ↦ f.norm_coe_le_norm y)
        simpa using h) :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.kernelPullbackBCF`. -/
@[simp, grind =]
theorem kernelPullbackBCF_apply (κ : Kernel E E) [IsMarkovKernel κ] [IsFellerKernel κ]
    (f : E →ᵇ ℝ) (x : E) :
    kernelPullbackBCF κ f x = ∫ y, f y ∂κ x :=
  rfl

/-- The Markov expectation operator `kernelPullbackBCF κ` is a sup-norm contraction:
$\|P_\kappa f\|_\infty \le \|f\|_\infty$. -/
theorem norm_kernelPullbackBCF_le (κ : Kernel E E) [IsMarkovKernel κ] [IsFellerKernel κ]
    (f : E →ᵇ ℝ) :
    ‖kernelPullbackBCF κ f‖ ≤ ‖f‖ := by
  refine BoundedContinuousFunction.norm_le (norm_nonneg f) |>.mpr fun x ↦ ?_
  rw [kernelPullbackBCF_apply]
  have h := norm_integral_le_of_norm_le_const (μ := κ x)
    (Eventually.of_forall fun y ↦ f.norm_coe_le_norm y)
  simpa using h

/-- `kernelPullbackBCF κ` preserves constant functions. -/
theorem kernelPullbackBCF_const (κ : Kernel E E) [IsMarkovKernel κ]
    [IsFellerKernel κ] (c : ℝ) :
    kernelPullbackBCF κ (BoundedContinuousFunction.const E c) =
      BoundedContinuousFunction.const E c := by
  ext x
  simp

/-- The identity Markov kernel on a topological space with measurable open sets is a Feller
kernel. -/
instance instIsFellerKernelId [OpensMeasurableSpace E] :
    IsFellerKernel (Kernel.id : Kernel E E) where
  continuous_integral f := by
    have h_eq : (fun x : E ↦ ∫ y, f y ∂(Kernel.id : Kernel E E) x) = f := by
      ext x
      rw [Kernel.id_apply,
        integral_dirac' (f : E → ℝ) x f.continuous.measurable.stronglyMeasurable]
    rw [h_eq]
    exact f.continuous

/-- **Composition closure of Feller Markov kernels**: if open subsets of $E$ are measurable and
$\eta, \kappa$ are Feller Markov kernels on $E$, then $\eta \circ_k \kappa$ is a Feller kernel. -/
theorem IsFellerKernel.comp [OpensMeasurableSpace E] {η κ : Kernel E E}
    [IsMarkovKernel η] [IsFellerKernel η] [IsMarkovKernel κ] [IsFellerKernel κ] :
    IsFellerKernel (η ∘ₖ κ) where
  continuous_integral f := by
    have h_eq : (fun x : E ↦ ∫ z, f z ∂(η ∘ₖ κ) x) =
        kernelPullbackBCF κ (kernelPullbackBCF η f) := by
      ext x
      rw [Kernel.integral_comp (f.integrable ((η ∘ₖ κ) x)), kernelPullbackBCF_apply]
      rfl
    rw [h_eq]
    exact (kernelPullbackBCF κ (kernelPullbackBCF η f)).continuous

/-- Typeclass instance witnessing that composition of Feller Markov kernels on an
`OpensMeasurableSpace` is a Feller kernel. -/
instance instIsFellerKernelComp [OpensMeasurableSpace E] (η κ : Kernel E E)
    [IsMarkovKernel η] [IsFellerKernel η] [IsMarkovKernel κ] [IsFellerKernel κ] :
    IsFellerKernel (η ∘ₖ κ) :=
  IsFellerKernel.comp

/-- Contravariant composition identity $P_{\eta \circ_k \kappa} f = P_\kappa(P_\eta f)$ on
$C_b(E, \mathbb{R})$. -/
@[simp, grind =]
theorem kernelPullbackBCF_comp [OpensMeasurableSpace E] (η κ : Kernel E E)
    [IsMarkovKernel η] [IsFellerKernel η] [IsMarkovKernel κ] [IsFellerKernel κ] (f : E →ᵇ ℝ) :
    kernelPullbackBCF (η ∘ₖ κ) f = kernelPullbackBCF κ (kernelPullbackBCF η f) := by
  ext x
  simp only [kernelPullbackBCF_apply]
  exact Kernel.integral_comp (f.integrable ((η ∘ₖ κ) x))

/-- **Power closure of Feller Markov kernels**: on a topological space $E$ with measurable open sets
(in particular, on any Borel space), every iterate $\kappa^n$ ($n \in \mathbb{N}$) of a Feller
Markov kernel $\kappa$ is a Feller kernel. -/
instance instIsFellerKernelPow [OpensMeasurableSpace E] (κ : Kernel E E)
    [IsMarkovKernel κ] [IsFellerKernel κ] (n : ℕ) : IsFellerKernel (κ ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact instIsFellerKernelId
  | succ n ih =>
    rw [_root_.pow_succ]
    exact @IsFellerKernel.comp E _ _ _ (κ ^ n) κ inferInstance ih inferInstance inferInstance

/-- Explicit theorem form of `instIsFellerKernelPow` on a Borel space $E$. -/
theorem isFellerKernel_pow [BorelSpace E] (κ : Kernel E E) [IsMarkovKernel κ] [IsFellerKernel κ]
    (n : ℕ) : IsFellerKernel (κ ^ n) :=
  inferInstance

end FellerBridgeAndClosure

/-! ### 2. Stochastic-recursion / random-map Markov kernels -/

section RandomMapKernel

variable {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]

/-- Given an s-finite noise measure $\mu_\xi$ on $\Omega$ and a jointly measurable state-update map
$\Phi : E \times \Omega \to E$, the *random-map (stochastic-recursion) kernel*
`randomMapKernel μ_ξ Φ hΦ` sends each state $x \in E$ to the pushforward measure
$(\Phi(x, \cdot))_* \mu_\xi$ on $E$. -/
noncomputable def randomMapKernel (μ_ξ : Measure Ω) [SFinite μ_ξ]
    (Φ : E × Ω → E) (hΦ : Measurable Φ) : Kernel E E where
  toFun x := μ_ξ.map (fun ω ↦ Φ (x, ω))
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    have h_eq : (fun x ↦ (μ_ξ.map (fun ω ↦ Φ (x, ω))) s) =
        fun x ↦ μ_ξ (Prod.mk x ⁻¹' (Φ ⁻¹' s)) := by
      ext x
      exact Measure.map_apply (hΦ.comp (measurable_const.prodMk measurable_id)) hs
    rw [h_eq]
    exact measurable_measure_prodMk_left (hΦ hs)

/-- Definitional unfolding of `ProbabilityTheory.randomMapKernel`. -/
theorem randomMapKernel_def (μ_ξ : Measure Ω) [SFinite μ_ξ]
    (Φ : E × Ω → E) (hΦ : Measurable Φ) :
    randomMapKernel μ_ξ Φ hΦ =
      { toFun := fun x ↦ μ_ξ.map (fun ω ↦ Φ (x, ω))
        measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
          have h_eq : (fun x ↦ (μ_ξ.map (fun ω ↦ Φ (x, ω))) s) =
              fun x ↦ μ_ξ (Prod.mk x ⁻¹' (Φ ⁻¹' s)) := by
            ext x
            exact Measure.map_apply (hΦ.comp (measurable_const.prodMk measurable_id)) hs
          rw [h_eq]
          exact measurable_measure_prodMk_left (hΦ hs) } :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.randomMapKernel` at $x \in E$. -/
@[simp, grind =]
theorem randomMapKernel_apply (μ_ξ : Measure Ω) [SFinite μ_ξ]
    (Φ : E × Ω → E) (hΦ : Measurable Φ) (x : E) :
    randomMapKernel μ_ξ Φ hΦ x = μ_ξ.map (fun ω ↦ Φ (x, ω)) :=
  rfl

/-- Evaluation of `randomMapKernel μ_ξ Φ hΦ x` on a measurable set $s \subseteq E$. -/
theorem randomMapKernel_apply_measurableSet (μ_ξ : Measure Ω) [SFinite μ_ξ]
    (Φ : E × Ω → E) (hΦ : Measurable Φ) (x : E) {s : Set E} (hs : MeasurableSet s) :
    randomMapKernel μ_ξ Φ hΦ x s = μ_ξ {ω | Φ (x, ω) ∈ s} :=
  Measure.map_apply (hΦ.comp (measurable_const.prodMk measurable_id)) hs

/-- Factorization of `randomMapKernel` as the pushforward `(Kernel.id ×ₖ Kernel.const E μ_ξ).map Φ`
of the product kernel `Kernel.id ×ₖ Kernel.const E μ_ξ` along $\Phi$. -/
theorem randomMapKernel_eq_map_prod (μ_ξ : Measure Ω) [SFinite μ_ξ]
    (Φ : E × Ω → E) (hΦ : Measurable Φ) :
    randomMapKernel μ_ξ Φ hΦ = (Kernel.id ×ₖ Kernel.const E μ_ξ).map Φ := by
  ext x s hs
  rw [randomMapKernel_apply_measurableSet μ_ξ Φ hΦ x hs, Kernel.map_apply' _ hΦ x hs,
    Kernel.id_prod_apply' _ x (hΦ hs), Kernel.const_apply]
  rfl

/-- `randomMapKernel μ_ξ Φ hΦ` is s-finite whenever $\mu_\xi$ is s-finite. -/
instance instIsSFiniteKernelRandomMapKernel (μ_ξ : Measure Ω) [SFinite μ_ξ]
    (Φ : E × Ω → E) (hΦ : Measurable Φ) :
    IsSFiniteKernel (randomMapKernel μ_ξ Φ hΦ) := by
  rw [randomMapKernel_eq_map_prod]
  infer_instance

/-- `randomMapKernel μ_ξ Φ hΦ` is a finite kernel whenever $\mu_\xi$ is a finite measure. -/
instance instIsFiniteKernelRandomMapKernel (μ_ξ : Measure Ω) [IsFiniteMeasure μ_ξ]
    (Φ : E × Ω → E) (hΦ : Measurable Φ) :
    IsFiniteKernel (randomMapKernel μ_ξ Φ hΦ) := by
  rw [randomMapKernel_eq_map_prod]
  infer_instance

/-- When $\mu_\xi$ is a probability measure on $\Omega$, `randomMapKernel μ_ξ Φ hΦ` is a Markov
kernel on $E$. -/
instance instIsMarkovKernelRandomMapKernel (μ_ξ : Measure Ω) [IsProbabilityMeasure μ_ξ]
    (Φ : E × Ω → E) (hΦ : Measurable Φ) :
    IsMarkovKernel (randomMapKernel μ_ξ Φ hΦ) := by
  rw [randomMapKernel_eq_map_prod]
  exact Kernel.IsMarkovKernel.map _ hΦ

/-- Bochner expectation of any strongly measurable function $g : E \to F$ under
`randomMapKernel μ_ξ Φ hΦ x`. -/
theorem integral_randomMapKernel {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ_ξ : Measure Ω) [SFinite μ_ξ] (Φ : E × Ω → E) (hΦ : Measurable Φ)
    {g : E → F} (hg : StronglyMeasurable g) (x : E) :
    ∫ y, g y ∂randomMapKernel μ_ξ Φ hΦ x = ∫ ω, g (Φ (x, ω)) ∂μ_ξ := by
  rw [randomMapKernel_apply]
  exact integral_map_of_stronglyMeasurable (hΦ.comp (measurable_const.prodMk measurable_id)) hg

/-- Bochner expectation of a bounded continuous function $f \in C_b(E, \mathbb{R})$ under
`randomMapKernel μ_ξ Φ hΦ x` on a space with measurable open sets. -/
theorem integral_randomMapKernel_bcf [TopologicalSpace E] [OpensMeasurableSpace E]
    (μ_ξ : Measure Ω) [SFinite μ_ξ] (Φ : E × Ω → E) (hΦ : Measurable Φ)
    (f : E →ᵇ ℝ) (x : E) :
    ∫ y, f y ∂randomMapKernel μ_ξ Φ hΦ x = ∫ ω, f (Φ (x, ω)) ∂μ_ξ :=
  integral_randomMapKernel μ_ξ Φ hΦ f.continuous.measurable.stronglyMeasurable x

/-- **Stationarity characterization for random-map kernels**: for an s-finite noise measure
$\mu_\xi$ (in particular, any $\sigma$-finite or probability measure $\mu_\xi$), a measure $\pi$ on
$E$ is invariant for `randomMapKernel μ_ξ Φ hΦ` if and only if pushing forward the product measure
$\pi \times \mu_\xi$ along $\Phi$ yields $\pi$. -/
theorem randomMapKernel_invariant_iff (μ_ξ : Measure Ω) [SFinite μ_ξ]
    (Φ : E × Ω → E) (hΦ : Measurable Φ) (π : Measure E) :
    (randomMapKernel μ_ξ Φ hΦ).Invariant π ↔ (π.prod μ_ξ).map Φ = π := by
  rw [Kernel.Invariant, Measure.ext_iff, Measure.ext_iff]
  refine forall_congr' fun s ↦ imp_congr_right fun hs ↦ ?_
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.map_apply hΦ hs,
    Measure.prod_apply (hΦ hs)]
  have hlin : ∫⁻ x, randomMapKernel μ_ξ Φ hΦ x s ∂π = ∫⁻ x, μ_ξ (Prod.mk x ⁻¹' (Φ ⁻¹' s)) ∂π :=
    lintegral_congr fun x ↦ randomMapKernel_apply_measurableSet μ_ξ Φ hΦ x hs
  rw [hlin]

/-- **Feller continuity of random-map kernels**: on a first-countable topological space $E$ whose
$\sigma$-algebra contains all open sets, if $\mu_\xi$ is a finite measure on $\Omega$ and for
$\mu_\xi$-almost every $\omega \in \Omega$ the state map $x \mapsto \Phi(x, \omega)$ is continuous,
then `randomMapKernel μ_ξ Φ hΦ` is a Feller kernel. -/
theorem isFellerKernel_randomMapKernel [TopologicalSpace E] [FirstCountableTopology E]
    [OpensMeasurableSpace E] (μ_ξ : Measure Ω) [IsFiniteMeasure μ_ξ]
    (Φ : E × Ω → E) (hΦ : Measurable Φ)
    (hcont : ∀ᵐ ω ∂μ_ξ, Continuous (fun x ↦ Φ (x, ω))) :
    IsFellerKernel (randomMapKernel μ_ξ Φ hΦ) where
  continuous_integral f := by
    rw [continuous_iff_continuousAt]
    intro x₀
    have h_eq : (fun x ↦ ∫ y, f y ∂randomMapKernel μ_ξ Φ hΦ x) =
        fun x ↦ ∫ ω, f (Φ (x, ω)) ∂μ_ξ := by
      ext x
      exact integral_randomMapKernel_bcf μ_ξ Φ hΦ f x
    rw [h_eq, ContinuousAt]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖) ?_ ?_
      (integrable_const ‖f‖) ?_
    · exact Eventually.of_forall fun x ↦
        (f.continuous.measurable.comp
          (hΦ.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    · exact Eventually.of_forall fun x ↦ Eventually.of_forall fun ω ↦ f.norm_coe_le_norm (Φ (x, ω))
    · filter_upwards [hcont] with ω hω
      exact (f.continuous.comp hω).continuousAt

/-- Deterministic-in-every-realization specialization of `isFellerKernel_randomMapKernel`: if
$x \mapsto \Phi(x, \omega)$ is continuous for every $\omega \in \Omega$, then
`randomMapKernel μ_ξ Φ hΦ` is a Feller kernel. -/
theorem isFellerKernel_randomMapKernel_of_continuous_right [TopologicalSpace E]
    [FirstCountableTopology E] [OpensMeasurableSpace E] (μ_ξ : Measure Ω) [IsFiniteMeasure μ_ξ]
    (Φ : E × Ω → E) (hΦ : Measurable Φ) (hcont : ∀ ω, Continuous (fun x ↦ Φ (x, ω))) :
    IsFellerKernel (randomMapKernel μ_ξ Φ hΦ) :=
  isFellerKernel_randomMapKernel μ_ξ Φ hΦ (Eventually.of_forall hcont)

/-- Jointly continuous specialization of `isFellerKernel_randomMapKernel`: if
$\Phi : E \times \Omega \to E$ is jointly continuous on $E \times \Omega$, then
`randomMapKernel μ_ξ Φ hΦ` is a Feller kernel. -/
theorem isFellerKernel_randomMapKernel_of_continuous [TopologicalSpace E]
    [FirstCountableTopology E] [OpensMeasurableSpace E] [TopologicalSpace Ω]
    (μ_ξ : Measure Ω) [IsFiniteMeasure μ_ξ] {Φ : E × Ω → E} (hΦ_meas : Measurable Φ)
    (hΦ_cont : Continuous Φ) :
    IsFellerKernel (randomMapKernel μ_ξ Φ hΦ_meas) :=
  isFellerKernel_randomMapKernel_of_continuous_right μ_ξ Φ hΦ_meas fun _ ↦
    hΦ_cont.comp (continuous_id.prodMk continuous_const)

end RandomMapKernel

/-! ### 3. Weak continuity of kernel pushforward and discrete-time Krylov–Bogolyubov stationarity -/

section KrylovBogolyubov

section MeasurableOnly

variable {E : Type*} [MeasurableSpace E]

/-- Bundled one-step Markov pushforward $\mu \mapsto \kappa \circ \mu$ on
`MeasureTheory.ProbabilityMeasure E`. -/
noncomputable def bindProbMeasure (κ : Kernel E E) [IsMarkovKernel κ]
    (μ : ProbabilityMeasure E) : ProbabilityMeasure E :=
  ⟨κ ∘ₘ (μ : Measure E), inferInstance⟩

/-- Definitional unfolding of `ProbabilityTheory.bindProbMeasure`. -/
theorem bindProbMeasure_def (κ : Kernel E E) [IsMarkovKernel κ] (μ : ProbabilityMeasure E) :
    bindProbMeasure κ μ = ⟨κ ∘ₘ (μ : Measure E), inferInstance⟩ :=
  rfl

/-- Underlying measure of `bindProbMeasure κ μ`. -/
@[simp, grind =]
theorem coe_bindProbMeasure (κ : Kernel E E) [IsMarkovKernel κ] (μ : ProbabilityMeasure E) :
    (bindProbMeasure κ μ : Measure E) = κ ∘ₘ (μ : Measure E) :=
  rfl

/-- Pushing forward a probability measure along `Kernel.id` is the identity map. -/
@[simp, grind =]
theorem bindProbMeasure_id (μ : ProbabilityMeasure E) :
    bindProbMeasure (Kernel.id : Kernel E E) μ = μ :=
  Subtype.ext Measure.id_comp

/-- Pushing forward along a composition of Markov kernels composes the pushforward maps. -/
@[simp, grind =]
theorem bindProbMeasure_comp (η κ : Kernel E E) [IsMarkovKernel η] [IsMarkovKernel κ]
    (μ : ProbabilityMeasure E) :
    bindProbMeasure (η ∘ₖ κ) μ = bindProbMeasure η (bindProbMeasure κ μ) :=
  Subtype.ext Measure.comp_assoc.symm

/-- Iterating `bindProbMeasure κ` $n$ times coincides with `bindProbMeasure (κ ^ n)`. -/
theorem iterate_bindProbMeasure (κ : Kernel E E) [IsMarkovKernel κ] (n : ℕ)
    (μ : ProbabilityMeasure E) :
    (bindProbMeasure κ)^[n] μ = bindProbMeasure (κ ^ n) μ := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply]
    refine ProbabilityMeasure.toMeasure_injective ?_
    have h0 : (κ ^ 0 : Kernel E E) = Kernel.id := pow_zero κ
    rw [coe_bindProbMeasure, h0, Measure.id_comp]
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih]
    refine ProbabilityMeasure.toMeasure_injective ?_
    have hs : (κ ^ (n + 1) : Kernel E E) = κ ∘ₖ (κ ^ n) := _root_.pow_succ' κ n
    rw [coe_bindProbMeasure, coe_bindProbMeasure, coe_bindProbMeasure, hs, Measure.comp_assoc]

/-- Fixed points of `bindProbMeasure κ` on `ProbabilityMeasure E` are precisely $\kappa$-invariant
probability measures. -/
@[simp, grind =]
theorem isFixedPt_bindProbMeasure_iff (κ : Kernel E E) [IsMarkovKernel κ]
    (μ : ProbabilityMeasure E) :
    Function.IsFixedPt (bindProbMeasure κ) μ ↔ κ.Invariant (μ : Measure E) := by
  rw [Function.IsFixedPt, ← ProbabilityMeasure.toMeasure_injective.eq_iff]
  rfl

/-- The $(n + 1)$-step Cesàro empirical average
$\bar\mu_n = \frac{1}{n + 1} \sum_{k=0}^{n} (\kappa_*)^k \mu_0$ in `ProbabilityMeasure E` starting
from $\mu_0$. -/
noncomputable def cesaroProbMeasure (κ : Kernel E E) [IsMarkovKernel κ]
    (μ₀ : ProbabilityMeasure E) (n : ℕ) : ProbabilityMeasure E :=
  ⟨((n + 1 : ℝ≥0)⁻¹) • ∑ k ∈ Finset.range (n + 1),
    (((bindProbMeasure κ)^[k] μ₀ : ProbabilityMeasure E) : Measure E),
    ⟨by
      simp only [Measure.coe_nnreal_smul_apply, sum_apply, measure_univ,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hne : ((n : ℝ≥0) + 1) ≠ 0 := by positivity
      have hcast : ((n + 1 : ℕ) : ℝ≥0∞) = (((n : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞) := by simp
      rw [hcast, ← ENNReal.coe_mul, inv_mul_cancel₀ hne, ENNReal.coe_one]⟩⟩

/-- Definitional unfolding of `ProbabilityTheory.cesaroProbMeasure`. -/
theorem cesaroProbMeasure_def (κ : Kernel E E) [IsMarkovKernel κ]
    (μ₀ : ProbabilityMeasure E) (n : ℕ) :
    cesaroProbMeasure κ μ₀ n =
      ⟨((n + 1 : ℝ≥0)⁻¹) • ∑ k ∈ Finset.range (n + 1),
        (((bindProbMeasure κ)^[k] μ₀ : ProbabilityMeasure E) : Measure E),
        (cesaroProbMeasure κ μ₀ n).prop⟩ :=
  rfl

/-- Underlying measure of `cesaroProbMeasure κ μ₀ n`. -/
@[simp, grind =]
theorem coe_cesaroProbMeasure (κ : Kernel E E) [IsMarkovKernel κ]
    (μ₀ : ProbabilityMeasure E) (n : ℕ) :
    (cesaroProbMeasure κ μ₀ n : Measure E) =
      ((n + 1 : ℝ≥0)⁻¹) • ∑ k ∈ Finset.range (n + 1),
        (((bindProbMeasure κ)^[k] μ₀ : ProbabilityMeasure E) : Measure E) :=
  rfl

/-- The image of `Set.univ : Set (ProbabilityMeasure E)` in `Measure E` is convex over `ℝ≥0`. -/
theorem convex_univ_probabilityMeasure :
    Convex ℝ≥0 (((↑) : ProbabilityMeasure E → Measure E) '' Set.univ) := by
  rintro _ ⟨μ₁, -, rfl⟩ _ ⟨μ₂, -, rfl⟩ a b _ _ hab
  have hprob : IsProbabilityMeasure (a • (μ₁ : Measure E) + b • (μ₂ : Measure E)) := ⟨by
    simp only [add_apply, Measure.coe_nnreal_smul_apply, measure_univ, mul_one,
      ← ENNReal.coe_add, hab, ENNReal.coe_one]⟩
  exact ⟨⟨a • (μ₁ : Measure E) + b • (μ₂ : Measure E), hprob⟩, mem_univ _, rfl⟩

end MeasurableOnly

section OpensMeasurable

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- Bochner integral of $f \in C_b(E, \mathbb{R})$ against the kernel-measure composition
$\kappa \circ_m \mu$ for a Markov kernel $\kappa$ and finite measure $\mu$. -/
@[simp, grind =]
theorem integral_bind_bcf (κ : Kernel E E) [IsMarkovKernel κ]
    (μ : Measure E) [IsFiniteMeasure μ] (f : E →ᵇ ℝ) :
    ∫ y, f y ∂(κ ∘ₘ μ) = ∫ x, ∫ y, f y ∂κ x ∂μ := by
  rw [Measure.comp_eq_comp_const_apply,
    Kernel.integral_comp (f.integrable ((κ ∘ₖ Kernel.const Unit μ) ())), Kernel.const_apply]

/-- Bochner integral of $f \in C_b(E, \mathbb{R})$ against `bindProbMeasure κ μ`. -/
theorem integral_bindProbMeasure_bcf (κ : Kernel E E) [IsMarkovKernel κ]
    (μ : ProbabilityMeasure E) (f : E →ᵇ ℝ) :
    ∫ y, f y ∂(bindProbMeasure κ μ : Measure E) = ∫ x, ∫ y, f y ∂κ x ∂(μ : Measure E) :=
  integral_bind_bcf κ (μ : Measure E) f

/-- For a Feller Markov kernel $\kappa$, integrating $f \in C_b(E, \mathbb{R})$ against
`bindProbMeasure κ μ` equals integrating `kernelPullbackBCF κ f` against $\mu$. -/
theorem integral_bindProbMeasure_eq_kernelPullbackBCF (κ : Kernel E E) [IsMarkovKernel κ]
    [IsFellerKernel κ] (μ : ProbabilityMeasure E) (f : E →ᵇ ℝ) :
    ∫ y, f y ∂(bindProbMeasure κ μ : Measure E) =
      ∫ x, kernelPullbackBCF κ f x ∂(μ : Measure E) :=
  integral_bindProbMeasure_bcf κ μ f

/-- **Weak continuity of Markov kernel pushforward**: on a topological measurable space $E$ with
measurable open sets, if $\kappa$ is a Feller Markov kernel on $E$, then
`bindProbMeasure κ : ProbabilityMeasure E → ProbabilityMeasure E` is continuous in the topology of
weak convergence. -/
theorem continuous_bindProbMeasure (κ : Kernel E E) [IsMarkovKernel κ] [IsFellerKernel κ] :
    Continuous (bindProbMeasure κ) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro f
  simp_rw [integral_bindProbMeasure_eq_kernelPullbackBCF]
  exact ProbabilityMeasure.continuous_integral (kernelPullbackBCF κ f)

/-- Bochner integral of $f \in C_b(E, \mathbb{R})$ against the Cesàro average
`cesaroProbMeasure κ μ₀ n`. -/
theorem integral_cesaroProbMeasure_bcf (κ : Kernel E E) [IsMarkovKernel κ]
    (μ₀ : ProbabilityMeasure E) (n : ℕ) (f : E →ᵇ ℝ) :
    ∫ x, f x ∂(cesaroProbMeasure κ μ₀ n : Measure E) =
      ((n : ℝ) + 1)⁻¹ *
        ∑ k ∈ Finset.range (n + 1), ∫ x, f x ∂((bindProbMeasure κ)^[k] μ₀ : Measure E) := by
  rw [coe_cesaroProbMeasure, integral_smul_nnreal_measure,
    integral_finsetSum_measure fun k _ ↦ f.integrable _, NNReal.smul_def]
  simp [NNReal.coe_inv]

/-- **Cesàro telescoping bound**: for every Markov kernel $\kappa$, initial distribution $\mu_0$,
observable $f \in C_b(E, \mathbb{R})$, and horizon $n \in \mathbb{N}$,
$\bigl|\int f\,\mathrm{d}(\kappa_* \bar\mu_n) - \int f\,\mathrm{d}\bar\mu_n\bigr|
\le \frac{2\,\|f\|_\infty}{n + 1}$. -/
theorem abs_integral_bindProbMeasure_cesaroProbMeasure_sub_le (κ : Kernel E E) [IsMarkovKernel κ]
    (μ₀ : ProbabilityMeasure E) (f : E →ᵇ ℝ) (n : ℕ) :
    |∫ x, f x ∂(bindProbMeasure κ (cesaroProbMeasure κ μ₀ n) : Measure E) -
        ∫ x, f x ∂(cesaroProbMeasure κ μ₀ n : Measure E)| ≤
      2 * ‖f‖ / (n + 1 : ℝ) := by
  let u : ℕ → ℝ := fun k ↦ ∫ x, f x ∂((bindProbMeasure κ)^[k] μ₀ : Measure E)
  have hu_le (k : ℕ) : |u k| ≤ ‖f‖ := by
    have h := norm_integral_le_of_norm_le_const (μ := ((bindProbMeasure κ)^[k] μ₀ : Measure E))
      (Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)
    simpa [u, Real.norm_eq_abs] using h
  have hbind_sum :
      ∫ y, f y ∂(bindProbMeasure κ (cesaroProbMeasure κ μ₀ n) : Measure E) =
        ((n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), u (k + 1) := by
    have hpush : (bindProbMeasure κ (cesaroProbMeasure κ μ₀ n) : Measure E) =
        ((n + 1 : ℝ≥0)⁻¹) • ∑ k ∈ Finset.range (n + 1),
          (((bindProbMeasure κ)^[k + 1] μ₀ : ProbabilityMeasure E) : Measure E) := by
      have hsmul : ∀ (c : ℝ≥0) (μ : Measure E), c • μ = (c : ℝ≥0∞) • μ := fun _ _ ↦ rfl
      rw [coe_bindProbMeasure, coe_cesaroProbMeasure, hsmul, hsmul, Measure.comp_smul]
      congr 1
      have hfin : ∀ s : Finset ℕ,
          κ ∘ₘ (∑ k ∈ s, (((bindProbMeasure κ)^[k] μ₀ : ProbabilityMeasure E) : Measure E)) =
            ∑ k ∈ s, (((bindProbMeasure κ)^[k + 1] μ₀ : ProbabilityMeasure E) : Measure E) := by
        intro s
        induction s using Finset.cons_induction_on with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, Measure.comp_add, ih, Function.iterate_succ_apply',
            coe_bindProbMeasure]
      exact hfin (Finset.range (n + 1))
    rw [hpush, integral_smul_nnreal_measure,
      integral_finsetSum_measure fun k _ ↦ f.integrable _, NNReal.smul_def]
    simp [u, NNReal.coe_inv]
  rw [hbind_sum, integral_cesaroProbMeasure_bcf]
  change |((n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), u (k + 1) -
      ((n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), u k| ≤ 2 * ‖f‖ / (n + 1 : ℝ)
  have htele : (∑ k ∈ Finset.range (n + 1), u (k + 1)) - ∑ k ∈ Finset.range (n + 1), u k =
      u (n + 1) - u 0 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_range_sub u (n + 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [← mul_sub, htele, abs_mul, abs_of_pos (inv_pos.mpr hn_pos), inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hn_pos.le
  linarith [abs_sub (u (n + 1)) (u 0), hu_le (n + 1), hu_le 0]

/-- Along `atTop`, the bounded-continuous expectation discrepancy between
`bindProbMeasure κ (cesaroProbMeasure κ μ₀ n)` and `cesaroProbMeasure κ μ₀ n` converges to $0$. -/
theorem tendsto_integral_bindProbMeasure_cesaroProbMeasure_sub (κ : Kernel E E) [IsMarkovKernel κ]
    (μ₀ : ProbabilityMeasure E) (f : E →ᵇ ℝ) :
    Tendsto (fun n ↦ ∫ x, f x ∂(bindProbMeasure κ (cesaroProbMeasure κ μ₀ n) : Measure E) -
        ∫ x, f x ∂(cesaroProbMeasure κ μ₀ n : Measure E)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun n : ℕ ↦ 2 * ‖f‖ / (n + 1 : ℝ)) ?_ ?_
  · intro n
    rw [Real.norm_eq_abs]
    exact abs_integral_bindProbMeasure_cesaroProbMeasure_sub_le κ μ₀ f n
  · simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := 2 * ‖f‖)).mul tendsto_one_div_add_atTop_nhds_zero_nat

end OpensMeasurable

section BorelOuterApprox

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [HasOuterApproxClosed E]
  [BorelSpace E]

/-- **Krylov–Bogolyubov Theorem on Compact Convex Sets**: on a Borel space $E$ satisfying
`HasOuterApproxClosed`, if $\kappa$ is a Feller Markov kernel on $E$ and
$K \subseteq \mathcal{P}(E)$ is nonempty, weakly compact, $\mathbb{R}_{\ge 0}$-convex in
`Measure E`, and forward-invariant under `bindProbMeasure κ`, then $K$ contains at least one
$\kappa$-invariant probability measure. -/
theorem exists_invariant_mem_of_isCompact_convex (κ : Kernel E E) [IsMarkovKernel κ]
    [IsFellerKernel κ] {K : Set (ProbabilityMeasure E)} (hne : K.Nonempty)
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ≥0 (((↑) : ProbabilityMeasure E → Measure E) '' K))
    (hmaps : MapsTo (bindProbMeasure κ) K K) :
    ∃ μ ∈ K, κ.Invariant (μ : Measure E) := by
  obtain ⟨μ, hμK, hfix⟩ := exists_isFixedPt_probabilityMeasure hne hK_compact hK_convex
    (continuous_bindProbMeasure κ).continuousOn hmaps
  exact ⟨μ, hμK, (isFixedPt_bindProbMeasure_iff κ μ).mp hfix⟩

/-- **Krylov–Bogolyubov Theorem under Weak Compactness of `ProbabilityMeasure E`**: if $E$ is a
nonempty Borel space satisfying `HasOuterApproxClosed` such that `ProbabilityMeasure E` is compact,
every Feller Markov kernel $\kappa$ on $E$ admits an invariant `ProbabilityMeasure E`. -/
theorem exists_invariant_of_compactSpace_probabilityMeasure [CompactSpace (ProbabilityMeasure E)]
    [Nonempty E] (κ : Kernel E E) [IsMarkovKernel κ] [IsFellerKernel κ] :
    ∃ π : ProbabilityMeasure E, κ.Invariant (π : Measure E) := by
  obtain ⟨x₀⟩ := ‹Nonempty E›
  have hne : (Set.univ : Set (ProbabilityMeasure E)).Nonempty :=
    ⟨⟨Measure.dirac x₀, inferInstance⟩, mem_univ _⟩
  obtain ⟨π, -, hπ⟩ := exists_invariant_mem_of_isCompact_convex κ hne isCompact_univ
    convex_univ_probabilityMeasure (mapsTo_univ _ _)
  exact ⟨π, hπ⟩

/-- Measure-level Krylov–Bogolyubov theorem when `ProbabilityMeasure E` is compact. -/
theorem exists_invariant_isProbabilityMeasure_of_compactSpace_probabilityMeasure
    [CompactSpace (ProbabilityMeasure E)] [Nonempty E]
    (κ : Kernel E E) [IsMarkovKernel κ] [IsFellerKernel κ] :
    ∃ π : Measure E, IsProbabilityMeasure π ∧ κ.Invariant π := by
  obtain ⟨π, hπ⟩ := exists_invariant_of_compactSpace_probabilityMeasure κ
  exact ⟨(π : Measure E), π.prop, hπ⟩

/-- **Krylov–Bogolyubov Theorem on Compact Hausdorff Spaces with `HasOuterApproxClosed`**: on a
nonempty compact Hausdorff Borel space $E$ satisfying `HasOuterApproxClosed`, every Feller Markov
kernel $\kappa$ on $E$ admits an invariant Borel probability measure. -/
theorem exists_invariant_isProbabilityMeasure_of_hasOuterApproxClosed [T2Space E]
    [CompactSpace E] [Nonempty E] (κ : Kernel E E) [IsMarkovKernel κ] [IsFellerKernel κ] :
    ∃ π : Measure E, IsProbabilityMeasure π ∧ κ.Invariant π :=
  exists_invariant_isProbabilityMeasure_of_compactSpace_probabilityMeasure κ

/-- **Cesàro Cluster-Point Stationarity Theorem**: on a Borel space $E$ satisfying
`HasOuterApproxClosed`, if $\kappa$ is a Feller Markov kernel on $E$ and $\pi \in \mathcal{P}(E)$ is
a weak cluster point of `cesaroProbMeasure κ μ₀` along `atTop`, then $\pi$ is $\kappa$-invariant. -/
theorem invariant_of_mapClusterPt_cesaroProbMeasure (κ : Kernel E E) [IsMarkovKernel κ]
    [IsFellerKernel κ] {μ₀ π : ProbabilityMeasure E}
    (hπ : MapClusterPt π atTop (cesaroProbMeasure κ μ₀)) :
    κ.Invariant (π : Measure E) := by
  rw [← isFixedPt_bindProbMeasure_iff, Function.IsFixedPt]
  refine injective_toWeakDualBCF ?_
  refine ContinuousLinearMap.ext fun f ↦ ?_
  change ∫ x, f x ∂(bindProbMeasure κ π : Measure E) = ∫ x, f x ∂(π : Measure E)
  rcases mapClusterPt_iff_ultrafilter.mp hπ with ⟨U, hU_le, hU_lim⟩
  have hpush_lim : Tendsto (fun n ↦ bindProbMeasure κ (cesaroProbMeasure κ μ₀ n))
      U (𝓝 (bindProbMeasure κ π)) :=
    (continuous_bindProbMeasure κ).continuousAt.tendsto.comp hU_lim
  have hdiff_lim₁ :
      Tendsto (fun n ↦ ∫ x, f x ∂(bindProbMeasure κ (cesaroProbMeasure κ μ₀ n) : Measure E) -
          ∫ x, f x ∂(cesaroProbMeasure κ μ₀ n : Measure E))
        U (𝓝 (∫ x, f x ∂(bindProbMeasure κ π : Measure E) - ∫ x, f x ∂(π : Measure E))) :=
    ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hpush_lim f).sub
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hU_lim f))
  have hdiff_lim₂ :
      Tendsto (fun n ↦ ∫ x, f x ∂(bindProbMeasure κ (cesaroProbMeasure κ μ₀ n) : Measure E) -
          ∫ x, f x ∂(cesaroProbMeasure κ μ₀ n : Measure E))
        U (𝓝 0) :=
    (tendsto_integral_bindProbMeasure_cesaroProbMeasure_sub κ μ₀ f).mono_left hU_le
  exact sub_eq_zero.mp (tendsto_nhds_unique hdiff_lim₁ hdiff_lim₂)

/-- When `ProbabilityMeasure E` is compact, every initial distribution $\mu_0$ admits a weak cluster
point of `cesaroProbMeasure κ μ₀` along `atTop` that is $\kappa$-invariant. -/
theorem exists_mapClusterPt_cesaroProbMeasure_and_invariant [CompactSpace (ProbabilityMeasure E)]
    (κ : Kernel E E) [IsMarkovKernel κ] [IsFellerKernel κ] (μ₀ : ProbabilityMeasure E) :
    ∃ π : ProbabilityMeasure E,
      MapClusterPt π atTop (cesaroProbMeasure κ μ₀) ∧ κ.Invariant (π : Measure E) := by
  obtain ⟨π, -, hπ⟩ := isCompact_univ.exists_mapClusterPt
    (u := cesaroProbMeasure κ μ₀) (f := atTop) (by simp)
  exact ⟨π, hπ, invariant_of_mapClusterPt_cesaroProbMeasure κ hπ⟩

end BorelOuterApprox

/-- **Discrete-Time Krylov–Bogolyubov Theorem on Compact Metrizable Spaces**: on every nonempty
compact metrizable Borel space $E$, every Feller Markov kernel $\kappa$ on $E$ admits at least one
invariant Borel probability measure $\pi$. -/
theorem exists_invariant_isProbabilityMeasure {E : Type*} [TopologicalSpace E] [MetrizableSpace E]
    [CompactSpace E] [MeasurableSpace E] [BorelSpace E] [Nonempty E]
    (κ : Kernel E E) [IsMarkovKernel κ] [IsFellerKernel κ] :
    ∃ π : Measure E, IsProbabilityMeasure π ∧ κ.Invariant π :=
  exists_invariant_isProbabilityMeasure_of_hasOuterApproxClosed κ

end KrylovBogolyubov

/-! ### 4. Concrete `[Nontrivial]` witnesses and sharpness counterexamples -/

section WitnessesAndSharpness

/-- Fair Bernoulli probability measure
$\frac{1}{2}(\delta_{\mathrm{false}} + \delta_{\mathrm{true}})$ on `Bool`. -/
noncomputable def dyadicCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0) • (Measure.dirac false + Measure.dirac true)

/-- Definitional unfolding of `ProbabilityTheory.dyadicCoinMeasure`. -/
theorem dyadicCoinMeasure_def :
    dyadicCoinMeasure = (2⁻¹ : ℝ≥0) • (Measure.dirac false + Measure.dirac true) :=
  rfl

/-- `dyadicCoinMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureDyadicCoinMeasure :
    IsProbabilityMeasure dyadicCoinMeasure := ⟨by
  rw [dyadicCoinMeasure_def]
  simp only [Measure.coe_nnreal_smul_apply, add_apply, Measure.dirac_apply_of_mem (mem_univ _)]
  rw [one_add_one_eq_two, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩

/-- Each singleton $\{b\} \subseteq \mathrm{Bool}$ has `dyadicCoinMeasure` mass $1 / 2$. -/
@[simp, grind =]
theorem dyadicCoinMeasure_apply_singleton (b : Bool) :
    dyadicCoinMeasure {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [dyadicCoinMeasure_def]
  cases b <;> simp

/-- Random dyadic affine contraction $\Phi(x, b) = (x + \mathbf{1}_{b}) / 2$ on the compact unit
interval $[0, 1] \subseteq \mathbb{R}$. -/
noncomputable def dyadicContractionMap (p : Set.Icc (0 : ℝ) 1 × Bool) : Set.Icc (0 : ℝ) 1 :=
  ⟨((p.1 : ℝ) + if p.2 then 1 else 0) / 2, by
    refine ⟨?_, ?_⟩ <;> split_ifs <;> linarith [p.1.property.1, p.1.property.2]⟩

/-- Definitional unfolding of `ProbabilityTheory.dyadicContractionMap`. -/
theorem dyadicContractionMap_def (p : Set.Icc (0 : ℝ) 1 × Bool) :
    dyadicContractionMap p =
      ⟨((p.1 : ℝ) + if p.2 then 1 else 0) / 2, by
        refine ⟨?_, ?_⟩ <;> split_ifs <;> linarith [p.1.property.1, p.1.property.2]⟩ :=
  rfl

/-- Real coordinate of `dyadicContractionMap p`. -/
@[simp, grind =]
theorem coe_dyadicContractionMap (p : Set.Icc (0 : ℝ) 1 × Bool) :
    (dyadicContractionMap p : ℝ) = ((p.1 : ℝ) + if p.2 then 1 else 0) / 2 :=
  rfl

/-- Joint continuity of `dyadicContractionMap` on $[0, 1] \times \mathrm{Bool}$. -/
theorem continuous_dyadicContractionMap : Continuous dyadicContractionMap := by
  refine Continuous.subtype_mk ?_ _
  have hbool : Continuous (fun b : Bool ↦ if b then (1 : ℝ) else 0) :=
    continuous_of_discreteTopology
  exact ((continuous_subtypeVal.comp continuous_fst).add
    (hbool.comp continuous_snd)).div_const 2

/-- Joint measurability of `dyadicContractionMap` on $[0, 1] \times \mathrm{Bool}$. -/
theorem measurable_dyadicContractionMap : Measurable dyadicContractionMap :=
  continuous_dyadicContractionMap.measurable

/-- Stochastic dyadic contraction Markov kernel on $[0, 1]$, sending $x$ to
$\frac{1}{2}\delta_{x/2} + \frac{1}{2}\delta_{(x+1)/2}$. -/
noncomputable def dyadicContractionKernel :
    Kernel (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) :=
  randomMapKernel dyadicCoinMeasure dyadicContractionMap measurable_dyadicContractionMap

/-- Definitional unfolding of `ProbabilityTheory.dyadicContractionKernel`. -/
theorem dyadicContractionKernel_def :
    dyadicContractionKernel =
      randomMapKernel dyadicCoinMeasure dyadicContractionMap measurable_dyadicContractionMap :=
  rfl

/-- `dyadicContractionKernel` is a Markov kernel on $[0, 1]$. -/
instance instIsMarkovKernelDyadicContractionKernel : IsMarkovKernel dyadicContractionKernel := by
  rw [dyadicContractionKernel_def]
  infer_instance

/-- `dyadicContractionKernel` is a Feller kernel on $[0, 1]$. -/
theorem isFellerKernel_dyadicContractionKernel : IsFellerKernel dyadicContractionKernel := by
  rw [dyadicContractionKernel_def]
  exact isFellerKernel_randomMapKernel_of_continuous dyadicCoinMeasure
    measurable_dyadicContractionMap continuous_dyadicContractionMap

/-- `dyadicContractionKernel` is genuinely stochastic: from state $0 \in [0, 1]$, it assigns mass
$1 / 2$ to $\{0\}$ (neither $0$ nor $1$). -/
theorem dyadicContractionKernel_zero_singleton_zero :
    dyadicContractionKernel ⟨0, by norm_num⟩ {⟨0, by norm_num⟩} = (2 : ℝ≥0∞)⁻¹ := by
  rw [dyadicContractionKernel_def,
    randomMapKernel_apply_measurableSet _ _ _ _ (measurableSet_singleton _)]
  have hset : {b : Bool | dyadicContractionMap (⟨0, by norm_num⟩, b) ∈
      ({⟨0, by norm_num⟩} : Set (Set.Icc (0 : ℝ) 1))} = {false} := by
    ext b
    cases b <;> simp [Subtype.ext_iff]
  rw [hset, dyadicCoinMeasure_apply_singleton]

/-- Positive Krylov–Bogolyubov witness: `dyadicContractionKernel` admits an invariant Borel
probability measure on $[0, 1]$. -/
theorem exists_invariant_dyadicContractionKernel :
    ∃ π : Measure (Set.Icc (0 : ℝ) 1),
      IsProbabilityMeasure π ∧ dyadicContractionKernel.Invariant π := by
  have : IsFellerKernel dyadicContractionKernel := isFellerKernel_dyadicContractionKernel
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  exact exists_invariant_isProbabilityMeasure dyadicContractionKernel

/-- Combined `[Nontrivial]` non-vacuity witness for random-map Feller kernels and Krylov–Bogolyubov
stationarity on $[0, 1]$. -/
theorem exists_nontrivial_randomMapKernel_feller_invariant :
    ∃ (E : Type) (_ : Nontrivial E) (_ : TopologicalSpace E) (_ : MetrizableSpace E)
      (_ : CompactSpace E) (_ : MeasurableSpace E) (_ : BorelSpace E)
      (Ω : Type) (_ : MeasurableSpace Ω) (μ_ξ : Measure Ω) (_ : IsProbabilityMeasure μ_ξ)
      (Φ : E × Ω → E) (hΦ : Measurable Φ),
      IsMarkovKernel (randomMapKernel μ_ξ Φ hΦ) ∧
      IsFellerKernel (randomMapKernel μ_ξ Φ hΦ) ∧
      (∃ x y : E, randomMapKernel μ_ξ Φ hΦ x {y} = (2 : ℝ≥0∞)⁻¹) ∧
      ∃ π : Measure E, IsProbabilityMeasure π ∧ (randomMapKernel μ_ξ Φ hΦ).Invariant π := by
  have hnt : Nontrivial (Set.Icc (0 : ℝ) 1) :=
    ⟨⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩
  refine ⟨Set.Icc (0 : ℝ) 1, hnt, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Bool, inferInstance, dyadicCoinMeasure, inferInstance,
    dyadicContractionMap, measurable_dyadicContractionMap, inferInstance,
    isFellerKernel_dyadicContractionKernel,
    ⟨⟨0, by norm_num⟩, ⟨0, by norm_num⟩, dyadicContractionKernel_zero_singleton_zero⟩,
    exists_invariant_dyadicContractionKernel⟩

/-- Strictly increasing bounded continuous sigmoidal test function $x \mapsto x / (1 + |x|)$ on
$\mathbb{R}$, used to refute translation-invariant probability measures. -/
private noncomputable def softSignBCF : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ ↦ x / (1 + |x|))
    (continuous_id.div (continuous_const.add continuous_abs) fun x ↦ by positivity) 1
    fun x ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + |x|)]
      exact (div_le_one (by positivity)).mpr (by linarith [abs_nonneg x])

private lemma softSignBCF_strictMono : StrictMono (softSignBCF : ℝ → ℝ) := by
  intro x y hxy
  change x / (1 + |x|) < y / (1 + |y|)
  have hx : 0 < 1 + |x| := by positivity
  have hy : 0 < 1 + |y| := by positivity
  rw [div_lt_div_iff₀ hx hy]
  rcases le_or_gt 0 x with hx0 | hx0
  · have hy0 : 0 ≤ y := hx0.trans hxy.le
    rw [abs_of_nonneg hx0, abs_of_nonneg hy0]
    nlinarith
  · rcases le_or_gt 0 y with hy0 | hy0
    · rw [abs_of_neg hx0, abs_of_nonneg hy0]
      have h1 : x * (1 + y) < 0 := mul_neg_of_neg_of_pos hx0 (by linarith)
      have h2 : 0 ≤ y * (1 + -x) := mul_nonneg hy0 (by linarith)
      linarith
    · rw [abs_of_neg hx0, abs_of_neg hy0]
      nlinarith

/-- Deterministic unit-shift Markov kernel $x \mapsto \delta_{x + 1}$ on $\mathbb{R}$. -/
noncomputable def realShiftKernel : Kernel ℝ ℝ :=
  Kernel.deterministic (fun x : ℝ ↦ x + 1) (by fun_prop)

/-- Definitional unfolding of `ProbabilityTheory.realShiftKernel`. -/
theorem realShiftKernel_def :
    realShiftKernel = Kernel.deterministic (fun x : ℝ ↦ x + 1) (by fun_prop) :=
  rfl

/-- `realShiftKernel` is a Markov kernel on $\mathbb{R}$. -/
instance instIsMarkovKernelRealShiftKernel : IsMarkovKernel realShiftKernel := by
  rw [realShiftKernel_def]
  infer_instance

/-- `realShiftKernel` is a Feller kernel on $\mathbb{R}$. -/
theorem isFellerKernel_realShiftKernel : IsFellerKernel realShiftKernel := by
  rw [realShiftKernel_def]
  exact isFellerKernel_deterministic (by fun_prop)

/-- **Sharpness of compactness**: no probability measure $\pi$ on $\mathbb{R}$ is invariant under
the Feller Markov kernel `realShiftKernel`. -/
theorem not_invariant_realShiftKernel (π : Measure ℝ) [IsProbabilityMeasure π] :
    ¬ realShiftKernel.Invariant π := by
  intro hinv
  have hmap : π.map (fun x : ℝ ↦ x + 1) = π := by
    rwa [Kernel.Invariant, realShiftKernel_def, Measure.deterministic_comp_eq_map] at hinv
  have hint_shift : ∫ x, softSignBCF (x + 1) ∂π = ∫ x, softSignBCF x ∂π := by
    have h := integral_map_of_stronglyMeasurable (μ := π) (φ := fun x : ℝ ↦ x + 1) (by fun_prop)
      softSignBCF.continuous.measurable.stronglyMeasurable
    rw [hmap] at h
    exact h.symm
  have hint_sub : ∫ x, (softSignBCF (x + 1) - softSignBCF x) ∂π = 0 := by
    have hf1 : Integrable (fun x ↦ softSignBCF (x + 1)) π :=
      (softSignBCF.compContinuous ⟨fun x : ℝ ↦ x + 1, by fun_prop⟩).integrable π
    have hf0 : Integrable softSignBCF π := softSignBCF.integrable π
    rw [integral_sub hf1 hf0, hint_shift, sub_self]
  have hpos (x : ℝ) : 0 < softSignBCF (x + 1) - softSignBCF x :=
    sub_pos.mpr (softSignBCF_strictMono (lt_add_one x))
  have hae_zero : (fun x ↦ softSignBCF (x + 1) - softSignBCF x) =ᵐ[π] 0 := by
    have hf1 : Integrable (fun x ↦ softSignBCF (x + 1)) π :=
      (softSignBCF.compContinuous ⟨fun x : ℝ ↦ x + 1, by fun_prop⟩).integrable π
    exact (integral_eq_zero_iff_of_nonneg (fun x ↦ (hpos x).le)
      (hf1.sub (softSignBCF.integrable π))).mp hint_sub
  obtain ⟨x₀, hx₀⟩ := hae_zero.exists
  exact (hpos x₀).ne' hx₀

/-- Existential form of the non-compactness sharpness counterexample: `realShiftKernel` is a Feller
Markov kernel on $\mathbb{R}$ admitting no invariant probability measure. -/
theorem not_exists_invariant_isProbabilityMeasure_realShiftKernel :
    ¬ ∃ π : Measure ℝ, IsProbabilityMeasure π ∧ realShiftKernel.Invariant π := by
  rintro ⟨π, hπ, hinv⟩
  exact @not_invariant_realShiftKernel π hπ hinv

/-- Discontinuous halving-with-reset map on $[0, 1]$: sends $0 \mapsto 1$ and $x \mapsto x / 2$ for
$x \in (0, 1]$. -/
noncomputable def compactJumpMap (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 := by
  classical
  exact if (x : ℝ) = 0 then ⟨1, by norm_num⟩
    else ⟨(x : ℝ) / 2, ⟨by linarith [x.property.1], by linarith [x.property.2]⟩⟩

/-- Definitional unfolding of `ProbabilityTheory.compactJumpMap`. -/
theorem compactJumpMap_def (x : Set.Icc (0 : ℝ) 1) :
    compactJumpMap x = (by
      classical
      exact if (x : ℝ) = 0 then ⟨1, by norm_num⟩
        else ⟨(x : ℝ) / 2, ⟨by linarith [x.property.1], by linarith [x.property.2]⟩⟩) :=
  rfl

/-- Real coordinate of `compactJumpMap x`. -/
@[simp, grind =]
theorem coe_compactJumpMap (x : Set.Icc (0 : ℝ) 1) [Decidable ((x : ℝ) = 0)] :
    (compactJumpMap x : ℝ) = if (x : ℝ) = 0 then 1 else (x : ℝ) / 2 := by
  rw [compactJumpMap_def]
  split_ifs <;> rfl

/-- Measurability of `compactJumpMap` on $[0, 1]$. -/
theorem measurable_compactJumpMap : Measurable compactJumpMap := by
  classical
  have h_eq : compactJumpMap = fun x : Set.Icc (0 : ℝ) 1 ↦
      if (x : ℝ) = 0 then (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)
      else ⟨(x : ℝ) / 2, ⟨by linarith [x.property.1], by linarith [x.property.2]⟩⟩ := rfl
  rw [h_eq]
  refine Measurable.ite (measurableSet_eq_fun measurable_subtypeVal measurable_const)
    measurable_const ?_
  exact (Continuous.subtype_mk (continuous_subtypeVal.div_const 2) _).measurable

/-- Deterministic Markov kernel on the compact interval $[0, 1]$ induced by `compactJumpMap`. -/
noncomputable def compactJumpKernel : Kernel (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) :=
  Kernel.deterministic compactJumpMap measurable_compactJumpMap

/-- Definitional unfolding of `ProbabilityTheory.compactJumpKernel`. -/
theorem compactJumpKernel_def :
    compactJumpKernel = Kernel.deterministic compactJumpMap measurable_compactJumpMap :=
  rfl

/-- `compactJumpKernel` is a Markov kernel on $[0, 1]$. -/
instance instIsMarkovKernelCompactJumpKernel : IsMarkovKernel compactJumpKernel := by
  rw [compactJumpKernel_def]
  infer_instance

private def unitCoordBCF : (Set.Icc (0 : ℝ) 1) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup Subtype.val continuous_subtypeVal 1 fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg x.property.1]
    exact x.property.2

private lemma unitCoordBCF_apply (x : Set.Icc (0 : ℝ) 1) : unitCoordBCF x = (x : ℝ) :=
  rfl

/-- `compactJumpKernel` fails the Feller property on the compact space $[0, 1]$. -/
theorem not_isFellerKernel_compactJumpKernel : ¬ IsFellerKernel compactJumpKernel := by
  classical
  intro hF
  have hcont := hF.continuous_integral unitCoordBCF
  have heq : (fun x : Set.Icc (0 : ℝ) 1 ↦ ∫ y, unitCoordBCF y ∂compactJumpKernel x) =
      fun x : Set.Icc (0 : ℝ) 1 ↦ if (x : ℝ) = 0 then (1 : ℝ) else (x : ℝ) / 2 := by
    ext x
    rw [compactJumpKernel_def, Kernel.deterministic_apply,
      integral_dirac' (unitCoordBCF : Set.Icc (0 : ℝ) 1 → ℝ) (compactJumpMap x)
        unitCoordBCF.continuous.measurable.stronglyMeasurable]
    exact coe_compactJumpMap x
  rw [heq] at hcont
  let z₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  have hopen : IsOpen ((fun x : Set.Icc (0 : ℝ) 1 ↦
      if (x : ℝ) = 0 then (1 : ℝ) else (x : ℝ) / 2) ⁻¹' Ioo (3 / 4 : ℝ) 2) :=
    isOpen_Ioo.preimage hcont
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen z₀ (by simp [z₀]; norm_num)
  let r : ℝ := min (δ / 2) 1
  have hr_pos : 0 < r := lt_min (half_pos hδ) zero_lt_one
  have hr_le : r ≤ 1 := min_le_right _ _
  let z : Set.Icc (0 : ℝ) 1 := ⟨r, hr_pos.le, hr_le⟩
  have hz_ball : z ∈ Metric.ball z₀ δ := by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right, Real.norm_eq_abs, abs_of_pos hr_pos]
    exact (min_le_left (δ / 2) 1).trans_lt (half_lt_self hδ)
  have hz_mem := hball hz_ball
  simp only [mem_preimage, z, hr_pos.ne', ↓reduceIte, mem_Ioo] at hz_mem
  linarith [hz_mem.1]

/-- **Sharpness of Feller continuity**: on the nonempty compact metrizable Borel space $[0, 1]$, no
probability measure $\pi$ is invariant under the non-Feller Markov kernel `compactJumpKernel`. -/
theorem not_invariant_compactJumpKernel (π : Measure (Set.Icc (0 : ℝ) 1))
    [IsProbabilityMeasure π] : ¬ compactJumpKernel.Invariant π := by
  classical
  intro hinv
  have hmap : π.map compactJumpMap = π := by
    rwa [Kernel.Invariant, compactJumpKernel_def, Measure.deterministic_comp_eq_map] at hinv
  let z₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  have hpre_zero : compactJumpMap ⁻¹' {z₀} = ∅ := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false, Subtype.ext_iff,
      coe_compactJumpMap, z₀]
    split_ifs with hx0
    · norm_num
    · have hx_pos : 0 < (x : ℝ) := lt_of_le_of_ne x.property.1 (Ne.symm hx0)
      linarith
  have hπ_zero : π {z₀} = 0 := by
    rw [← hmap, Measure.map_apply measurable_compactJumpMap (measurableSet_singleton z₀),
      hpre_zero, measure_empty]
  have hint_inv : ∫ x, unitCoordBCF (compactJumpMap x) ∂π = ∫ x, unitCoordBCF x ∂π := by
    have h := integral_map_of_stronglyMeasurable (μ := π) measurable_compactJumpMap
      unitCoordBCF.continuous.measurable.stronglyMeasurable
    rw [hmap] at h
    exact h.symm
  have hae_half : (fun x : Set.Icc (0 : ℝ) 1 ↦ unitCoordBCF (compactJumpMap x)) =ᵐ[π]
      fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ) / 2 := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hπ_zero
    simp only [Set.mem_ofPred_eq, unitCoordBCF_apply, coe_compactJumpMap] at hx
    by_contra hx0
    have hval0 : (x : ℝ) ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
    exact hx (ite_eq_right_iff.mpr fun h ↦ absurd h hval0)
  have hint_half : ∫ x, unitCoordBCF x ∂π = (∫ x, unitCoordBCF x ∂π) / 2 := by
    calc ∫ x, unitCoordBCF x ∂π
        = ∫ x, unitCoordBCF (compactJumpMap x) ∂π := hint_inv.symm
      _ = ∫ x, ((x : ℝ) / 2) ∂π := integral_congr_ae hae_half
      _ = (∫ x, unitCoordBCF x ∂π) / 2 := by
          change ∫ x, (unitCoordBCF x / 2) ∂π = (∫ x, unitCoordBCF x ∂π) / 2
          exact integral_div 2 _
  have hint_zero : ∫ x, unitCoordBCF x ∂π = 0 := by linarith
  have hae_val_zero : (unitCoordBCF : Set.Icc (0 : ℝ) 1 → ℝ) =ᵐ[π] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ x.property.1) (unitCoordBCF.integrable π)).mp hint_zero
  have hπ_compl : π ({z₀}ᶜ) = 0 := by
    have h_eq : ({z₀}ᶜ : Set (Set.Icc (0 : ℝ) 1)) =
        {x | (unitCoordBCF : Set.Icc (0 : ℝ) 1 → ℝ) x ≠ 0} := by
      ext x
      simp only [mem_compl_iff, mem_singleton_iff, Set.mem_ofPred_eq, unitCoordBCF_apply, ne_eq]
      exact not_congr ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
    rw [h_eq]
    exact ae_iff.mp hae_val_zero
  have huniv : π Set.univ = 0 := by
    rw [← union_compl_self ({z₀} : Set (Set.Icc (0 : ℝ) 1))]
    exact nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans (by rw [hπ_zero, hπ_compl, add_zero]))
  exact one_ne_zero ((measure_univ (μ := π)).symm.trans huniv)

/-- Existential form of the non-Feller sharpness counterexample on the nonempty compact metrizable
Borel space $[0, 1]$: `compactJumpKernel` is a Markov kernel failing `IsFellerKernel` and admitting
no invariant probability measure. -/
theorem not_exists_invariant_isProbabilityMeasure_compactJumpKernel :
    ¬ ∃ π : Measure (Set.Icc (0 : ℝ) 1),
      IsProbabilityMeasure π ∧ compactJumpKernel.Invariant π := by
  rintro ⟨π, hπ, hinv⟩
  exact @not_invariant_compactJumpKernel π hπ hinv

end WitnessesAndSharpness

end ProbabilityTheory
