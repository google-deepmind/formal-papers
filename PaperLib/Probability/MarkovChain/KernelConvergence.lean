module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Invariance
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.Probability.FunctionalLimit.ConvergenceModes
import PaperLib.Probability.MonteCarlo.MetropolisHastings
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Finite-Horizon Markov Chain Prefix Laws, Feller Kernels, and Locally Uniform Kernel Convergence

This module develops finite-horizon trajectory prefix laws of homogeneous discrete-time Markov
chains, Feller continuity of transition kernels, and weak convergence of composition-products,
finite-horizon chain laws, and reversible/invariant measures under locally uniform weak kernel
convergence on proper metric Borel spaces:

1. **Finite-horizon $m$-step Markov chain prefix law** (`ProbabilityTheory.markovChainPrefixLaw`):
   pushforward of `TauCeti.Probability.markovChainLaw μ κ` to `Fin (m + 1) → E`, with its time-zero
   base case (`markovChainPrefixLaw_zero`), recursive `compProd` factorization along `Fin.snoc`
   (`markovChainPrefixLaw_succ`), and singleton path-mass evaluation.
2. **Feller continuity and locally uniform weak kernel convergence**
   (`ProbabilityTheory.IsFellerKernel`, `ProbabilityTheory.TendstoKernelLocallyUniform`):
   continuity of bounded continuous expectations $x \mapsto \int f(y)\,\kappa(x, \mathrm{d}y)$,
   locally uniform convergence on compact subsets for every $f \in C_b(E, \mathbb{R})$, closure
   under constant and deterministic kernels, and concrete positive and negative `[Nontrivial]`
   witnesses on `ℝ`.
3. **Joint, finite-horizon, reversible, and stationary limit theorems on proper metric spaces**:
   bundled `ProbabilityMeasure` constructors (`ProbabilityTheory.compProdProbMeasure`,
   `ProbabilityTheory.markovChainPrefixProbMeasure`), weak convergence of one-step
   composition-products $\mu_n \otimes_m \kappa_n \to \mu \otimes_m \kappa$
   (`tendsto_compProd_of_tendstoKernelLocallyUniform`), inductive weak convergence of $m$-step
   trajectory prefix laws (`tendsto_markovChainPrefixLaw_of_tendstoKernelLocallyUniform`), and
   preservation of detailed balance (`isReversible_of_tendstoKernelLocallyUniform`) and stationarity
   (`invariant_of_tendstoKernelLocallyUniform`) in the limit.

## Main declarations

* `ProbabilityTheory.markovChainPrefixLaw`, `ProbabilityTheory.markovChainPrefixLaw_def`,
  `ProbabilityTheory.markovChainPrefixLaw_zero`, `ProbabilityTheory.markovChainPrefixLaw_succ`,
  `ProbabilityTheory.markovChainPrefixLaw_apply_singleton`,
  `ProbabilityTheory.compProdProbMeasure`, `ProbabilityTheory.markovChainPrefixProbMeasure`:
  finite-horizon Markov chain prefix law, bundled probability measures, and recursive `compProd`
  identities.
* `ProbabilityTheory.IsFellerKernel`, `ProbabilityTheory.isFellerKernel_iff`,
  `ProbabilityTheory.TendstoKernelLocallyUniform`,
  `ProbabilityTheory.tendstoKernelLocallyUniform_def`,
  `ProbabilityTheory.tendstoKernelLocallyUniform_iff`: Feller transition kernels and locally uniform
  weak convergence of kernels.
* `ProbabilityTheory.exists_nontrivial_isFellerKernel`,
  `ProbabilityTheory.exists_nontrivial_not_isFellerKernel`,
  `ProbabilityTheory.exists_nontrivial_tendstoKernelLocallyUniform`,
  `ProbabilityTheory.exists_nontrivial_not_tendstoKernelLocallyUniform`: concrete positive and
  negative `[Nontrivial]` witnesses on `ℝ`.
* `ProbabilityTheory.tendsto_compProd_of_tendstoKernelLocallyUniform`,
  `ProbabilityTheory.tendsto_markovChainPrefixLaw_of_tendstoKernelLocallyUniform`,
  `ProbabilityTheory.isReversible_of_tendstoKernelLocallyUniform`,
  `ProbabilityTheory.invariant_of_tendstoKernelLocallyUniform`: weak convergence of joint laws,
  finite-horizon prefix laws, reversibility, and stationarity on proper metric Borel spaces.

## References

* Nayef Shkeir, Tobias Grafke, *Optimal scaling and curvature correction for constrained MCMC on
  spheres*, arXiv:2610.17946 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Finite-horizon Markov chain prefix law -/

section PrefixLaw

variable {E : Type*} [MeasurableSpace E]

/-- Given an initial measure $\mu$ on a measurable space $E$, a Markov transition kernel $\kappa$ on
$E$, and a finite horizon $m \in \mathbb{N}$, the *$m$-step Markov chain prefix law* is the joint
distribution of $(\omega_0, \dots, \omega_m) \in E^{m+1}$ under the canonical path measure
`TauCeti.Probability.markovChainLaw μ κ`. -/
noncomputable def markovChainPrefixLaw (μ : Measure E) (κ : Kernel E E) [IsMarkovKernel κ]
    (m : ℕ) : Measure (Fin (m + 1) → E) :=
  (TauCeti.Probability.markovChainLaw μ κ).map (fun ω (i : Fin (m + 1)) ↦ ω i)

/-- Definitional unfolding of `ProbabilityTheory.markovChainPrefixLaw`. -/
theorem markovChainPrefixLaw_def (μ : Measure E) (κ : Kernel E E) [IsMarkovKernel κ] (m : ℕ) :
    markovChainPrefixLaw μ κ m =
      (TauCeti.Probability.markovChainLaw μ κ).map (fun ω (i : Fin (m + 1)) ↦ ω i) :=
  rfl

/-- When the initial law $\mu$ is s-finite, `markovChainPrefixLaw μ κ m` is s-finite. -/
instance instSFiniteMarkovChainPrefixLaw (μ : Measure E) [SFinite μ]
    (κ : Kernel E E) [IsMarkovKernel κ] (m : ℕ) :
    SFinite (markovChainPrefixLaw μ κ m) := by
  rw [markovChainPrefixLaw_def]; infer_instance

/-- When the initial law $\mu$ is a finite measure, `markovChainPrefixLaw μ κ m` is a finite
measure. -/
instance instIsFiniteMeasureMarkovChainPrefixLaw (μ : Measure E) [IsFiniteMeasure μ]
    (κ : Kernel E E) [IsMarkovKernel κ] (m : ℕ) :
    IsFiniteMeasure (markovChainPrefixLaw μ κ m) := by
  rw [markovChainPrefixLaw_def]; infer_instance

/-- When the initial law $\mu$ is a probability measure, `markovChainPrefixLaw μ κ m` is a
probability measure on `Fin (m + 1) → E`. -/
instance instIsProbabilityMeasureMarkovChainPrefixLaw (μ : Measure E) [IsProbabilityMeasure μ]
    (κ : Kernel E E) [IsMarkovKernel κ] (m : ℕ) :
    IsProbabilityMeasure (markovChainPrefixLaw μ κ m) := by
  rw [markovChainPrefixLaw_def]; infer_instance

/-- At horizon $m = 0$, the prefix law `markovChainPrefixLaw μ κ 0` is the pushforward of $\mu$
along the constant tuple embedding $x \mapsto (i \mapsto x)$ into `Fin 1 → E`. -/
@[simp, grind =]
theorem markovChainPrefixLaw_zero (μ : Measure E) (κ : Kernel E E) [IsMarkovKernel κ] :
    markovChainPrefixLaw μ κ 0 = μ.map (fun x (_ : Fin 1) ↦ x) := by
  have hc : (fun (ω : ℕ → E) (i : Fin 1) ↦ ω i) =
      (fun (x : E) (_ : Fin 1) ↦ x) ∘ (fun ω : ℕ → E ↦ ω 0) := by
    funext ω i; simp [Fin.fin_one_eq_zero i]
  rw [markovChainPrefixLaw_def, hc, ← Measure.map_map (by fun_prop) (by fun_prop),
    TauCeti.Probability.markovChainLaw_map_eval_zero]

/-- Evaluating the time-zero prefix law along coordinate $0 \in \mathrm{Fin}\,1$ recovers the
initial measure $\mu$. -/
theorem markovChainPrefixLaw_zero_map_eval (μ : Measure E) (κ : Kernel E E) [IsMarkovKernel κ] :
    (markovChainPrefixLaw μ κ 0).map (fun w ↦ w 0) = μ := by
  rw [markovChainPrefixLaw_zero, Measure.map_map (measurable_pi_apply 0) (by fun_prop)]
  exact Measure.map_id

/-- **Markov recursion for finite-horizon prefix laws**: for an s-finite initial law $\mu$, the
$(m + 1)$-step prefix law equals the pushforward along `Fin.snoc` of the composition-product of the
$m$-step prefix law with $\kappa$ evaluated at the final coordinate `Fin.last m`. -/
theorem markovChainPrefixLaw_succ (μ : Measure E) [SFinite μ]
    (κ : Kernel E E) [IsMarkovKernel κ] (m : ℕ) :
    markovChainPrefixLaw μ κ (m + 1) =
      (markovChainPrefixLaw μ κ m ⊗ₘ
        κ.comap (fun w : Fin (m + 1) → E ↦ w (Fin.last m))
          (measurable_pi_apply (Fin.last m))).map
        (fun p : (Fin (m + 1) → E) × E ↦ Fin.snoc p.1 p.2) := by
  have hc : (fun (ω : ℕ → E) (i : Fin (m + 2)) ↦ ω i) =
      (fun p : (Fin (m + 1) → E) × E ↦ Fin.snoc p.1 p.2) ∘
        (fun ω : ℕ → E ↦ ((fun i : Fin (m + 1) ↦ ω i), ω (m + 1))) := by
    funext ω i
    exact Fin.lastCases (by simp) (fun j ↦ by simp) i
  have hsnoc : Measurable (fun p : (Fin (m + 1) → E) × E ↦ (Fin.snoc p.1 p.2 : Fin (m + 2) → E)) :=
    measurable_pi_iff.2 fun i ↦
      Fin.lastCases (by simp only [Fin.snoc_last]; fun_prop)
        (fun j ↦ by simp only [Fin.snoc_castSucc]; fun_prop) i
  rw [markovChainPrefixLaw_def, hc, ← Measure.map_map hsnoc (by fun_prop),
    TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd, markovChainPrefixLaw_def]

/-- On a state space with measurable singletons, the singleton mass of a finite trajectory
$w : \mathrm{Fin}(m + 1) \to E$ under `markovChainPrefixLaw μ κ m` is the product of initial and
one-step transition weights. -/
theorem markovChainPrefixLaw_apply_singleton [MeasurableSingletonClass E]
    (μ : Measure E) (κ : Kernel E E) [IsMarkovKernel κ] (m : ℕ) (w : Fin (m + 1) → E) :
    markovChainPrefixLaw μ κ m {w} = μ {w 0} * ∏ i : Fin m, κ (w i.castSucc) {w i.succ} :=
  TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton μ κ m w

/-- Bundled `ProbabilityMeasure` of a composition-product `μ ⊗ₘ κ` for a probability measure `μ`
and a Markov kernel `κ`. -/
noncomputable def compProdProbMeasure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (κ : Kernel X Y) [IsMarkovKernel κ] :
    ProbabilityMeasure (X × Y) :=
  ⟨(μ : Measure X) ⊗ₘ κ, inferInstance⟩

/-- Definitional unfolding of `ProbabilityTheory.compProdProbMeasure`. -/
theorem compProdProbMeasure_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (κ : Kernel X Y) [IsMarkovKernel κ] :
    compProdProbMeasure μ κ = ⟨(μ : Measure X) ⊗ₘ κ, inferInstance⟩ :=
  rfl

/-- Underlying measure of `ProbabilityTheory.compProdProbMeasure`. -/
@[simp, grind =]
theorem coe_compProdProbMeasure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (κ : Kernel X Y) [IsMarkovKernel κ] :
    (compProdProbMeasure μ κ : Measure (X × Y)) = (μ : Measure X) ⊗ₘ κ :=
  rfl

/-- Bundled `ProbabilityMeasure` of the $m$-step Markov chain prefix law
`markovChainPrefixLaw μ κ m` for a probability measure `μ` and Markov kernel `κ`. -/
noncomputable def markovChainPrefixProbMeasure
    (μ : ProbabilityMeasure E) (κ : Kernel E E) [IsMarkovKernel κ] (m : ℕ) :
    ProbabilityMeasure (Fin (m + 1) → E) :=
  ⟨markovChainPrefixLaw (μ : Measure E) κ m, inferInstance⟩

/-- Definitional unfolding of `ProbabilityTheory.markovChainPrefixProbMeasure`. -/
theorem markovChainPrefixProbMeasure_def
    (μ : ProbabilityMeasure E) (κ : Kernel E E) [IsMarkovKernel κ] (m : ℕ) :
    markovChainPrefixProbMeasure μ κ m =
      ⟨markovChainPrefixLaw (μ : Measure E) κ m, inferInstance⟩ :=
  rfl

/-- Underlying measure of `ProbabilityTheory.markovChainPrefixProbMeasure`. -/
@[simp, grind =]
theorem coe_markovChainPrefixProbMeasure
    (μ : ProbabilityMeasure E) (κ : Kernel E E) [IsMarkovKernel κ] (m : ℕ) :
    (markovChainPrefixProbMeasure μ κ m : Measure (Fin (m + 1) → E)) =
      markovChainPrefixLaw (μ : Measure E) κ m :=
  rfl

end PrefixLaw

/-! ### 2. Feller transition kernels and locally uniform weak convergence -/

section FellerAndLocallyUniform

variable {ι E : Type*} [TopologicalSpace E] [MeasurableSpace E]

/-- A transition kernel $\kappa$ on a topological measurable space $E$ is a *Feller kernel* if for
every bounded continuous function $f \in C_b(E, \mathbb{R})$, the expectation map
$x \mapsto \int_E f(y)\,\kappa(x, \mathrm{d}y)$ is continuous on $E$. -/
class IsFellerKernel (κ : Kernel E E) : Prop where
  /-- Continuity of $x \mapsto \int_E f(y)\,\kappa(x, \mathrm{d}y)$ for every
  $f \in C_b(E, \mathbb{R})$. -/
  continuous_integral : ∀ f : BoundedContinuousFunction E ℝ, Continuous (fun x ↦ ∫ y, f y ∂κ x)

/-- Characterization of `ProbabilityTheory.IsFellerKernel` by continuity of all bounded continuous
expectations. -/
@[simp, grind =]
theorem isFellerKernel_iff {κ : Kernel E E} :
    IsFellerKernel κ ↔
      ∀ f : BoundedContinuousFunction E ℝ, Continuous (fun x ↦ ∫ y, f y ∂κ x) :=
  ⟨fun h ↦ h.continuous_integral, fun h ↦ ⟨h⟩⟩

/-- Every constant transition kernel $x \mapsto \mu$ on $E$ is a Feller kernel. -/
instance instIsFellerKernelConst (μ : Measure E) : IsFellerKernel (Kernel.const E μ) where
  continuous_integral _ := by simpa only [Kernel.const_apply] using continuous_const

/-- For any continuous map $g : E \to E$ on a Borel topological space $E$, the deterministic Markov
kernel $x \mapsto \delta_{g(x)}$ is a Feller kernel. -/
theorem isFellerKernel_deterministic [BorelSpace E] {g : E → E} (hg : Continuous g) :
    IsFellerKernel (Kernel.deterministic g hg.measurable) where
  continuous_integral f := by
    have h_eq : (fun x : E ↦ ∫ y, f y ∂Kernel.deterministic g hg.measurable x) =
        fun x : E ↦ f (g x) := by
      ext x
      rw [Kernel.deterministic_apply,
        integral_dirac' (f : E → ℝ) (g x) f.continuous.measurable.stronglyMeasurable]
    rw [h_eq]
    exact f.continuous.comp hg

/-- A family of transition kernels $(\kappa_i)_{i \in \iota}$ on $E$ converges *locally uniformly
weakly* along a filter $l$ to $\kappa$ if for every bounded continuous function
$f \in C_b(E, \mathbb{R})$ and every compact subset $K \subseteq E$, the expectations
$x \mapsto \int_E f(y)\,\kappa_i(x, \mathrm{d}y)$ converge uniformly on $K$ to
$x \mapsto \int_E f(y)\,\kappa(x, \mathrm{d}y)$. -/
def TendstoKernelLocallyUniform (κs : ι → Kernel E E) (l : Filter ι) (κ : Kernel E E) : Prop :=
  ∀ (f : BoundedContinuousFunction E ℝ) (K : Set E), IsCompact K →
    TendstoUniformlyOn (fun i x ↦ ∫ y, f y ∂κs i x) (fun x ↦ ∫ y, f y ∂κ x) l K

/-- Definitional unfolding of `ProbabilityTheory.TendstoKernelLocallyUniform`. -/
theorem tendstoKernelLocallyUniform_def {κs : ι → Kernel E E} {l : Filter ι} {κ : Kernel E E} :
    TendstoKernelLocallyUniform κs l κ =
      ∀ (f : BoundedContinuousFunction E ℝ) (K : Set E), IsCompact K →
        TendstoUniformlyOn (fun i x ↦ ∫ y, f y ∂κs i x) (fun x ↦ ∫ y, f y ∂κ x) l K :=
  rfl

/-- `simp` / `grind` characterization of `ProbabilityTheory.TendstoKernelLocallyUniform`. -/
@[simp, grind =]
theorem tendstoKernelLocallyUniform_iff {κs : ι → Kernel E E} {l : Filter ι} {κ : Kernel E E} :
    TendstoKernelLocallyUniform κs l κ ↔
      ∀ (f : BoundedContinuousFunction E ℝ) (K : Set E), IsCompact K →
        TendstoUniformlyOn (fun i x ↦ ∫ y, f y ∂κs i x) (fun x ↦ ∫ y, f y ∂κ x) l K :=
  Iff.rfl

/-- Any constant kernel family converges locally uniformly to itself along any filter. -/
theorem tendstoKernelLocallyUniform_const (κ : Kernel E E) (l : Filter ι) :
    TendstoKernelLocallyUniform (fun _ ↦ κ) l κ :=
  fun _ _ _ ↦ Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
    Eventually.of_forall fun _ _ _ ↦ by simpa [dist_self] using hε

/-- Locally uniform weak kernel convergence is preserved under precomposition of the index along a
map tending to the base filter. -/
theorem TendstoKernelLocallyUniform.comp_tendsto {ι' : Type*} {κs : ι → Kernel E E} {l : Filter ι}
    {l' : Filter ι'} {κ : Kernel E E} {u : ι' → ι} (h : TendstoKernelLocallyUniform κs l κ)
    (hu : Tendsto u l' l) :
    TendstoKernelLocallyUniform (fun j ↦ κs (u j)) l' κ :=
  fun f K hK V hV ↦ hu.eventually (h f K hK V hV)

/-- Locally uniform weak kernel convergence implies pointwise convergence of bounded continuous
expectations at every state $x \in E$. -/
theorem TendstoKernelLocallyUniform.tendsto_integral {κs : ι → Kernel E E} {l : Filter ι}
    {κ : Kernel E E} (h : TendstoKernelLocallyUniform κs l κ)
    (f : BoundedContinuousFunction E ℝ) (x : E) :
    Tendsto (fun i ↦ ∫ y, f y ∂κs i x) l (𝓝 (∫ y, f y ∂κ x)) :=
  (h f {x} isCompact_singleton).tendsto_at (mem_singleton x)

end FellerAndLocallyUniform

/-! ### 3. Concrete `[Nontrivial]` positive and negative witnesses on `ℝ` -/

section Witnesses

private def clampUnitBCF : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun y : ℝ ↦ max 0 (min 1 y))
    (continuous_const.max (continuous_const.min continuous_id)) 1
    (fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
      exact max_le zero_le_one (min_le_left 1 y))

/-- Concrete `[Nontrivial]` positive witness for `ProbabilityTheory.IsFellerKernel`: the
deterministic translation kernel $x \mapsto \delta_{x + 1}$ on $\mathbb{R}$ is a Markov Feller
kernel. -/
theorem exists_nontrivial_isFellerKernel :
    ∃ (E : Type) (_ : Nontrivial E) (_ : TopologicalSpace E) (_ : MeasurableSpace E)
      (κ : Kernel E E), IsMarkovKernel κ ∧ IsFellerKernel κ :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance,
    Kernel.deterministic (fun x : ℝ ↦ x + 1) (by fun_prop),
    inferInstance, isFellerKernel_deterministic (by fun_prop)⟩

/-- Concrete `[Nontrivial]` negative witness for `ProbabilityTheory.IsFellerKernel`: the
discontinuous threshold kernel $x \mapsto \delta_{\mathbf{1}_{(0, \infty)}(x)}$ on $\mathbb{R}$ is
a Markov kernel that is not Feller. -/
theorem exists_nontrivial_not_isFellerKernel :
    ∃ (E : Type) (_ : Nontrivial E) (_ : TopologicalSpace E) (_ : MeasurableSpace E)
      (κ : Kernel E E), IsMarkovKernel κ ∧ ¬ IsFellerKernel κ := by
  let step : ℝ → ℝ := fun x ↦ if 0 < x then 1 else 0
  have hstep_meas : Measurable step :=
    Measurable.ite measurableSet_Ioi measurable_const measurable_const
  let κ : Kernel ℝ ℝ := Kernel.deterministic step hstep_meas
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, κ, inferInstance, fun hF ↦ ?_⟩
  have hcont := hF.continuous_integral clampUnitBCF
  have heq : (fun x : ℝ ↦ ∫ y, clampUnitBCF y ∂κ x) = step := by
    ext x
    rw [show κ x = Measure.dirac (step x) from Kernel.deterministic_apply hstep_meas x,
      integral_dirac' (clampUnitBCF : ℝ → ℝ) (step x)
        clampUnitBCF.continuous.measurable.stronglyMeasurable]
    change max 0 (min 1 (step x)) = step x
    dsimp only [step]
    split_ifs <;> norm_num
  rw [heq] at hcont
  have hopen : IsOpen (step ⁻¹' Ioo (-1 : ℝ) (1 / 2)) := isOpen_Ioo.preimage hcont
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen 0 (by simp [step])
  have hmem : δ / 2 ∈ step ⁻¹' Ioo (-1 : ℝ) (1 / 2) :=
    hball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ)
  simp only [mem_preimage, step, half_pos hδ, ↓reduceIte, mem_Ioo] at hmem
  linarith [hmem.2]

/-- Concrete `[Nontrivial]` positive witness for `ProbabilityTheory.TendstoKernelLocallyUniform`:
the sequence of deterministic drift kernels $x \mapsto \delta_{x + 1/(n+1)}$ on $\mathbb{R}$
converges locally uniformly weakly to the identity kernel $x \mapsto \delta_x$. -/
theorem exists_nontrivial_tendstoKernelLocallyUniform :
    ∃ (E : Type) (_ : Nontrivial E) (_ : TopologicalSpace E) (_ : MeasurableSpace E)
      (κs : ℕ → Kernel E E) (κ : Kernel E E),
      (∀ n, IsMarkovKernel (κs n)) ∧ IsMarkovKernel κ ∧
        TendstoKernelLocallyUniform κs atTop κ := by
  let κs : ℕ → Kernel ℝ ℝ := fun n ↦
    Kernel.deterministic (fun x : ℝ ↦ x + 1 / ((n : ℝ) + 1)) (by fun_prop)
  let κ : Kernel ℝ ℝ := Kernel.deterministic (id : ℝ → ℝ) measurable_id
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, κs, κ, fun _ ↦ inferInstance,
    inferInstance, fun f K hK ↦ ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let L : Set ℝ := Metric.cthickening 1 K
  have hf_uc : UniformContinuousOn (f : ℝ → ℝ) L :=
    hK.cthickening.uniformContinuousOn_of_continuous f.continuous.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hf_uc ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / min δ 1)
  refine eventually_atTop.mpr ⟨N, fun n hn x hx ↦ ?_⟩
  have hstep_pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hstep_lt : 1 / ((n : ℝ) + 1) < min δ 1 := by
    have hmin_pos : 0 < min δ 1 := lt_min hδ_pos zero_lt_one
    have h1 : 1 / min δ 1 < (n : ℝ) + 1 := by
      have hn_le : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      linarith
    exact (div_lt_iff₀ (by positivity)).mpr
      ((div_lt_iff₀ hmin_pos).mp h1 |>.trans_eq (mul_comm _ _))
  have hxL : x ∈ L := Metric.self_subset_cthickening K hx
  have hshiftL : x + 1 / ((n : ℝ) + 1) ∈ L := by
    refine Metric.mem_cthickening_of_dist_le (x + 1 / ((n : ℝ) + 1)) x 1 K hx ?_
    rw [dist_eq_norm, add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos hstep_pos]
    exact (hstep_lt.trans_le (min_le_right δ 1)).le
  have hint_κ : ∫ y, f y ∂κ x = f x := by simp [κ, Kernel.deterministic_apply]
  have hint_κs : ∫ y, f y ∂κs n x = f (x + 1 / ((n : ℝ) + 1)) := by
    simp [κs, Kernel.deterministic_apply]
  rw [hint_κ, hint_κs]
  refine hδ x hxL (x + 1 / ((n : ℝ) + 1)) hshiftL ?_
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, Real.norm_eq_abs, abs_of_pos hstep_pos]
  exact hstep_lt.trans_le (min_le_left δ 1)

/-- Concrete `[Nontrivial]` negative witness for `ProbabilityTheory.TendstoKernelLocallyUniform`:
the constant kernel sequence $x \mapsto \delta_1$ on $\mathbb{R}$ does not converge locally
uniformly weakly to $x \mapsto \delta_0$. -/
theorem exists_nontrivial_not_tendstoKernelLocallyUniform :
    ∃ (E : Type) (_ : Nontrivial E) (_ : TopologicalSpace E) (_ : MeasurableSpace E)
      (κs : ℕ → Kernel E E) (κ : Kernel E E),
      (∀ n, IsMarkovKernel (κs n)) ∧ IsMarkovKernel κ ∧
        ¬ TendstoKernelLocallyUniform κs atTop κ := by
  let κs : ℕ → Kernel ℝ ℝ := fun _ ↦ Kernel.const ℝ (Measure.dirac (1 : ℝ))
  let κ : Kernel ℝ ℝ := Kernel.const ℝ (Measure.dirac (0 : ℝ))
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, κs, κ, fun _ ↦ inferInstance,
    inferInstance, fun h ↦ ?_⟩
  have hpt := h.tendsto_integral clampUnitBCF 0
  have h1 : (fun n : ℕ ↦ ∫ y, clampUnitBCF y ∂κs n 0) = fun _ ↦ (1 : ℝ) := by
    ext n
    rw [show κs n 0 = Measure.dirac 1 from rfl,
      integral_dirac' (clampUnitBCF : ℝ → ℝ) 1
        clampUnitBCF.continuous.measurable.stronglyMeasurable]
    change max 0 (min 1 (1 : ℝ)) = 1; norm_num
  have h0 : ∫ y, clampUnitBCF y ∂κ 0 = (0 : ℝ) := by
    rw [show κ 0 = Measure.dirac 0 from rfl,
      integral_dirac' (clampUnitBCF : ℝ → ℝ) 0
        clampUnitBCF.continuous.measurable.stronglyMeasurable]
    change max 0 (min 1 (0 : ℝ)) = 0; norm_num
  rw [h1, h0] at hpt
  have hEq := tendsto_nhds_unique hpt tendsto_const_nhds
  norm_num at hEq

end Witnesses

/-! ### 4. Convergence of composition-products, prefix laws, and reversible/invariant laws -/

section MainTheorems

/-- Helper bound: integrating two bounded continuous functions differing pointwise by at most `c`
against a probability measure yields integrals within `c`. -/
private lemma abs_integral_sub_le_of_le {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (f g : BoundedContinuousFunction Y ℝ) {c : ℝ} (hfg : ∀ y, |f y - g y| ≤ c) :
    |∫ y, f y ∂ν - ∫ y, g y ∂ν| ≤ c := by
  have hf := f.integrable ν
  have hg := g.integrable ν
  rw [← integral_sub hf hg]
  calc |∫ y, (f y - g y) ∂ν|
      ≤ ∫ y, |f y - g y| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ _, c ∂ν := integral_mono (hf.sub hg).abs (integrable_const c) hfg
    _ = c := by simp

/-- Continuity of `x ↦ ∫ y, F (x, y) ∂κ x` for compactly supported continuous `F : C_c(X × Y, ℝ)`
under Feller continuity of `κ`. -/
private lemma continuous_integral_compactlySupported_prod
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {κ : Kernel X Y} [IsMarkovKernel κ]
    (hFeller : ∀ f : BoundedContinuousFunction Y ℝ, Continuous (fun x ↦ ∫ y, f y ∂κ x))
    (F : C_c(X × Y, ℝ)) :
    Continuous (fun x : X ↦ ∫ y, F (x, y) ∂κ x) := by
  let slice (x : X) : BoundedContinuousFunction Y ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun y ↦ F (x, y))
      (F.continuous.comp (continuous_const.prodMk continuous_id)) ‖F.toBoundedContinuousFunction‖
      (fun y ↦ F.toBoundedContinuousFunction.norm_coe_le_norm (x, y))
  have hF_uc := CompactlySupportedContinuousMapClass.uniformContinuous F
  rw [Metric.continuous_iff]
  intro x₀ η hη
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuous_iff.mp hF_uc (η / 2) (half_pos hη)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.continuousAt_iff.mp (hFeller (slice x₀)).continuousAt (η / 2) (half_pos hη)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun x hx ↦ ?_⟩
  have h1 : |∫ y, F (x, y) ∂κ x - ∫ y, F (x₀, y) ∂κ x| ≤ η / 2 :=
    abs_integral_sub_le_of_le (κ x) (slice x) (slice x₀) fun y ↦ by
      have hp : dist (x, y) (x₀, y) < δ₁ := by
        have hx₁ := hx.trans_le (min_le_left _ _)
        simpa [Prod.dist_eq, dist_self, hx₁.le] using hx₁
      exact (by simpa [Real.dist_eq] using hδ₁ hp : |F (x, y) - F (x₀, y)| < η / 2).le
  have h2 : |∫ y, F (x₀, y) ∂κ x - ∫ y, F (x₀, y) ∂κ x₀| < η / 2 := by
    have h := hδ₂ (hx.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at h
    exact h
  rw [Real.dist_eq]
  linarith [abs_sub_le (∫ y, F (x, y) ∂κ x) (∫ y, F (x₀, y) ∂κ x) (∫ y, F (x₀, y) ∂κ x₀)]

/-- Locally uniform convergence of `x ↦ ∫ y, F (x, y) ∂κs n x` to `x ↦ ∫ y, F (x, y) ∂κ x` on a
compact set `K ⊆ X` for `F : C_c(X × Y, ℝ)` via a finite `δ`-net on `K`. -/
private lemma tendstoUniformlyOn_integral_compactlySupported_prod
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {κs : ℕ → Kernel X Y} {κ : Kernel X Y}
    [∀ n, IsMarkovKernel (κs n)] [IsMarkovKernel κ]
    (hunif : ∀ (f : BoundedContinuousFunction Y ℝ) (K : Set X), IsCompact K →
      TendstoUniformlyOn (fun n x ↦ ∫ y, f y ∂κs n x) (fun x ↦ ∫ y, f y ∂κ x) atTop K)
    (F : C_c(X × Y, ℝ)) {K : Set X} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n x ↦ ∫ y, F (x, y) ∂κs n x) (fun x ↦ ∫ y, F (x, y) ∂κ x) atTop K := by
  let slice (x : X) : BoundedContinuousFunction Y ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun y ↦ F (x, y))
      (F.continuous.comp (continuous_const.prodMk continuous_id)) ‖F.toBoundedContinuousFunction‖
      (fun y ↦ F.toBoundedContinuousFunction.norm_coe_le_norm (x, y))
  have hF_uc := CompactlySupportedContinuousMapClass.uniformContinuous F
  rw [Metric.tendstoUniformlyOn_iff]
  intro r hr
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hF_uc (r / 3) (by positivity)
  obtain ⟨t, _, ht_fin, ht_cov⟩ := Metric.finite_approx_of_totallyBounded hK.totallyBounded δ hδ_pos
  have hall : ∀ z ∈ t, ∀ᶠ n in atTop, ∀ x ∈ K,
      dist (∫ y, slice z y ∂κ x) (∫ y, slice z y ∂κs n x) < r / 3 :=
    fun z _ ↦ Metric.tendstoUniformlyOn_iff.mp (hunif (slice z) K hK) (r / 3) (by positivity)
  filter_upwards [(Filter.eventually_all_finite ht_fin).mpr hall] with n hn x hxK
  obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.mp (ht_cov hxK)
  rw [Metric.mem_ball] at hxz
  have hxz_bound (y : Y) : |F (x, y) - F (z, y)| ≤ r / 3 := by
    have hp : dist (x, y) (z, y) < δ := by simpa [Prod.dist_eq, dist_self, hxz.le] using hxz
    exact (by simpa [Real.dist_eq] using hδ hp : |F (x, y) - F (z, y)| < r / 3).le
  have hb1 : |∫ y, F (x, y) ∂κ x - ∫ y, F (z, y) ∂κ x| ≤ r / 3 :=
    abs_integral_sub_le_of_le (κ x) (slice x) (slice z) hxz_bound
  have hb2 : |∫ y, F (z, y) ∂κ x - ∫ y, F (z, y) ∂κs n x| < r / 3 := by
    have h := hn z hzt x hxK; rw [Real.dist_eq] at h; exact h
  have hb3 : |∫ y, F (z, y) ∂κs n x - ∫ y, F (x, y) ∂κs n x| ≤ r / 3 :=
    abs_integral_sub_le_of_le (κs n x) (slice z) (slice x) fun y ↦
      abs_sub_comm (F (x, y)) (F (z, y)) ▸ hxz_bound y
  rw [Real.dist_eq]
  linarith [abs_sub_le (∫ y, F (x, y) ∂κ x) (∫ y, F (z, y) ∂κ x) (∫ y, F (x, y) ∂κs n x),
    abs_sub_le (∫ y, F (z, y) ∂κ x) (∫ y, F (z, y) ∂κs n x) (∫ y, F (x, y) ∂κs n x)]

/-- General composition-product weak convergence on proper metric Borel spaces. -/
private theorem tendsto_compProdProbMeasure_of_uniform_on_compacts
    {X Y : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    {κs : ℕ → Kernel X Y} {κ : Kernel X Y}
    [∀ n, IsMarkovKernel (κs n)] [IsMarkovKernel κ]
    (hμ : Tendsto μs atTop (𝓝 μ))
    (hFeller : ∀ f : BoundedContinuousFunction Y ℝ, Continuous (fun x ↦ ∫ y, f y ∂κ x))
    (hunif : ∀ (f : BoundedContinuousFunction Y ℝ) (K : Set X), IsCompact K →
      TendstoUniformlyOn (fun n x ↦ ∫ y, f y ∂κs n x) (fun x ↦ ∫ y, f y ∂κ x) atTop K) :
    Tendsto (fun n ↦ compProdProbMeasure (μs n) (κs n)) atTop (𝓝 (compProdProbMeasure μ κ)) := by
  classical
  rw [MeasureTheory.tendsto_probabilityMeasure_iff_tendstoVaguely, MeasureTheory.tendstoVaguely_iff]
  refine ⟨inferInstance, Eventually.of_forall fun _ ↦ inferInstance, fun F ↦ ?_⟩
  simp only [coe_compProdProbMeasure]
  let F_bcf : BoundedContinuousFunction (X × Y) ℝ := F.toBoundedContinuousFunction
  let M : ℝ := ‖F_bcf‖ + 1
  have hM_pos : 0 < M := by positivity
  have hF_le (p : X × Y) : |F p| ≤ M := by
    have h := F_bcf.norm_coe_le_norm p
    rw [Real.norm_eq_abs] at h
    change |F p| ≤ ‖F_bcf‖ at h
    dsimp only [M]; linarith
  have hslice_le (νK : Kernel X Y) [IsMarkovKernel νK] (x : X) : |∫ y, F (x, y) ∂νK x| ≤ M := by
    let sl : BoundedContinuousFunction Y ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun y ↦ F (x, y))
        (F.continuous.comp (continuous_const.prodMk continuous_id)) ‖F_bcf‖
        (fun y ↦ F_bcf.norm_coe_le_norm (x, y))
    calc |∫ y, F (x, y) ∂νK x|
        ≤ ∫ y, |F (x, y)| ∂νK x := abs_integral_le_integral_abs
      _ ≤ ∫ _, M ∂νK x := integral_mono (sl.integrable (νK x)).abs (integrable_const M)
          fun y ↦ hF_le (x, y)
      _ = M := by simp
  let g_bcf : BoundedContinuousFunction X ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ ∫ y, F (x, y) ∂κ x)
      (continuous_integral_compactlySupported_prod hFeller F) M
      (fun x ↦ by rw [Real.norm_eq_abs]; exact hslice_le κ x)
  have hcompProd_int (ν : Measure X) [IsProbabilityMeasure ν]
      (ηK : Kernel X Y) [IsMarkovKernel ηK] :
      ∫ p, F p ∂(ν ⊗ₘ ηK) = ∫ x, ∫ y, F (x, y) ∂ηK x ∂ν :=
    ProbabilityTheory.integral_compProd (F_bcf.integrable (ν ⊗ₘ ηK))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htight : IsTightMeasureSet {((ν : ProbabilityMeasure X) : Measure X) | ν ∈ range μs} :=
    isTightMeasureSet_of_isCompact_closure
      (hμ.isCompact_insert_range.closure_of_subset (subset_insert μ (range μs)))
  let η_tail : ℝ := ε / (6 * M)
  have hη_tail_pos : 0 < η_tail := by positivity
  obtain ⟨K, hK_comp, hK_compl⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight
      (ENNReal.ofReal η_tail) (ENNReal.ofReal_pos.mpr hη_tail_pos)
  have hev_unif := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_integral_compactlySupported_prod hunif F hK_comp) (ε / 3) (by positivity)
  have hev_μ := Metric.tendsto_nhds.mp
    ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ) g_bcf) (ε / 3) (by positivity)
  filter_upwards [hev_unif, hev_μ] with n hnunif hnμ
  rw [hcompProd_int (μs n) (κs n), hcompProd_int μ κ, Real.dist_eq]
  rw [Real.dist_eq] at hnμ
  have hgn_int : Integrable (fun x ↦ ∫ y, F (x, y) ∂κs n x) (μs n : Measure X) :=
    (F_bcf.integrable ((μs n : Measure X) ⊗ₘ κs n)).integral_compProd
  have hg_int : Integrable (fun x ↦ ∫ y, F (x, y) ∂κ x) (μs n : Measure X) :=
    g_bcf.integrable (μs n : Measure X)
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  let maj : X → ℝ := fun x ↦ K.indicator (fun _ ↦ ε / 3) x + Kᶜ.indicator (fun _ ↦ 2 * M) x
  have hdiff_le (x : X) : |∫ y, F (x, y) ∂κs n x - ∫ y, F (x, y) ∂κ x| ≤ maj x := by
    by_cases hxK : x ∈ K
    · dsimp only [maj]
      rw [indicator_of_mem hxK, indicator_of_notMem (show x ∉ Kᶜ from fun h ↦ h hxK), add_zero]
      have hdist := hnunif x hxK
      rw [Real.dist_eq, abs_sub_comm] at hdist
      exact hdist.le
    · dsimp only [maj]
      rw [indicator_of_notMem hxK, indicator_of_mem (show x ∈ Kᶜ from hxK), zero_add]
      linarith [abs_sub (∫ y, F (x, y) ∂κs n x) (∫ y, F (x, y) ∂κ x),
        hslice_le (κs n) x, hslice_le κ x]
  have hmaj_int : Integrable maj (μs n : Measure X) :=
    ((integrable_const _).indicator hK_meas).add ((integrable_const _).indicator hK_meas.compl)
  have hMaj_val : ∫ x, maj x ∂(μs n : Measure X) ≤ ε / 3 + 2 * M * η_tail := by
    change ∫ x, (K.indicator (fun _ ↦ ε / 3) x + Kᶜ.indicator (fun _ ↦ 2 * M) x)
      ∂(μs n : Measure X) ≤ ε / 3 + 2 * M * η_tail
    rw [integral_add ((integrable_const _).indicator hK_meas)
      ((integrable_const _).indicator hK_meas.compl),
      integral_indicator hK_meas, integral_indicator hK_meas.compl,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
    have hprob_K : ((μs n : Measure X).real K) ≤ 1 := by
      rw [measureReal_def]; exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    have hprob_Kc : ((μs n : Measure X).real Kᶜ) ≤ η_tail := by
      have hle_enn := hK_compl _ ⟨μs n, ⟨n, rfl⟩, rfl⟩
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
        (ENNReal.toReal_ofReal hη_tail_pos.le)
    nlinarith
  have h_step1 : |∫ x, ∫ y, F (x, y) ∂κs n x ∂(μs n : Measure X) -
      ∫ x, ∫ y, F (x, y) ∂κ x ∂(μs n : Measure X)| ≤ 2 * ε / 3 := by
    rw [← integral_sub hgn_int hg_int]
    calc |∫ x, (∫ y, F (x, y) ∂κs n x - ∫ y, F (x, y) ∂κ x) ∂(μs n : Measure X)|
        ≤ ∫ x, |∫ y, F (x, y) ∂κs n x - ∫ y, F (x, y) ∂κ x| ∂(μs n : Measure X) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, maj x ∂(μs n : Measure X) :=
          integral_mono (hgn_int.sub hg_int).abs hmaj_int hdiff_le
      _ ≤ ε / 3 + 2 * M * η_tail := hMaj_val
      _ = 2 * ε / 3 := by dsimp only [η_tail]; field_simp; ring
  have h_step2 : |∫ x, ∫ y, F (x, y) ∂κ x ∂(μs n : Measure X) -
      ∫ x, ∫ y, F (x, y) ∂κ x ∂(μ : Measure X)| < ε / 3 := hnμ
  linarith [abs_sub_le (∫ x, ∫ y, F (x, y) ∂κs n x ∂(μs n : Measure X))
    (∫ x, ∫ y, F (x, y) ∂κ x ∂(μs n : Measure X)) (∫ x, ∫ y, F (x, y) ∂κ x ∂(μ : Measure X))]

variable {E : Type*} [MetricSpace E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]

/-- **Weak convergence of composition-products under locally uniform weak kernel convergence**: on
a proper metric Borel space $E$, if probability measures $\mu_n$ converge weakly to $\mu$,
$\kappa_n$ and $\kappa$ are Markov kernels on $E$, $\kappa$ is a Feller kernel, and $\kappa_n$
converges locally uniformly weakly to $\kappa$ as $n \to \infty$, then $\mu_n \otimes_m \kappa_n$
converges weakly to $\mu \otimes_m \kappa$ in `ProbabilityMeasure (E × E)`. -/
theorem tendsto_compProd_of_tendstoKernelLocallyUniform
    {μs : ℕ → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    {κs : ℕ → Kernel E E} {κ : Kernel E E}
    [∀ n, IsMarkovKernel (κs n)] [IsMarkovKernel κ] [hF : IsFellerKernel κ]
    (hμ : Tendsto μs atTop (𝓝 μ))
    (hκ : TendstoKernelLocallyUniform κs atTop κ) :
    Tendsto (fun n ↦ compProdProbMeasure (μs n) (κs n)) atTop (𝓝 (compProdProbMeasure μ κ)) :=
  tendsto_compProdProbMeasure_of_uniform_on_compacts hμ hF.continuous_integral hκ

/-- **Finite-horizon trajectory convergence under locally uniform weak kernel convergence**: on a
proper metric Borel space $E$, if probability measures $\mu_n$ converge weakly to $\mu$,
$\kappa_n$ and $\kappa$ are Markov kernels on $E$, $\kappa$ is a Feller kernel, and $\kappa_n$
converges locally uniformly weakly to $\kappa$, then for every horizon $m \in \mathbb{N}$ the
$m$-step prefix law `markovChainPrefixLaw (μs n) (κs n) m` converges weakly to
`markovChainPrefixLaw μ κ m` in `ProbabilityMeasure (Fin (m + 1) → E)`. -/
theorem tendsto_markovChainPrefixLaw_of_tendstoKernelLocallyUniform
    {μs : ℕ → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    {κs : ℕ → Kernel E E} {κ : Kernel E E}
    [∀ n, IsMarkovKernel (κs n)] [IsMarkovKernel κ] [hF : IsFellerKernel κ]
    (hμ : Tendsto μs atTop (𝓝 μ))
    (hκ : TendstoKernelLocallyUniform κs atTop κ) (m : ℕ) :
    Tendsto (fun n ↦ markovChainPrefixProbMeasure (μs n) (κs n) m)
      atTop (𝓝 (markovChainPrefixProbMeasure μ κ m)) := by
  induction m with
  | zero =>
    have hconst : Continuous (fun (x : E) (_ : Fin 1) ↦ x) := continuous_pi fun _ ↦ continuous_id
    have h0 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μs μ hμ hconst
    have htarget : μ.map (fun (x : E) (_ : Fin 1) ↦ x) = markovChainPrefixProbMeasure μ κ 0 :=
      Subtype.ext (markovChainPrefixLaw_zero (μ : Measure E) κ).symm
    rw [htarget] at h0
    exact h0.congr fun n ↦ Subtype.ext (markovChainPrefixLaw_zero (μs n : Measure E) (κs n)).symm
  | succ m ih =>
    let lastCoord : (Fin (m + 1) → E) → E := fun w ↦ w (Fin.last m)
    have hlast_cont : Continuous lastCoord := continuous_apply (Fin.last m)
    have hlast_meas : Measurable lastCoord := measurable_pi_apply (Fin.last m)
    let ηs : ℕ → Kernel (Fin (m + 1) → E) E := fun n ↦ (κs n).comap lastCoord hlast_meas
    let η : Kernel (Fin (m + 1) → E) E := κ.comap lastCoord hlast_meas
    have hη_Feller : ∀ f : BoundedContinuousFunction E ℝ,
        Continuous (fun w : Fin (m + 1) → E ↦ ∫ y, f y ∂η w) := fun f ↦ by
      have h_eq : (fun w : Fin (m + 1) → E ↦ ∫ y, f y ∂η w) =
          (fun x : E ↦ ∫ y, f y ∂κ x) ∘ lastCoord := by ext w; simp [η]
      rw [h_eq]; exact (hF.continuous_integral f).comp hlast_cont
    have hη_unif : ∀ (f : BoundedContinuousFunction E ℝ) (K : Set (Fin (m + 1) → E)),
        IsCompact K → TendstoUniformlyOn (fun n w ↦ ∫ y, f y ∂ηs n w)
          (fun w ↦ ∫ y, f y ∂η w) atTop K := fun f K hK V hV ↦ by
      filter_upwards [hκ f (lastCoord '' K) (hK.image hlast_cont) V hV] with n hn w hwK
      simpa only [ηs, η, Kernel.comap_apply] using hn (lastCoord w) ⟨w, hwK, rfl⟩
    have hjoint := tendsto_compProdProbMeasure_of_uniform_on_compacts ih hη_Feller hη_unif
    have hsnoc_cont : Continuous (fun p : (Fin (m + 1) → E) × E ↦
        (Fin.snoc p.1 p.2 : Fin (m + 2) → E)) :=
      continuous_pi fun i ↦
        Fin.lastCases (by simp only [Fin.snoc_last]; exact continuous_snd)
          (fun j ↦ by simp only [Fin.snoc_castSucc]; exact (continuous_apply j).comp continuous_fst)
          i
    have hpush := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hjoint hsnoc_cont
    have htarget : (compProdProbMeasure (markovChainPrefixProbMeasure μ κ m) η).map
        (fun p ↦ (Fin.snoc p.1 p.2 : Fin (m + 2) → E)) =
        markovChainPrefixProbMeasure μ κ (m + 1) :=
      Subtype.ext (markovChainPrefixLaw_succ (μ : Measure E) κ m).symm
    rw [htarget] at hpush
    exact hpush.congr fun n ↦
      Subtype.ext (markovChainPrefixLaw_succ (μs n : Measure E) (κs n) m).symm

/-- **Stability of reversibility under locally uniform weak kernel convergence**: on a proper metric
Borel space $E$, if probability measures $\mu_n$ converge weakly to $\mu$, Markov kernels $\kappa_n$
converge locally uniformly weakly to a Feller Markov kernel $\kappa$, and each $\kappa_n$ is
reversible with respect to $\mu_n$, then $\kappa$ is reversible with respect to $\mu$. -/
theorem isReversible_of_tendstoKernelLocallyUniform
    {μs : ℕ → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    {κs : ℕ → Kernel E E} {κ : Kernel E E}
    [∀ n, IsMarkovKernel (κs n)] [IsMarkovKernel κ] [IsFellerKernel κ]
    (hμ : Tendsto μs atTop (𝓝 μ))
    (hκ : TendstoKernelLocallyUniform κs atTop κ)
    (hrev : ∀ n, (κs n).IsReversible (μs n : Measure E)) :
    κ.IsReversible (μ : Measure E) := by
  have hJ := tendsto_compProd_of_tendstoKernelLocallyUniform hμ hκ
  have hswap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hJ continuous_swap
  have hJn_eq : ∀ n, (compProdProbMeasure (μs n) (κs n)).map Prod.swap =
      compProdProbMeasure (μs n) (κs n) := fun n ↦
    Subtype.ext (isReversible_iff_map_swap_compProd.mp (hrev n))
  have hswap' : Tendsto (fun n ↦ compProdProbMeasure (μs n) (κs n)) atTop
      (𝓝 ((compProdProbMeasure μ κ).map Prod.swap)) := by simpa only [hJn_eq] using hswap
  exact isReversible_of_map_swap_compProd
    (congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hswap' hJ))

/-- **Stability of stationarity under locally uniform weak kernel convergence**: on a proper metric
Borel space $E$, if probability measures $\mu_n$ converge weakly to $\mu$, Markov kernels $\kappa_n$
converge locally uniformly weakly to a Feller Markov kernel $\kappa$, and each $\mu_n$ is invariant
for $\kappa_n$, then $\mu$ is invariant for $\kappa$. -/
theorem invariant_of_tendstoKernelLocallyUniform
    {μs : ℕ → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    {κs : ℕ → Kernel E E} {κ : Kernel E E}
    [∀ n, IsMarkovKernel (κs n)] [IsMarkovKernel κ] [IsFellerKernel κ]
    (hμ : Tendsto μs atTop (𝓝 μ))
    (hκ : TendstoKernelLocallyUniform κs atTop κ)
    (hinv : ∀ n, (κs n).Invariant (μs n : Measure E)) :
    κ.Invariant (μ : Measure E) := by
  have hJ := tendsto_compProd_of_tendstoKernelLocallyUniform hμ hκ
  have hsnd := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hJ continuous_snd
  have hJn_snd : ∀ n, (compProdProbMeasure (μs n) (κs n)).map Prod.snd = μs n := fun n ↦ by
    apply Subtype.ext
    change ((μs n : Measure E) ⊗ₘ κs n).snd = (μs n : Measure E)
    rw [Measure.snd_compProd, (hinv n).def]
  have hsnd' : Tendsto μs atTop (𝓝 ((compProdProbMeasure μ κ).map Prod.snd)) := by
    simpa only [hJn_snd] using hsnd
  have hmeas_eq : ((μ : Measure E) ⊗ₘ κ).snd = (μ : Measure E) :=
    congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hsnd' hμ)
  rwa [Measure.snd_compProd] at hmeas_eq

end MainTheorems

end ProbabilityTheory
