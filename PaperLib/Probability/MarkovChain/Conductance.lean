module

public import PaperLib.Probability.MarkovChain.LazyKernel

/-!
# Stationary Variance, Reversible Dirichlet Forms, and Bottleneck Conductance

On a finite state space $S$, a Markov transition kernel $\kappa$ and a probability measure $\pi$
induce a discrete $\ell^2(\pi)$ inner product, stationary expectation and variance, a bilinear
Dirichlet form $\mathcal{E}_{\kappa,\pi}(f, g) = \langle (I - P_\kappa) f, g \rangle_\pi$, quadratic
Dirichlet energy $\mathcal{E}_{\kappa,\pi}(f)$, ergodic edge flow $Q_{\kappa,\pi}(A, B)$, boundary
conductance ratio $\Phi_{\kappa,\pi}(A)$, and bottleneck conductance $\Phi_*(\kappa, \pi)$. When
$\pi$ is $\kappa$-invariant, the Dirichlet energy admits a nonnegative pairwise squared-difference
expansion, governs one-step variance contraction, and evaluates on indicator functions to the cut
edge flow; when $\kappa$ is $\pi$-reversible, `ProbabilityTheory.markovStepOp` is self-adjoint on
$\ell^2(\pi)$ and $\mathcal{E}_{\kappa,\pi}(f, g)$ is symmetric.

## Main declarations

- `ProbabilityTheory.Kernel.stationaryMean`, `ProbabilityTheory.Kernel.stationaryInner`,
  `ProbabilityTheory.Kernel.stationaryVar`: discrete $\pi$-expectation, $\ell^2(\pi)$ inner
  product, and $\pi$-variance on a finite state space, together with Bochner-integral and
  `ProbabilityTheory.markovStepOp` finite-sum bridges (`stationaryMean_eq_integral`,
  `markovStepOp_eq_sum`).
- `ProbabilityTheory.Kernel.dirichletForm`, `ProbabilityTheory.Kernel.dirichletEnergy`: bilinear
  Dirichlet form $\mathcal{E}_{\kappa,\pi}(f, g) = \langle (I - P_\kappa) f, g \rangle_\pi$ and
  quadratic Dirichlet energy $\mathcal{E}_{\kappa,\pi}(f)$.
- `ProbabilityTheory.Kernel.edgeFlow`, `ProbabilityTheory.Kernel.conductanceRatio`,
  `ProbabilityTheory.Kernel.bottleneckRatio`: ergodic edge flow $Q_{\kappa,\pi}(A, B)$, boundary
  conductance ratio $\Phi_{\kappa,\pi}(A)$, and bottleneck conductance $\Phi_*(\kappa, \pi)$, with
  finite-set attainment (`exists_mem_conductanceRatio_eq_bottleneckRatio`) and cut bounds
  (`bottleneckRatio_le_conductanceRatio`, `bottleneckRatio_mul_measureReal_le_edgeFlow`).
- `ProbabilityTheory.Kernel.stationaryVar_eq_half_sum_sq_sub`,
  `ProbabilityTheory.Kernel.stationaryVar_eq_ciInf_sum_sq_sub`,
  `ProbabilityTheory.Kernel.Invariant.dirichletEnergy_eq_half_sum_sq_sub`,
  `ProbabilityTheory.Kernel.Invariant.half_stationaryVar_sub_le_dirichletEnergy`,
  `ProbabilityTheory.Kernel.IsReversible.stationaryInner_markovStepOp`,
  `ProbabilityTheory.Kernel.IsReversible.dirichletForm_eq_half_sum_mul_sub`,
  `ProbabilityTheory.Kernel.Invariant.edgeFlow_compl_eq`,
  `ProbabilityTheory.Kernel.Invariant.dirichletEnergy_indicator`,
  `ProbabilityTheory.Kernel.stationaryVar_indicator`,
  `ProbabilityTheory.Kernel.Invariant.bottleneckRatio_mem_Icc`: pairwise difference and variational
  variance identities, Dirichlet energy and variance-contraction bounds, reversible symmetry,
  indicator cut evaluations, and $\Phi_*(\kappa, \pi) \in [0, 1]$.
- `ProbabilityTheory.Kernel.bottleneckRatio_cycleKernel_two`,
  `ProbabilityTheory.Kernel.dirichletEnergy_indicator_cycleKernel_two`: non-vacuity witnesses on
  `Fin 2` for `TauCeti.Probability.cycleKernel 2` under `uniformOn Set.univ`.

## References

* Youngwoo Kwon, Qian Qin, Guanyang Wang, Yuchen Wei, *A phase transition in sampling from
  Restricted Boltzmann Machines*, arXiv:2410.08423 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory.Kernel

private lemma double_sum_sq_sub {S : Type*} [Fintype S] (w : S → S → ℝ) (f : S → ℝ) :
    (∑ x : S, ∑ y : S, w x y * (f x - f y) ^ 2) =
      (∑ x : S, ∑ y : S, w x y * f x ^ 2) + (∑ x : S, ∑ y : S, w x y * f y ^ 2) -
        2 * (∑ x : S, ∑ y : S, w x y * (f x * f y)) := by
  have hpt : ∀ x y : S, w x y * (f x - f y) ^ 2 =
      (w x y * f x ^ 2 + w x y * f y ^ 2) - 2 * (w x y * (f x * f y)) := fun _ _ ↦ by ring
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

section DefinitionsAndBasicAPI

variable {S : Type*} [Fintype S] [MeasurableSpace S]

/-- Discrete $\pi$-expectation $\mathbb{E}_\pi[f] = \sum_{x \in S} \pi_{\mathbb{R}}(\{x\}) f(x)$ of
an observable $f : S \to \mathbb{R}$ on a finite state space $S$. -/
noncomputable def stationaryMean (π : Measure S) (f : S → ℝ) : ℝ := ∑ x : S, π.real {x} * f x

/-- Definitional unfolding of `ProbabilityTheory.Kernel.stationaryMean`. -/
lemma stationaryMean_def (π : Measure S) (f : S → ℝ) :
    stationaryMean π f = ∑ x : S, π.real {x} * f x := rfl

/-- The stationary mean of the zero function vanishes. -/
@[simp, grind =]
lemma stationaryMean_zero (π : Measure S) : stationaryMean π 0 = 0 := by simp [stationaryMean_def]

/-- Additivity of `ProbabilityTheory.Kernel.stationaryMean`. -/
lemma stationaryMean_add (π : Measure S) (f g : S → ℝ) :
    stationaryMean π (f + g) = stationaryMean π f + stationaryMean π g := by
  simp_rw [stationaryMean_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Subtractivity of `ProbabilityTheory.Kernel.stationaryMean`. -/
lemma stationaryMean_sub (π : Measure S) (f g : S → ℝ) :
    stationaryMean π (f - g) = stationaryMean π f - stationaryMean π g := by
  simp_rw [stationaryMean_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Scalar-multiplication homogeneity of `ProbabilityTheory.Kernel.stationaryMean`. -/
lemma stationaryMean_smul (π : Measure S) (c : ℝ) (f : S → ℝ) :
    stationaryMean π (c • f) = c * stationaryMean π f := by
  simp_rw [stationaryMean_def, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum]

/-- Discrete $\ell^2(\pi)$ inner product
$\langle f, g \rangle_\pi = \sum_{x \in S} \pi_{\mathbb{R}}(\{x\}) f(x) g(x)$ on $S$. -/
noncomputable def stationaryInner (π : Measure S) (f g : S → ℝ) : ℝ :=
  ∑ x : S, π.real {x} * f x * g x

/-- Definitional unfolding of `ProbabilityTheory.Kernel.stationaryInner`. -/
lemma stationaryInner_def (π : Measure S) (f g : S → ℝ) :
    stationaryInner π f g = ∑ x : S, π.real {x} * f x * g x := rfl

/-- Symmetry of `ProbabilityTheory.Kernel.stationaryInner`. -/
lemma stationaryInner_comm (π : Measure S) (f g : S → ℝ) :
    stationaryInner π f g = stationaryInner π g f := Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Left vanishing of `ProbabilityTheory.Kernel.stationaryInner` at zero. -/
@[simp, grind =]
lemma stationaryInner_zero_left (π : Measure S) (g : S → ℝ) : stationaryInner π 0 g = 0 := by
  simp [stationaryInner_def]

/-- Right vanishing of `ProbabilityTheory.Kernel.stationaryInner` at zero. -/
@[simp, grind =]
lemma stationaryInner_zero_right (π : Measure S) (f : S → ℝ) : stationaryInner π f 0 = 0 := by
  simp [stationaryInner_def]

/-- Left additivity of `ProbabilityTheory.Kernel.stationaryInner`. -/
lemma stationaryInner_add_left (π : Measure S) (f₁ f₂ g : S → ℝ) :
    stationaryInner π (f₁ + f₂) g = stationaryInner π f₁ g + stationaryInner π f₂ g := by
  simp_rw [stationaryInner_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Right additivity of `ProbabilityTheory.Kernel.stationaryInner`. -/
lemma stationaryInner_add_right (π : Measure S) (f g₁ g₂ : S → ℝ) :
    stationaryInner π f (g₁ + g₂) = stationaryInner π f g₁ + stationaryInner π f g₂ := by
  rw [stationaryInner_comm, stationaryInner_add_left, stationaryInner_comm π g₁,
    stationaryInner_comm π g₂]

/-- Left subtractivity of `ProbabilityTheory.Kernel.stationaryInner`. -/
lemma stationaryInner_sub_left (π : Measure S) (f₁ f₂ g : S → ℝ) :
    stationaryInner π (f₁ - f₂) g = stationaryInner π f₁ g - stationaryInner π f₂ g := by
  simp_rw [stationaryInner_def, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Right subtractivity of `ProbabilityTheory.Kernel.stationaryInner`. -/
lemma stationaryInner_sub_right (π : Measure S) (f g₁ g₂ : S → ℝ) :
    stationaryInner π f (g₁ - g₂) = stationaryInner π f g₁ - stationaryInner π f g₂ := by
  rw [stationaryInner_comm, stationaryInner_sub_left, stationaryInner_comm π g₁,
    stationaryInner_comm π g₂]

/-- Left scalar homogeneity of `ProbabilityTheory.Kernel.stationaryInner`. -/
lemma stationaryInner_smul_left (π : Measure S) (c : ℝ) (f g : S → ℝ) :
    stationaryInner π (c • f) g = c * stationaryInner π f g := by
  simp_rw [stationaryInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Right scalar homogeneity of `ProbabilityTheory.Kernel.stationaryInner`. -/
lemma stationaryInner_smul_right (π : Measure S) (c : ℝ) (f g : S → ℝ) :
    stationaryInner π f (c • g) = c * stationaryInner π f g := by
  rw [stationaryInner_comm, stationaryInner_smul_left, stationaryInner_comm]

/-- Self inner product expressed as the $\pi$-weighted sum of squares. -/
lemma stationaryInner_self_eq_sum_sq (π : Measure S) (f : S → ℝ) :
    stationaryInner π f f = ∑ x : S, π.real {x} * f x ^ 2 :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nonnegativity of the $\ell^2(\pi)$ self inner product. -/
lemma stationaryInner_self_nonneg (π : Measure S) (f : S → ℝ) : 0 ≤ stationaryInner π f f := by
  rw [stationaryInner_self_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _)

/-- Discrete $\pi$-variance
$\mathrm{Var}_\pi(f) = \sum_{x \in S} \pi_{\mathbb{R}}(\{x\}) (f(x) - \mathbb{E}_\pi[f])^2$. -/
noncomputable def stationaryVar (π : Measure S) (f : S → ℝ) : ℝ :=
  ∑ x : S, π.real {x} * (f x - stationaryMean π f) ^ 2

/-- Definitional unfolding of `ProbabilityTheory.Kernel.stationaryVar`. -/
lemma stationaryVar_def (π : Measure S) (f : S → ℝ) :
    stationaryVar π f = ∑ x : S, π.real {x} * (f x - stationaryMean π f) ^ 2 := rfl

/-- The stationary variance of the zero function vanishes. -/
@[simp, grind =]
lemma stationaryVar_zero (π : Measure S) : stationaryVar π 0 = 0 := by simp [stationaryVar_def]

/-- Nonnegativity of `ProbabilityTheory.Kernel.stationaryVar`. -/
lemma stationaryVar_nonneg (π : Measure S) (f : S → ℝ) : 0 ≤ stationaryVar π f :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _)

/-- Quadratic scaling of `ProbabilityTheory.Kernel.stationaryVar` under scalar multiplication. -/
lemma stationaryVar_smul (π : Measure S) (c : ℝ) (f : S → ℝ) :
    stationaryVar π (c • f) = c ^ 2 * stationaryVar π f := by
  rw [stationaryVar_def, stationaryMean_smul, stationaryVar_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Bilinear Dirichlet form $\mathcal{E}_{\kappa,\pi}(f, g) =
\langle (I - P_\kappa) f, g \rangle_\pi$ on a finite state space $S$. -/
noncomputable def dirichletForm (κ : Kernel S S) (π : Measure S) (f g : S → ℝ) : ℝ :=
  stationaryInner π (fun x ↦ f x - markovStepOp κ f x) g

/-- Definitional unfolding of `ProbabilityTheory.Kernel.dirichletForm`. -/
lemma dirichletForm_def (κ : Kernel S S) (π : Measure S) (f g : S → ℝ) :
    κ.dirichletForm π f g = stationaryInner π (fun x ↦ f x - markovStepOp κ f x) g := rfl

/-- Left vanishing of `ProbabilityTheory.Kernel.dirichletForm` at zero. -/
@[simp, grind =]
lemma dirichletForm_zero_left (κ : Kernel S S) (π : Measure S) (g : S → ℝ) :
    κ.dirichletForm π 0 g = 0 := by
  simp_rw [dirichletForm_def, Pi.zero_apply, markovStepOp_zero, sub_zero]
  exact stationaryInner_zero_left π g

/-- Right vanishing of `ProbabilityTheory.Kernel.dirichletForm` at zero. -/
@[simp, grind =]
lemma dirichletForm_zero_right (κ : Kernel S S) (π : Measure S) (f : S → ℝ) :
    κ.dirichletForm π f 0 = 0 := by simp [dirichletForm_def]

/-- Left scalar homogeneity of `ProbabilityTheory.Kernel.dirichletForm`. -/
lemma dirichletForm_smul_left (κ : Kernel S S) (π : Measure S) (c : ℝ) (f g : S → ℝ) :
    κ.dirichletForm π (c • f) g = c * κ.dirichletForm π f g := by
  rw [dirichletForm_def, dirichletForm_def, ← stationaryInner_smul_left]
  congr 1; ext x; simp only [Pi.smul_apply, smul_eq_mul, markovStepOp_smul]; ring

/-- Right scalar homogeneity of `ProbabilityTheory.Kernel.dirichletForm`. -/
lemma dirichletForm_smul_right (κ : Kernel S S) (π : Measure S) (c : ℝ) (f g : S → ℝ) :
    κ.dirichletForm π f (c • g) = c * κ.dirichletForm π f g := stationaryInner_smul_right π c _ g

/-- For a Markov kernel, `ProbabilityTheory.Kernel.dirichletForm` vanishes on constant left
arguments. -/
@[simp]
lemma dirichletForm_const_left (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S)
    (c : ℝ) (g : S → ℝ) : κ.dirichletForm π (fun _ ↦ c) g = 0 := by
  simp_rw [dirichletForm_def, markovStepOp_const, sub_self]; exact stationaryInner_zero_left π g

/-- Quadratic Dirichlet energy $\mathcal{E}_{\kappa,\pi}(f) = \mathcal{E}_{\kappa,\pi}(f, f)$. -/
noncomputable def dirichletEnergy (κ : Kernel S S) (π : Measure S) (f : S → ℝ) : ℝ :=
  κ.dirichletForm π f f

/-- Definitional unfolding of `ProbabilityTheory.Kernel.dirichletEnergy`. -/
lemma dirichletEnergy_def (κ : Kernel S S) (π : Measure S) (f : S → ℝ) :
    κ.dirichletEnergy π f = κ.dirichletForm π f f := rfl

/-- The Dirichlet energy of the zero function vanishes. -/
@[simp, grind =]
lemma dirichletEnergy_zero (κ : Kernel S S) (π : Measure S) : κ.dirichletEnergy π 0 = 0 := by
  simp [dirichletEnergy_def]

/-- For a Markov kernel, the Dirichlet energy of any constant function vanishes. -/
@[simp]
lemma dirichletEnergy_const (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S) (c : ℝ) :
    κ.dirichletEnergy π (fun _ ↦ c) = 0 := dirichletForm_const_left κ π c _

/-- Quadratic scaling of `ProbabilityTheory.Kernel.dirichletEnergy` under scalar multiplication. -/
lemma dirichletEnergy_smul (κ : Kernel S S) (π : Measure S) (c : ℝ) (f : S → ℝ) :
    κ.dirichletEnergy π (c • f) = c ^ 2 * κ.dirichletEnergy π f := by
  rw [dirichletEnergy_def, dirichletForm_smul_left, dirichletForm_smul_right, ← dirichletEnergy_def]
  ring

/-- Ergodic edge flow $Q_{\kappa,\pi}(A, B) = \sum_{x \in A} \sum_{y \in B} \pi_{\mathbb{R}}(\{x\})
(\kappa(x, \{y\}))_{\mathbb{R}}$ from $A \subseteq S$ to $B \subseteq S$. -/
noncomputable def edgeFlow (κ : Kernel S S) (π : Measure S) (A B : Set S) : ℝ :=
  ∑ x : S, ∑ y : S, A.indicator (fun x ↦ B.indicator (fun y ↦ π.real {x} * (κ x).real {y}) y) x

/-- Definitional unfolding of `ProbabilityTheory.Kernel.edgeFlow`. -/
lemma edgeFlow_def (κ : Kernel S S) (π : Measure S) (A B : Set S) :
    κ.edgeFlow π A B = ∑ x : S, ∑ y : S,
      A.indicator (fun x ↦ B.indicator (fun y ↦ π.real {x} * (κ x).real {y}) y) x := rfl

/-- Edge flow out of the empty set vanishes. -/
@[simp, grind =]
lemma edgeFlow_empty_left (κ : Kernel S S) (π : Measure S) (B : Set S) :
    κ.edgeFlow π ∅ B = 0 := by simp [edgeFlow_def]

/-- Edge flow into the empty set vanishes. -/
@[simp, grind =]
lemma edgeFlow_empty_right (κ : Kernel S S) (π : Measure S) (A : Set S) :
    κ.edgeFlow π A ∅ = 0 := by simp [edgeFlow_def]

/-- Nonnegativity of `ProbabilityTheory.Kernel.edgeFlow`. -/
lemma edgeFlow_nonneg (κ : Kernel S S) (π : Measure S) (A B : Set S) : 0 ≤ κ.edgeFlow π A B := by
  rw [edgeFlow_def]
  refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ ?_
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;>
    simp [hx, hy, mul_nonneg measureReal_nonneg measureReal_nonneg]

/-- Boundary conductance ratio $\Phi_{\kappa,\pi}(A) = Q_{\kappa,\pi}(A, S \setminus A) /
\pi_{\mathbb{R}}(A)$ of a subset $A \subseteq S$. -/
noncomputable def conductanceRatio (κ : Kernel S S) (π : Measure S) (A : Set S) : ℝ :=
  κ.edgeFlow π A Aᶜ / π.real A

/-- Definitional unfolding of `ProbabilityTheory.Kernel.conductanceRatio`. -/
lemma conductanceRatio_def (κ : Kernel S S) (π : Measure S) (A : Set S) :
    κ.conductanceRatio π A = κ.edgeFlow π A Aᶜ / π.real A := rfl

/-- The conductance ratio of the empty set is zero. -/
@[simp, grind =]
lemma conductanceRatio_empty (κ : Kernel S S) (π : Measure S) : κ.conductanceRatio π ∅ = 0 := by
  simp [conductanceRatio_def]

/-- Nonnegativity of `ProbabilityTheory.Kernel.conductanceRatio`. -/
lemma conductanceRatio_nonneg (κ : Kernel S S) (π : Measure S) (A : Set S) :
    0 ≤ κ.conductanceRatio π A := div_nonneg (edgeFlow_nonneg κ π A Aᶜ) measureReal_nonneg

/-- Bottleneck conductance (Cheeger ratio)
$\Phi_*(\kappa, \pi) = \min\{Q_{\kappa,\pi}(A, S \setminus A) / \pi_{\mathbb{R}}(A) :
0 < \pi_{\mathbb{R}}(A) \le 1/2\}$ when such a cut exists, and $1$ otherwise. -/
noncomputable def bottleneckRatio (κ : Kernel S S) (π : Measure S) : ℝ := by
  classical
  exact if {A : Set S | 0 < π.real A ∧ π.real A ≤ 1 / 2}.Nonempty then
    sInf (κ.conductanceRatio π '' {A : Set S | 0 < π.real A ∧ π.real A ≤ 1 / 2}) else 1

/-- Definitional unfolding of `ProbabilityTheory.Kernel.bottleneckRatio`. -/
lemma bottleneckRatio_def (κ : Kernel S S) (π : Measure S)
    [Decidable ({A : Set S | 0 < π.real A ∧ π.real A ≤ 1 / 2}.Nonempty)] :
    κ.bottleneckRatio π = if {A : Set S | 0 < π.real A ∧ π.real A ≤ 1 / 2}.Nonempty then
      sInf (κ.conductanceRatio π '' {A : Set S | 0 < π.real A ∧ π.real A ≤ 1 / 2}) else 1 := by
  change @ite _ ({A : Set S | 0 < π.real A ∧ π.real A ≤ 1 / 2}.Nonempty) (Classical.propDecidable _)
    (sInf (κ.conductanceRatio π '' {A : Set S | 0 < π.real A ∧ π.real A ≤ 1 / 2})) 1 = _
  congr

/-- When $\{A \subseteq S : 0 < \pi_{\mathbb{R}}(A) \le 1/2\}$ is nonempty, the bottleneck
conductance $\Phi_*(\kappa, \pi)$ is attained by some subset $A \subseteq S$. -/
theorem exists_mem_conductanceRatio_eq_bottleneckRatio (κ : Kernel S S) (π : Measure S)
    (hne : {A : Set S | 0 < π.real A ∧ π.real A ≤ 1 / 2}.Nonempty) :
    ∃ A : Set S, (0 < π.real A ∧ π.real A ≤ 1 / 2) ∧
      κ.conductanceRatio π A = κ.bottleneckRatio π := by
  classical
  obtain ⟨A, hA, hEq⟩ := (hne.image (κ.conductanceRatio π)).csInf_mem (Set.toFinite _)
  exact ⟨A, hA, by rw [bottleneckRatio_def κ π, ite_eq_left hne, hEq]⟩

/-- For every subset $A \subseteq S$ with $0 < \pi_{\mathbb{R}}(A) \le 1/2$, the bottleneck
conductance is bounded above by $\Phi_{\kappa,\pi}(A)$. -/
theorem bottleneckRatio_le_conductanceRatio (κ : Kernel S S) (π : Measure S) {A : Set S}
    (hA₀ : 0 < π.real A) (hA₁ : π.real A ≤ 1 / 2) :
    κ.bottleneckRatio π ≤ κ.conductanceRatio π A := by
  classical
  rw [bottleneckRatio_def κ π, ite_eq_left ⟨A, hA₀, hA₁⟩]
  exact csInf_le (Set.toFinite _).bddBelow ⟨A, ⟨hA₀, hA₁⟩, rfl⟩

/-- Every subset $A \subseteq S$ of stationary real measure $\pi_{\mathbb{R}}(A) \le 1/2$ satisfies
$\Phi_*(\kappa, \pi)\,\pi_{\mathbb{R}}(A) \le Q_{\kappa,\pi}(A, S \setminus A)$ (including when
$\pi_{\mathbb{R}}(A) = 0$). -/
theorem bottleneckRatio_mul_measureReal_le_edgeFlow (κ : Kernel S S) (π : Measure S) {A : Set S}
    (hA : π.real A ≤ 1 / 2) : κ.bottleneckRatio π * π.real A ≤ κ.edgeFlow π A Aᶜ := by
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := π) (s := A)) with h0 | hpos
  · rw [← h0, mul_zero]; exact edgeFlow_nonneg κ π A Aᶜ
  · exact (le_div_iff₀ hpos).mp (bottleneckRatio_le_conductanceRatio κ π hpos hA)

end DefinitionsAndBasicAPI

section SingletonBridgesAndCutIdentities

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma measureReal_eq_sum_indicator (μ : Measure S) [IsFiniteMeasure μ] (A : Set S) :
    μ.real A = ∑ x : S, A.indicator (fun z ↦ μ.real {z}) x := by
  classical
  rw [← Set.coe_toFinset A, ← MeasureTheory.sum_measureReal_singleton]
  simp [Set.indicator_apply, Finset.sum_ite]

/-- On a finite discrete measurable space, `stationaryMean π f` coincides with the Bochner integral
$\int_S f\,\mathrm{d}\pi$ for every finite measure $\pi$. -/
theorem stationaryMean_eq_integral (π : Measure S) [IsFiniteMeasure π] (f : S → ℝ) :
    stationaryMean π f = ∫ x, f x ∂π := by
  rw [integral_fintype Integrable.of_finite, stationaryMean_def]; simp_rw [smul_eq_mul]

/-- On a finite discrete measurable space, `ProbabilityTheory.markovStepOp` expands as the finite
row sum $(P_\kappa f)(x) = \sum_{y \in S} (\kappa(x, \{y\}))_{\mathbb{R}} f(y)$ for any finite
kernel $\kappa$. -/
theorem markovStepOp_eq_sum (κ : Kernel S S) [IsFiniteKernel κ] (f : S → ℝ) (x : S) :
    markovStepOp κ f x = ∑ y : S, (κ x).real {y} * f y := by
  rw [markovStepOp_apply, ← stationaryMean_eq_integral (κ x) f, stationaryMean_def]

/-- Under a probability measure $\pi$, the stationary mean of a constant function is $c$. -/
@[simp]
lemma stationaryMean_const (π : Measure S) [IsProbabilityMeasure π] (c : ℝ) :
    stationaryMean π (fun _ ↦ c) = c := by
  rw [stationaryMean_eq_integral, integral_const, probReal_univ, one_smul]

/-- Under a probability measure $\pi$, the stationary variance of a constant function vanishes. -/
@[simp]
lemma stationaryVar_const (π : Measure S) [IsProbabilityMeasure π] (c : ℝ) :
    stationaryVar π (fun _ ↦ c) = 0 := by simp [stationaryVar_def]

/-- Shift invariance of `ProbabilityTheory.Kernel.stationaryVar` by additive constants. -/
lemma stationaryVar_sub_const (π : Measure S) [IsProbabilityMeasure π] (f : S → ℝ) (c : ℝ) :
    stationaryVar π (fun x ↦ f x - c) = stationaryVar π f := by
  have hmean : stationaryMean π (fun x ↦ f x - c) = stationaryMean π f - c := by
    change stationaryMean π (f - fun _ ↦ c) = _; rw [stationaryMean_sub, stationaryMean_const]
  simp_rw [stationaryVar_def, hmean, sub_sub_sub_cancel_right]

/-- Identity $\mathrm{Var}_\pi(f) = \langle f, f \rangle_\pi - \mathbb{E}_\pi[f]^2$. -/
lemma stationaryVar_eq_sub_sq_mean (π : Measure S) [IsProbabilityMeasure π] (f : S → ℝ) :
    stationaryVar π f = stationaryInner π f f - stationaryMean π f ^ 2 := by
  set m := stationaryMean π f
  calc stationaryVar π f
      = ∑ x : S, (π.real {x} * f x ^ 2 - 2 * m * (π.real {x} * f x) + m ^ 2 * π.real {x}) := by
        rw [stationaryVar_def]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = stationaryInner π f f - m ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← stationaryInner_self_eq_sum_sq, ← stationaryMean_def,
          MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
        ring

/-- Pairwise squared-difference formula for the stationary variance:
$\mathrm{Var}_\pi(f) = \frac{1}{2}\sum_{x, y \in S} \pi_{\mathbb{R}}(\{x\}) \pi_{\mathbb{R}}(\{y\})
(f(x) - f(y))^2$. -/
theorem stationaryVar_eq_half_sum_sq_sub (π : Measure S) [IsProbabilityMeasure π] (f : S → ℝ) :
    stationaryVar π f =
      (1 / 2) * ∑ x : S, ∑ y : S, π.real {x} * π.real {y} * (f x - f y) ^ 2 := by
  have ht1 : (∑ x : S, ∑ y : S, π.real {x} * π.real {y} * f x ^ 2) = stationaryInner π f f := by
    rw [stationaryInner_self_eq_sum_sq]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [show (∑ y : S, π.real {x} * π.real {y} * f x ^ 2) =
      (π.real {x} * f x ^ 2) * ∑ y : S, π.real {y} by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, probReal_univ, mul_one]
  have ht2 : (∑ x : S, ∑ y : S, π.real {x} * π.real {y} * f y ^ 2) = stationaryInner π f f := by
    rw [Finset.sum_comm, ← ht1]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have ht3 : (∑ x : S, ∑ y : S, π.real {x} * π.real {y} * (f x * f y)) =
      stationaryMean π f ^ 2 := by
    rw [sq, stationaryMean_def, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [double_sum_sq_sub, ht1, ht2, ht3, stationaryVar_eq_sub_sq_mean]; ring

/-- For every constant $c \in \mathbb{R}$, $\mathrm{Var}_\pi(f) \le \sum_{x \in S}
\pi_{\mathbb{R}}(\{x\}) (f(x) - c)^2$. -/
theorem stationaryVar_le_sum_sq_sub (π : Measure S) [IsProbabilityMeasure π] (f : S → ℝ) (c : ℝ) :
    stationaryVar π f ≤ ∑ x : S, π.real {x} * (f x - c) ^ 2 := by
  have hpt : ∀ x : S, π.real {x} * (f x - c) ^ 2 =
      π.real {x} * f x ^ 2 - 2 * c * (π.real {x} * f x) + c ^ 2 * π.real {x} := fun _ ↦ by ring
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← stationaryInner_self_eq_sum_sq, ← stationaryMean_def, MeasureTheory.sum_measureReal_singleton,
    Finset.coe_univ, probReal_univ, stationaryVar_eq_sub_sq_mean]
  nlinarith [sq_nonneg (stationaryMean π f - c)]

/-- Variational characterization of stationary variance:
$\mathrm{Var}_\pi(f) = \inf_{c \in \mathbb{R}} \sum_{x \in S} \pi_{\mathbb{R}}(\{x\})
(f(x) - c)^2$. -/
theorem stationaryVar_eq_ciInf_sum_sq_sub (π : Measure S) [IsProbabilityMeasure π] (f : S → ℝ) :
    stationaryVar π f = ⨅ c : ℝ, ∑ x : S, π.real {x} * (f x - c) ^ 2 := by
  refine le_antisymm (le_ciInf (stationaryVar_le_sum_sq_sub π f)) ?_
  have hbdd : BddBelow (Set.range fun c : ℝ ↦ ∑ x : S, π.real {x} * (f x - c) ^ 2) :=
    ⟨stationaryVar π f, by rintro _ ⟨c, rfl⟩; exact stationaryVar_le_sum_sq_sub π f c⟩
  exact (ciInf_le hbdd (stationaryMean π f)).trans_eq (stationaryVar_def π f).symm

/-- Variance of an indicator $\mathbf{1}_A$ under a probability measure $\pi$:
$\mathrm{Var}_\pi(\mathbf{1}_A) = \pi_{\mathbb{R}}(A)\bigl(1 - \pi_{\mathbb{R}}(A)\bigr)$. -/
theorem stationaryVar_indicator (π : Measure S) [IsProbabilityMeasure π] (A : Set S) :
    stationaryVar π (A.indicator 1) = π.real A * (1 - π.real A) := by
  have hmean : stationaryMean π (A.indicator 1) = π.real A := by
    rw [stationaryMean_def, measureReal_eq_sum_indicator]
    exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx]
  have hinner : stationaryInner π (A.indicator 1) (A.indicator 1) = π.real A := by
    rw [stationaryInner_def, measureReal_eq_sum_indicator]
    exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx]
  rw [stationaryVar_eq_sub_sq_mean, hinner, hmean]; ring

private lemma Invariant.sum_measureReal_mul_apply_singleton {κ : Kernel S S} [IsFiniteKernel κ]
    {π : Measure S} [IsFiniteMeasure π] (hπ : κ.Invariant π) (y : S) :
    (∑ x : S, π.real {x} * (κ x).real {y}) = π.real {y} := by
  have h := invariant_iff_singleton.mp hπ y
  rw [tsum_fintype] at h; rw [Measure.real_def, ← h, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun _ _ ↦ by rw [ENNReal.toReal_mul, Measure.real_def]; rfl
  · intro x _; exact ENNReal.mul_ne_top (measure_ne_top π {x}) (measure_ne_top (κ x) {y})

/-- When $\pi$ is $\kappa$-invariant, summing $f(y) g(y)$ against the transition weights recovers
`stationaryInner π f g`. -/
lemma Invariant.double_sum_right_mul {κ : Kernel S S} [IsFiniteKernel κ]
    {π : Measure S} [IsFiniteMeasure π] (hπ : κ.Invariant π) (f g : S → ℝ) :
    (∑ x : S, ∑ y : S, π.real {x} * (κ x).real {y} * (f y * g y)) = stationaryInner π f g := by
  rw [Finset.sum_comm, stationaryInner_def]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.sum_mul, hπ.sum_measureReal_mul_apply_singleton]; ring

/-- For a Markov kernel $\kappa$, summing $f(x) g(x)$ against the transition weights recovers
`stationaryInner π f g`. -/
lemma double_sum_left_mul (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S) (f g : S → ℝ) :
    (∑ x : S, ∑ y : S, π.real {x} * (κ x).real {y} * (f x * g x)) = stationaryInner π f g := by
  rw [stationaryInner_def]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [show (∑ y : S, π.real {x} * (κ x).real {y} * (f x * g x)) =
    (π.real {x} * f x * g x) * ∑ y : S, (κ x).real {y} by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, probReal_univ, mul_one]

/-- When $\pi$ is $\kappa$-invariant, `markovStepOp κ` preserves `stationaryMean π`. -/
lemma Invariant.stationaryMean_markovStepOp {κ : Kernel S S} [IsFiniteKernel κ]
    {π : Measure S} [IsFiniteMeasure π] (hπ : κ.Invariant π) (f : S → ℝ) :
    stationaryMean π (markovStepOp κ f) = stationaryMean π f := by
  simp_rw [stationaryMean_def, markovStepOp_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [show (∑ x : S, π.real {x} * ((κ x).real {y} * f y)) =
    (∑ x : S, π.real {x} * (κ x).real {y}) * f y by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    hπ.sum_measureReal_mul_apply_singleton]

/-- When $\pi$ is $\kappa$-invariant for a Markov kernel $\kappa$, the Dirichlet energy satisfies
$\mathcal{E}_{\kappa,\pi}(f) = \frac{1}{2}\sum_{x, y \in S} \pi_{\mathbb{R}}(\{x\})
(\kappa(x, \{y\}))_{\mathbb{R}} (f(x) - f(y))^2$. -/
theorem Invariant.dirichletEnergy_eq_half_sum_sq_sub {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsFiniteMeasure π] (hπ : κ.Invariant π) (f : S → ℝ) :
    κ.dirichletEnergy π f =
      (1 / 2) * ∑ x : S, ∑ y : S, π.real {x} * (κ x).real {y} * (f x - f y) ^ 2 := by
  have h3 : (∑ x : S, ∑ y : S, π.real {x} * (κ x).real {y} * (f x * f y)) =
      stationaryInner π (markovStepOp κ f) f := by
    rw [stationaryInner_def]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [markovStepOp_eq_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdir : κ.dirichletEnergy π f =
      stationaryInner π f f - stationaryInner π (markovStepOp κ f) f := by
    rw [dirichletEnergy_def, dirichletForm_def]
    exact stationaryInner_sub_left π f (markovStepOp κ f) f
  simp_rw [double_sum_sq_sub, sq]
  rw [double_sum_left_mul, hπ.double_sum_right_mul, h3, hdir]; ring

/-- Shift invariance of `ProbabilityTheory.Kernel.dirichletEnergy` by additive constants when $\pi$
is $\kappa$-invariant. -/
lemma Invariant.dirichletEnergy_sub_const {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsFiniteMeasure π] (hπ : κ.Invariant π) (f : S → ℝ) (c : ℝ) :
    κ.dirichletEnergy π (fun x ↦ f x - c) = κ.dirichletEnergy π f := by
  simp_rw [hπ.dirichletEnergy_eq_half_sum_sq_sub, sub_sub_sub_cancel_right]

/-- Nonnegativity of the Dirichlet energy $\mathcal{E}_{\kappa,\pi}(f) \ge 0$ when $\pi$ is
$\kappa$-invariant. -/
theorem Invariant.dirichletEnergy_nonneg {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsFiniteMeasure π] (hπ : κ.Invariant π) (f : S → ℝ) :
    0 ≤ κ.dirichletEnergy π f := by
  rw [hπ.dirichletEnergy_eq_half_sum_sq_sub]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) (sq_nonneg _))

private lemma sq_markovStepOp_le {T : Type*} [Finite T] [MeasurableSpace T]
    [MeasurableSingletonClass T] (κ : Kernel T T) [IsMarkovKernel κ] (g : T → ℝ) (x : T) :
    markovStepOp κ g x ^ 2 ≤ markovStepOp κ (fun y ↦ g y ^ 2) x := by
  cases nonempty_fintype T
  rw [markovStepOp_eq_sum, markovStepOp_eq_sum]
  simpa [MeasureTheory.sum_measureReal_singleton] using
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (f := fun y : T ↦ (κ x).real {y}) (g := fun y : T ↦ (κ x).real {y} * g y ^ 2)
      (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _))
      (fun _ _ ↦ le_of_eq (by ring))

/-- $\ell^2(\pi)$-contraction of `markovStepOp κ` when $\pi$ is $\kappa$-invariant. -/
lemma Invariant.stationaryInner_markovStepOp_self_le {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsFiniteMeasure π] (hπ : κ.Invariant π) (g : S → ℝ) :
    stationaryInner π (markovStepOp κ g) (markovStepOp κ g) ≤ stationaryInner π g g := by
  rw [stationaryInner_self_eq_sum_sq, stationaryInner_self_eq_sum_sq]
  exact (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (sq_markovStepOp_le κ g x)
    measureReal_nonneg).trans_eq
    (by simpa only [stationaryMean_def] using hπ.stationaryMean_markovStepOp fun y ↦ g y ^ 2)

/-- Contraction of stationary variance under `markovStepOp` when $\pi$ is $\kappa$-invariant:
$\mathrm{Var}_\pi(P_\kappa f) \le \mathrm{Var}_\pi(f)$. -/
theorem Invariant.stationaryVar_markovStepOp_le {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (f : S → ℝ) :
    stationaryVar π (markovStepOp κ f) ≤ stationaryVar π f := by
  rw [stationaryVar_eq_sub_sq_mean, stationaryVar_eq_sub_sq_mean, hπ.stationaryMean_markovStepOp]
  linarith [hπ.stationaryInner_markovStepOp_self_le f]

/-- Centering identities expressing stationary variance, one-step variance, and Dirichlet energy of
$f$ in terms of the mean-zero observable $g = f - \mathbb{E}_\pi[f]$. -/
lemma Invariant.center_stationaryVar_and_energy {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (f : S → ℝ) :
    let g := fun x ↦ f x - stationaryMean π f
    stationaryMean π g = 0 ∧ stationaryVar π f = stationaryInner π g g ∧
      stationaryVar π (markovStepOp κ f) = stationaryInner π (markovStepOp κ g) (markovStepOp κ g) ∧
      κ.dirichletEnergy π f = stationaryInner π g g - stationaryInner π (markovStepOp κ g) g := by
  intro g
  have hg_mean : stationaryMean π g = 0 := by
    change stationaryMean π (f - fun _ ↦ stationaryMean π f) = 0
    rw [stationaryMean_sub, stationaryMean_const, sub_self]
  have hg_var : stationaryVar π f = stationaryInner π g g := by
    rw [← stationaryVar_sub_const π f (stationaryMean π f), stationaryVar_eq_sub_sq_mean,
      hg_mean, sq, mul_zero, sub_zero]
  have hPg : (fun x ↦ markovStepOp κ f x - stationaryMean π f) = markovStepOp κ g := by
    ext x; change _ = markovStepOp κ (f - fun _ ↦ stationaryMean π f) x
    rw [markovStepOp_sub κ Integrable.of_finite Integrable.of_finite, markovStepOp_const]
  refine ⟨hg_mean, hg_var, ?_, ?_⟩
  · rw [← stationaryVar_sub_const π (markovStepOp κ f) (stationaryMean π f), hPg,
      stationaryVar_eq_sub_sq_mean, hπ.stationaryMean_markovStepOp, hg_mean, sq, mul_zero, sub_zero]
  · rw [← hπ.dirichletEnergy_sub_const f (stationaryMean π f), dirichletEnergy_def,
      dirichletForm_def]
    exact stationaryInner_sub_left π g (markovStepOp κ g) g

/-- One-step variance-dissipation bound when $\pi$ is $\kappa$-invariant:
$\frac{1}{2}\bigl(\mathrm{Var}_\pi(f) - \mathrm{Var}_\pi(P_\kappa f)\bigr) \le
\mathcal{E}_{\kappa,\pi}(f)$. -/
theorem Invariant.half_stationaryVar_sub_le_dirichletEnergy {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (f : S → ℝ) :
    (1 / 2) * (stationaryVar π f - stationaryVar π (markovStepOp κ f)) ≤
      κ.dirichletEnergy π f := by
  obtain ⟨-, hg_var, hPg_var, hE⟩ := hπ.center_stationaryVar_and_energy f
  set g := fun x ↦ f x - stationaryMean π f
  have hnn := stationaryInner_self_nonneg π (g - markovStepOp κ g)
  rw [stationaryInner_sub_left, stationaryInner_sub_right, stationaryInner_sub_right,
    stationaryInner_comm π g (markovStepOp κ g)] at hnn
  linarith [hπ.stationaryInner_markovStepOp_self_le g]

/-- Self-adjointness of `markovStepOp` on $\ell^2(\pi)$ for a $\pi$-reversible finite kernel:
$\langle P_\kappa f, g \rangle_\pi = \langle f, P_\kappa g \rangle_\pi$. -/
theorem IsReversible.stationaryInner_markovStepOp {κ : Kernel S S} [IsFiniteKernel κ]
    {π : Measure S} (hrev : κ.IsReversible π) (f g : S → ℝ) :
    stationaryInner π (markovStepOp κ f) g = stationaryInner π f (markovStepOp κ g) := by
  simp_rw [stationaryInner_def, markovStepOp_eq_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  have hxy : π.real {x} * (κ x).real {y} = π.real {y} * (κ y).real {x} := by
    simpa only [Measure.real_def, ENNReal.toReal_mul] using
      congrArg ENNReal.toReal (isReversible_iff_singleton.mp hrev x y)
  linear_combination f y * g x * hxy

/-- Polarized pairwise-difference formula for the bilinear Dirichlet form of a $\pi$-reversible
Markov kernel: $\mathcal{E}_{\kappa,\pi}(f, g) = \frac{1}{2}\sum_{x, y \in S}
\pi_{\mathbb{R}}(\{x\}) (\kappa(x, \{y\}))_{\mathbb{R}} (f(x) - f(y))(g(x) - g(y))$. -/
theorem IsReversible.dirichletForm_eq_half_sum_mul_sub {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsFiniteMeasure π] (hrev : κ.IsReversible π) (f g : S → ℝ) :
    κ.dirichletForm π f g =
      (1 / 2) * ∑ x : S, ∑ y : S,
        π.real {x} * (κ x).real {y} * (f x - f y) * (g x - g y) := by
  have hπ := hrev.invariant
  have h3 : ∀ u v : S → ℝ, (∑ x : S, ∑ y : S, π.real {x} * (κ x).real {y} * (u y * v x)) =
      stationaryInner π (markovStepOp κ u) v := fun u v ↦ by
    rw [stationaryInner_def]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [markovStepOp_eq_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpt : ∀ x y : S, π.real {x} * (κ x).real {y} * (f x - f y) * (g x - g y) =
      π.real {x} * (κ x).real {y} * (f x * g x) + π.real {x} * (κ x).real {y} * (f y * g y) -
        π.real {x} * (κ x).real {y} * (g y * f x) -
        π.real {x} * (κ x).real {y} * (f y * g x) := fun _ _ ↦ by ring
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hdir : κ.dirichletForm π f g =
      stationaryInner π f g - stationaryInner π (markovStepOp κ f) g := by
    rw [dirichletForm_def]; exact stationaryInner_sub_left π f (markovStepOp κ f) g
  rw [double_sum_left_mul, hπ.double_sum_right_mul, h3 g f, h3 f g,
    hrev.stationaryInner_markovStepOp g f, stationaryInner_comm π g, hdir]; ring

/-- Symmetry of the bilinear Dirichlet form $\mathcal{E}_{\kappa,\pi}(f, g) =
\mathcal{E}_{\kappa,\pi}(g, f)$ for a $\pi$-reversible finite kernel. -/
theorem IsReversible.dirichletForm_symm {κ : Kernel S S} [IsFiniteKernel κ]
    {π : Measure S} (hrev : κ.IsReversible π) (f g : S → ℝ) :
    κ.dirichletForm π f g = κ.dirichletForm π g f := by
  rw [dirichletForm_def, dirichletForm_def]
  change stationaryInner π (f - markovStepOp κ f) g = stationaryInner π (g - markovStepOp κ g) f
  rw [stationaryInner_sub_left, stationaryInner_sub_left, stationaryInner_comm π f g,
    hrev.stationaryInner_markovStepOp, stationaryInner_comm π f (markovStepOp κ g)]

private lemma edgeFlow_add_compl_right (κ : Kernel S S) [IsMarkovKernel κ]
    (π : Measure S) [IsFiniteMeasure π] (A : Set S) :
    κ.edgeFlow π A A + κ.edgeFlow π A Aᶜ = π.real A := by
  rw [edgeFlow_def, edgeFlow_def, ← Finset.sum_add_distrib, measureReal_eq_sum_indicator]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [← Finset.sum_add_distrib]
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx, show (∑ y : S,
        (A.indicator (fun x ↦ A.indicator (fun y ↦ π.real {x} * (κ x).real {y}) y) x +
          A.indicator (fun x ↦ Aᶜ.indicator (fun y ↦ π.real {x} * (κ x).real {y}) y) x)) =
        ∑ y : S, π.real {x} * (κ x).real {y} from
        Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y ∈ A <;> simp [hx, hy],
      ← Finset.mul_sum, MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, probReal_univ,
      mul_one]
  · rw [Set.indicator_of_notMem hx]; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hx]

private lemma Invariant.edgeFlow_add_compl_left {κ : Kernel S S} [IsFiniteKernel κ]
    {π : Measure S} [IsFiniteMeasure π] (hπ : κ.Invariant π) (A : Set S) :
    κ.edgeFlow π A A + κ.edgeFlow π Aᶜ A = π.real A := by
  have h1 : κ.edgeFlow π A A = ∑ y : S, ∑ x : S,
      A.indicator (fun x ↦ A.indicator (fun z ↦ π.real {x} * (κ x).real {z}) y) x := by
    rw [edgeFlow_def]; exact Finset.sum_comm
  have h2 : κ.edgeFlow π Aᶜ A = ∑ y : S, ∑ x : S,
      Aᶜ.indicator (fun x ↦ A.indicator (fun z ↦ π.real {x} * (κ x).real {z}) y) x := by
    rw [edgeFlow_def]; exact Finset.sum_comm
  rw [h1, h2, ← Finset.sum_add_distrib, measureReal_eq_sum_indicator]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [← Finset.sum_add_distrib]
  by_cases hy : y ∈ A
  · rw [Set.indicator_of_mem hy, ← hπ.sum_measureReal_mul_apply_singleton]
    exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx, hy]
  · rw [Set.indicator_of_notMem hy]
    exact Finset.sum_eq_zero fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx, hy]

/-- Conservation of ergodic edge flow across a cut when $\pi$ is $\kappa$-invariant:
$Q_{\kappa,\pi}(A, S \setminus A) = Q_{\kappa,\pi}(S \setminus A, A)$ for every $A \subseteq S$. -/
theorem Invariant.edgeFlow_compl_eq {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsFiniteMeasure π] (hπ : κ.Invariant π) (A : Set S) :
    κ.edgeFlow π A Aᶜ = κ.edgeFlow π Aᶜ A := by
  linarith [edgeFlow_add_compl_right κ π A, hπ.edgeFlow_add_compl_left A]

/-- Dirichlet energy of an indicator $\mathbf{1}_A$ equals the cut edge flow
$Q_{\kappa,\pi}(A, S \setminus A)$ whenever $\pi$ is $\kappa$-invariant. -/
theorem Invariant.dirichletEnergy_indicator {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsFiniteMeasure π] (hπ : κ.Invariant π) (A : Set S) :
    κ.dirichletEnergy π (A.indicator 1) = κ.edgeFlow π A Aᶜ := by
  rw [hπ.dirichletEnergy_eq_half_sum_sq_sub]
  have hsum : (∑ x : S, ∑ y : S,
      π.real {x} * (κ x).real {y} * (A.indicator (1 : S → ℝ) x - A.indicator 1 y) ^ 2) =
      κ.edgeFlow π A Aᶜ + κ.edgeFlow π Aᶜ A := by
    rw [edgeFlow_def, edgeFlow_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy]
  rw [hsum, ← hπ.edgeFlow_compl_eq]; ring

/-- Dirichlet energy of an indicator $\mathbf{1}_A$ for a $\pi$-reversible Markov kernel:
$\mathcal{E}_{\kappa,\pi}(\mathbf{1}_A) = Q_{\kappa,\pi}(A, S \setminus A)$. -/
theorem IsReversible.dirichletEnergy_indicator {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsFiniteMeasure π] (hrev : κ.IsReversible π) (A : Set S) :
    κ.dirichletEnergy π (A.indicator 1) = κ.edgeFlow π A Aᶜ :=
  hrev.invariant.dirichletEnergy_indicator A

/-- Under $\kappa$-invariance of $\pi$, $\Phi_*(\kappa, \pi) \ge 0$. -/
theorem Invariant.bottleneckRatio_nonneg {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) :
    0 ≤ κ.bottleneckRatio π := by
  classical
  by_cases hne : {A : Set S | 0 < π.real A ∧ π.real A ≤ 1 / 2}.Nonempty
  · obtain ⟨A, hA, hEq⟩ := exists_mem_conductanceRatio_eq_bottleneckRatio κ π hne
    rw [← hEq, conductanceRatio_def, ← hπ.dirichletEnergy_indicator]
    exact div_nonneg (hπ.dirichletEnergy_nonneg _) hA.1.le
  · rw [bottleneckRatio_def κ π, ite_eq_right hne]; norm_num

/-- Under $\kappa$-invariance of $\pi$, $\Phi_*(\kappa, \pi) \le 1$. -/
theorem Invariant.bottleneckRatio_le_one {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) :
    κ.bottleneckRatio π ≤ 1 := by
  classical
  by_cases hne : {A : Set S | 0 < π.real A ∧ π.real A ≤ 1 / 2}.Nonempty
  · obtain ⟨A, hA, hEq⟩ := exists_mem_conductanceRatio_eq_bottleneckRatio κ π hne
    rw [← hEq, conductanceRatio_def, div_le_one hA.1, hπ.edgeFlow_compl_eq]
    linarith [hπ.edgeFlow_add_compl_left A, edgeFlow_nonneg κ π A A]
  · rw [bottleneckRatio_def κ π, ite_eq_right hne]

/-- Under $\kappa$-invariance of $\pi$, $0 \le \Phi_*(\kappa, \pi) \le 1$. -/
theorem Invariant.bottleneckRatio_mem_Icc {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) :
    0 ≤ κ.bottleneckRatio π ∧ κ.bottleneckRatio π ≤ 1 :=
  ⟨hπ.bottleneckRatio_nonneg, hπ.bottleneckRatio_le_one⟩

end SingletonBridgesAndCutIdentities

section Witnesses

/-- `TauCeti.Probability.cycleKernel 2` is reversible with respect to `uniformOn Set.univ` on
`Fin 2`. -/
theorem isReversible_cycleKernel_two :
    (TauCeti.Probability.cycleKernel 2).IsReversible (uniformOn (Set.univ : Set (Fin 2))) := by
  rw [isReversible_iff_singleton]; intro x y
  fin_cases x <;> fin_cases y <;> simp [uniformOn_univ]

/-- Every singleton in `Fin 2` has real measure $1 / 2$ under `uniformOn Set.univ`. -/
lemma uniformOn_fin_two_real_singleton (x : Fin 2) :
    (uniformOn (Set.univ : Set (Fin 2))).real {x} = 1 / 2 := by
  have h1 : ∑ z : Fin 2, (uniformOn (Set.univ : Set (Fin 2))).real {z} = 1 := by
    rw [MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  rw [Fin.sum_univ_two] at h1
  have h2 : (uniformOn (Set.univ : Set (Fin 2))).real {(0 : Fin 2)} =
      (uniformOn (Set.univ : Set (Fin 2))).real {(1 : Fin 2)} := by
    simp [Measure.real_def, uniformOn_univ]
  fin_cases x <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith

/-- Real-valued singleton transition matrix of `TauCeti.Probability.cycleKernel 2`. -/
lemma cycleKernel_two_real_singleton (x y : Fin 2) :
    (TauCeti.Probability.cycleKernel 2 x).real {y} = if x + 1 = y then 1 else 0 := by
  rw [Measure.real_def, TauCeti.Probability.cycleKernel_apply,
    Measure.dirac_apply' _ (measurableSet_singleton y)]
  by_cases h : x + 1 = y <;> simp [h]

/-- Nonemptiness of half-mass cuts on `Fin 2` under `uniformOn Set.univ`. -/
lemma nonempty_cut_uniformOn_fin_two :
    {A : Set (Fin 2) | 0 < (uniformOn (Set.univ : Set (Fin 2))).real A ∧
      (uniformOn (Set.univ : Set (Fin 2))).real A ≤ 1 / 2}.Nonempty :=
  ⟨{0}, by rw [uniformOn_fin_two_real_singleton]; norm_num,
    by rw [uniformOn_fin_two_real_singleton]⟩

private lemma cut_fin_two_eq_singleton {A : Set (Fin 2)}
    (hA₀ : 0 < (uniformOn (Set.univ : Set (Fin 2))).real A)
    (hA₁ : (uniformOn (Set.univ : Set (Fin 2))).real A ≤ 1 / 2) : A = {0} ∨ A = {1} := by
  by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases h1 : (1 : Fin 2) ∈ A
  · exfalso; have huniv : A = Set.univ := by ext z; fin_cases z <;> simp [h0, h1]
    rw [huniv, probReal_univ] at hA₁; norm_num at hA₁
  · left; ext z; fin_cases z <;> simp [h0, h1]
  · right; ext z; fin_cases z <;> simp [h0, h1]
  · exfalso; have hempty : A = ∅ := by ext z; fin_cases z <;> simp [h0, h1]
    rw [hempty, measureReal_empty] at hA₀; exact lt_irrefl 0 hA₀

/-- Non-vacuity witness on `Fin 2`: the indicator of `{0}` has Dirichlet energy $1 / 2$ under
`cycleKernel 2` and `uniformOn Set.univ`. -/
theorem dirichletEnergy_indicator_cycleKernel_two :
    (TauCeti.Probability.cycleKernel 2).dirichletEnergy
      (uniformOn (Set.univ : Set (Fin 2))) (({(0 : Fin 2)} : Set (Fin 2)).indicator 1) =
        1 / 2 := by
  rw [isReversible_cycleKernel_two.dirichletEnergy_indicator, edgeFlow_def, Fin.sum_univ_two]
  simp_rw [Fin.sum_univ_two, cycleKernel_two_real_singleton, uniformOn_fin_two_real_singleton]
  simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Set.mem_compl_iff, not_true_eq_false,
    Set.indicator_of_notMem, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, not_false_eq_true]
  rw [ite_eq_left (by decide)]; norm_num

/-- Non-vacuity witness on `Fin 2`: the deterministic $2$-cycle swap chain `cycleKernel 2` has
bottleneck conductance $\Phi_* = 1$ under `uniformOn Set.univ`. -/
theorem bottleneckRatio_cycleKernel_two :
    (TauCeti.Probability.cycleKernel 2).bottleneckRatio
      (uniformOn (Set.univ : Set (Fin 2))) = 1 := by
  apply le_antisymm isReversible_cycleKernel_two.invariant.bottleneckRatio_le_one
  obtain ⟨A, ⟨hA₀, hA₁⟩, hEq⟩ := exists_mem_conductanceRatio_eq_bottleneckRatio
    (TauCeti.Probability.cycleKernel 2) (uniformOn (Set.univ : Set (Fin 2)))
    nonempty_cut_uniformOn_fin_two
  rw [← hEq, conductanceRatio_def]
  have hsingleton : ∀ i : Fin 2, (TauCeti.Probability.cycleKernel 2).edgeFlow
      (uniformOn (Set.univ : Set (Fin 2))) {i} {i}ᶜ /
      (uniformOn (Set.univ : Set (Fin 2))).real {i} = 1 := fun i ↦ by
    rw [edgeFlow_def, Fin.sum_univ_two]; simp_rw [Fin.sum_univ_two, cycleKernel_two_real_singleton,
      uniformOn_fin_two_real_singleton]
    fin_cases i
    · simp only [Fin.zero_eta, Set.mem_singleton_iff, Set.indicator_of_mem, Set.mem_compl_iff,
        not_true_eq_false, Set.indicator_of_notMem, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
        not_false_eq_true]
      rw [ite_eq_left (by decide)]; norm_num
    · simp only [Fin.mk_one, Set.mem_singleton_iff, Set.indicator_of_mem, Set.mem_compl_iff,
        not_true_eq_false, Set.indicator_of_notMem, OfNat.ofNat_ne_one,
        not_false_eq_true, Fin.zero_eq_one_iff]
      rw [ite_eq_left (by decide)]; norm_num
  rcases cut_fin_two_eq_singleton hA₀ hA₁ with rfl | rfl
  · exact (hsingleton 0).ge
  · exact (hsingleton 1).ge

end Witnesses

end ProbabilityTheory.Kernel
