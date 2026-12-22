module

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Finite-Horizon Entropy-Regularized Discrete-Time Markov Mean Field Games

General finite-horizon, discrete-time, entropy-regularized Markov Mean Field Game (MFG) theory on
finite state spaces $S_t$ ($t \in \{0, \dots, N\}$) and state-dependent finite action spaces
$A_t(x)$ ($t \in \{0, \dots, N-1\}$, $x \in S_t$):

1. **Simplex, Negative Entropy, and KL Divergence**: `PaperLib.ProbabilityTheory.discreteSimplex`
   built on `Finset.IsSimplexWeightOn` (`PaperLib.Analysis.GibbsMeasuresAs.LogSumExp`), its
   compactness, convexity, and nonemptiness, negative Shannon entropy
   `PaperLib.ProbabilityTheory.discreteNegEntropy`, and KL divergence
   `PaperLib.ProbabilityTheory.discreteKLDivergence` via `InformationTheory.klFun`.
2. **Gibbs Softmin and Policy**: `PaperLib.ProbabilityTheory.gibbsSoftmin` and
   `PaperLib.ProbabilityTheory.gibbsPolicy` reusing `Finset.softmin` and `Finset.softmax`, the
   exact KL variational gap identity, `IsLeast` duality, zero-temperature sandwich bounds against
   `Finset.inf'`, and continuity in the cost.
3. **Flows, Kernels, and Entropic Bellman Recursion**: `PaperLib.ProbabilityTheory.DiscreteFlow`,
   `PaperLib.ProbabilityTheory.IsDiscreteFlow`, `PaperLib.ProbabilityTheory.DiscretePolicy`,
   `PaperLib.ProbabilityTheory.IsDiscretePolicy`,
   `PaperLib.ProbabilityTheory.IsMarkovTransitionKernel`,
   `PaperLib.ProbabilityTheory.markovEntropicValue`,
   `PaperLib.ProbabilityTheory.markovEntropicQValue`,
   `PaperLib.ProbabilityTheory.markovEntropicPolicy`,
   `PaperLib.ProbabilityTheory.markovPolicyTransition`,
   `PaperLib.ProbabilityTheory.markovEntropicTransition`,
   `PaperLib.ProbabilityTheory.markovForwardFlow`,
   `PaperLib.ProbabilityTheory.markovEntropicBestResponse`, and
   `PaperLib.ProbabilityTheory.totalEntropicCost`.
4. **Bellman–KL Telescoping, Existence, and Sharp Uniqueness**: exact Bellman–KL telescoping
   identity, symmetrized duality identity and anti-monotonicity inequality for separable costs,
   Brouwer fixed-point existence via `TauCeti.brouwerFixedPoint_compactConvex_continuousOn`, and
   Lasry–Lions equilibrium uniqueness without assuming `M_t(x) > 0` everywhere.
5. **Non-Vacuity and Sharpness Witnesses**: `Fin 2` witnesses for simplex, flow, Markov kernel,
   strict KL positivity, a degenerate-initial (`M₀ 1 = 0`) unique congestion equilibrium, and a
   non-monotone attraction game with two distinct equilibria.

## Main declarations

- `discreteSimplex`, `convex_discreteSimplex`, `isClosed_discreteSimplex`,
  `isCompact_discreteSimplex`, `nonempty_discreteSimplex`, `discreteNegEntropy`,
  `discreteKLDivergence`, `discreteKLDivergence_eq_sum_klFun`, `discreteKLDivergence_nonneg`,
  `discreteKLDivergence_eq_zero_iff`.
- `gibbsSoftmin`, `gibbsSoftmin_eq`, `gibbsPolicy`, `gibbsPolicy_pos`,
  `gibbsPolicy_mem_discreteSimplex`, `sum_mul_add_mul_negEntropy_sub_gibbsSoftmin`,
  `gibbsSoftmin_le_sum_mul_add_mul_negEntropy`, `sum_mul_add_mul_negEntropy_eq_gibbsSoftmin_iff`,
  `isLeast_gibbsSoftmin`, `inf'_sub_mul_log_card_le_gibbsSoftmin`, `gibbsSoftmin_le_inf'`,
  `continuous_gibbsSoftmin`, `continuous_gibbsPolicy`.
- `DiscreteFlow`, `IsDiscreteFlow`, `isCompact_isDiscreteFlow`, `convex_isDiscreteFlow`,
  `nonempty_isDiscreteFlow`, `DiscretePolicy`, `IsDiscretePolicy`, `IsMarkovTransitionKernel`.
- `markovEntropicValue`, `markovEntropicQValue`, `markovEntropicPolicy`, `markovPolicyTransition`,
  `markovEntropicTransition`, `markovForwardFlow`, `markovEntropicBestResponse`,
  `totalEntropicCost`, `isDiscreteFlow_markovForwardFlow`,
  `isDiscreteFlow_markovEntropicBestResponse`.
- `markovEntropic_cost_diff_eq_kl`, `totalEntropicCost_markovEntropicPolicy`,
  `markovEntropicValue_le_totalEntropicCost`, `totalEntropicCost_sub_of_separable`,
  `markovEntropic_symmetrized_kl_eq_zero`, `markovEntropic_symmetrized_coupling_le_zero`.
- `continuousOn_markovEntropicValue`, `continuousOn_markovEntropicQValue`,
  `continuousOn_markovEntropicPolicy`, `continuousOn_markovEntropicBestResponse`,
  `exists_isDiscreteFlow_markovEntropicBestResponse_eq`, `exists_markovEntropicEquilibrium`,
  `markovEntropicBestResponse_eq_of_lasryLions`,
  `existsUnique_markovEntropicEquilibrium_of_lasryLions`.
- `exists_discreteKLDivergence_pos_fin2`, `existsUnique_fin2_congestion_equilibrium`,
  `exists_distinct_fin2_attraction_equilibria`.

## References

- J.-M. Lasry and P.-L. Lions, *Mean field games*, Japanese Journal of Mathematics **2** (2007),
  no. 1, 229–260.
- D. A. Gomes, J. Mohr, and R. R. Souza, *Discrete time, finite state space mean field games*,
  Journal de Mathématiques Pures et Appliquées **93** (2010), no. 3, 308–328 (2009).
- R. Carmona and F. Delarue, *Probabilistic Theory of Mean Field Games with Applications I–II*,
  Probability Theory and Stochastic Modelling **83–84**, Springer, 2018.
- B. Anahtarci, C. D. Kariksiz, and N. Saldi, *Q-learning in regularized mean-field games*,
  Dynamic Games and Applications **13** (2023), 89–117 (2022).
-/

public section

namespace PaperLib.ProbabilityTheory

/-! ### Finite Probability Simplex, Negative Entropy, and KL Divergence -/

/-- The finite probability simplex `{p : α → ℝ | Finset.univ.IsSimplexWeightOn p}` of
nonnegative real weight vectors summing to `1`. -/
def discreteSimplex (α : Type*) [Fintype α] : Set (α → ℝ) :=
  {p | (Finset.univ : Finset α).IsSimplexWeightOn p}

lemma discreteSimplex_def (α : Type*) [Fintype α] :
    discreteSimplex α = {p | (Finset.univ : Finset α).IsSimplexWeightOn p} := by rfl

section SimplexEntropy

variable {α : Type*} [Fintype α]

lemma mem_discreteSimplex_iff_isSimplexWeightOn {p : α → ℝ} :
    p ∈ discreteSimplex α ↔ (Finset.univ : Finset α).IsSimplexWeightOn p := Iff.rfl

@[grind =]
lemma mem_discreteSimplex_iff {p : α → ℝ} :
    p ∈ discreteSimplex α ↔ (∀ a : α, 0 ≤ p a) ∧ ∑ a : α, p a = 1 := by
  simp [discreteSimplex, Finset.isSimplexWeightOn_iff]

/-- Every coordinate of `p ∈ discreteSimplex α` lies in `[0, 1]`. -/
theorem mem_Icc_of_mem_discreteSimplex {p : α → ℝ} (hp : p ∈ discreteSimplex α) (a : α) :
    p a ∈ Set.Icc (0 : ℝ) 1 := by
  rw [mem_discreteSimplex_iff] at hp
  exact ⟨hp.1 a, hp.2 ▸ Finset.single_le_sum (fun b _ ↦ hp.1 b) (Finset.mem_univ a)⟩

/-- `discreteSimplex α` is a subset of the unit cube `Set.Icc 0 1` in `α → ℝ`. -/
theorem discreteSimplex_subset_Icc : discreteSimplex α ⊆ Set.Icc (0 : α → ℝ) (fun _ ↦ 1) :=
  fun _ hp ↦ ⟨fun a ↦ (mem_Icc_of_mem_discreteSimplex hp a).1,
    fun a ↦ (mem_Icc_of_mem_discreteSimplex hp a).2⟩

/-- `discreteSimplex α` is convex in `α → ℝ`. -/
theorem convex_discreteSimplex : Convex ℝ (discreteSimplex α) := by
  intro p hp q hq u v hu hv huv
  rw [mem_discreteSimplex_iff] at hp hq ⊢
  refine ⟨fun a ↦ add_nonneg (mul_nonneg hu (hp.1 a)) (mul_nonneg hv (hq.1 a)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hp.2, hq.2, mul_one, huv]

/-- `discreteSimplex α` is closed in `α → ℝ`. -/
theorem isClosed_discreteSimplex : IsClosed (discreteSimplex α) := by
  have heq : discreteSimplex α =
      (⋂ a : α, {p : α → ℝ | 0 ≤ p a}) ∩ {p : α → ℝ | ∑ a : α, p a = 1} := by
    ext p; simp [mem_discreteSimplex_iff]
  rw [heq]
  exact IsClosed.inter
    (isClosed_iInter fun a ↦ isClosed_le continuous_const (continuous_apply a))
    (isClosed_eq (continuous_finsetSum Finset.univ fun a _ ↦ continuous_apply a) continuous_const)

/-- `discreteSimplex α` is compact in `α → ℝ`. -/
theorem isCompact_discreteSimplex : IsCompact (discreteSimplex α) :=
  IsCompact.of_isClosed_subset isCompact_Icc isClosed_discreteSimplex discreteSimplex_subset_Icc

/-- On any nonempty finite type `α`, the uniform distribution belongs to `discreteSimplex α`. -/
theorem uniform_mem_discreteSimplex [Nonempty α] :
    (fun _ : α ↦ (Fintype.card α : ℝ)⁻¹) ∈ discreteSimplex α := by
  rw [mem_discreteSimplex_iff]
  refine ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- `discreteSimplex α` is nonempty whenever `α` is nonempty. -/
theorem nonempty_discreteSimplex [Nonempty α] : (discreteSimplex α).Nonempty :=
  ⟨_, uniform_mem_discreteSimplex⟩

/-- Negative Shannon entropy $\sum_{a \in \alpha} p(a) \log p(a)$ on a finite type `α`, using the
standard convention `0 * Real.log 0 = 0`. -/
noncomputable def discreteNegEntropy (p : α → ℝ) : ℝ := ∑ a : α, p a * Real.log (p a)

lemma discreteNegEntropy_def (p : α → ℝ) :
    discreteNegEntropy p = ∑ a : α, p a * Real.log (p a) := by rfl

/-- For every `p ∈ discreteSimplex α`, negative Shannon entropy is nonpositive. -/
theorem discreteNegEntropy_nonpos {p : α → ℝ} (hp : p ∈ discreteSimplex α) :
    discreteNegEntropy p ≤ 0 :=
  Finset.sum_nonpos fun a _ ↦ by
    have hmem := mem_Icc_of_mem_discreteSimplex hp a
    by_cases h0 : p a = 0
    · simp [h0]
    · exact mul_nonpos_of_nonneg_of_nonpos hmem.1 (Real.log_nonpos hmem.1 hmem.2)

/-- `discreteNegEntropy` is continuous on `α → ℝ`. -/
theorem continuous_discreteNegEntropy : Continuous (discreteNegEntropy (α := α)) :=
  continuous_finsetSum Finset.univ fun a _ ↦ Real.continuous_mul_log.comp (continuous_apply a)

/-- Discrete Kullback–Leibler divergence $\sum_{a \in \alpha} p(a) \log(p(a) / q(a))$ on a finite
type `α`, using `0 * Real.log 0 = 0`. When `q a = 0` and `p a ≠ 0`, Lean's totalized
`Real.log (p a / 0) = 0`; domain-valid theorems explicitly guard with `∀ a, 0 < q a`. -/
noncomputable def discreteKLDivergence (p q : α → ℝ) : ℝ := ∑ a : α, p a * Real.log (p a / q a)

lemma discreteKLDivergence_def (p q : α → ℝ) :
    discreteKLDivergence p q = ∑ a : α, p a * Real.log (p a / q a) := by rfl

/-- The KL divergence of any vector with itself is `0`. -/
@[simp, grind =]
theorem discreteKLDivergence_self (p : α → ℝ) : discreteKLDivergence p p = 0 :=
  Finset.sum_eq_zero fun a _ ↦ by
    by_cases h0 : p a = 0 <;> simp [h0, div_self]

/-- Log-difference expansion of `discreteKLDivergence` when `q` is nowhere zero. -/
theorem discreteKLDivergence_eq_negEntropy_sub {p q : α → ℝ} (hq : ∀ a : α, q a ≠ 0) :
    discreteKLDivergence p q = discreteNegEntropy p - ∑ a : α, p a * Real.log (q a) := by
  rw [discreteKLDivergence_def, discreteNegEntropy_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hp0 : p a = 0
  · simp [hp0]
  · rw [Real.log_div hp0 (hq a), mul_sub]

/-- Bridge between `discreteKLDivergence` and `InformationTheory.klFun`: whenever
`∑ a, p a = ∑ a, q a` and `q` is nowhere zero,
`discreteKLDivergence p q = ∑ a, q a * klFun (p a / q a)`. -/
theorem discreteKLDivergence_eq_sum_klFun {p q : α → ℝ} (hsum : ∑ a : α, p a = ∑ a : α, q a)
    (hq : ∀ a : α, q a ≠ 0) :
    discreteKLDivergence p q = ∑ a : α, q a * InformationTheory.klFun (p a / q a) := by
  have hterm (a : α) :
      q a * InformationTheory.klFun (p a / q a) = p a * Real.log (p a / q a) + q a - p a := by
    rw [InformationTheory.klFun_apply]
    have hmul : q a * (p a / q a) = p a := mul_div_cancel₀ (p a) (hq a)
    calc q a * (p a / q a * Real.log (p a / q a) + 1 - p a / q a)
        = q a * (p a / q a) * Real.log (p a / q a) + q a - q a * (p a / q a) := by ring
      _ = p a * Real.log (p a / q a) + q a - p a := by rw [hmul]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum]
  rw [discreteKLDivergence_def]; ring

/-- Gibbs' inequality: for `p, q ∈ discreteSimplex α` with `∀ a, 0 < q a`,
`0 ≤ discreteKLDivergence p q`. -/
theorem discreteKLDivergence_nonneg {p q : α → ℝ} (hp : p ∈ discreteSimplex α)
    (hq : q ∈ discreteSimplex α) (hq_pos : ∀ a : α, 0 < q a) : 0 ≤ discreteKLDivergence p q := by
  rw [mem_discreteSimplex_iff] at hp hq
  rw [discreteKLDivergence_eq_sum_klFun (hp.2.trans hq.2.symm) (fun a ↦ (hq_pos a).ne')]
  exact Finset.sum_nonneg fun a _ ↦
    mul_nonneg (hq_pos a).le (InformationTheory.klFun_nonneg (div_nonneg (hp.1 a) (hq_pos a).le))

/-- Zero characterization of `discreteKLDivergence`: for `p, q ∈ discreteSimplex α` with
`∀ a, 0 < q a`, `discreteKLDivergence p q = 0 ↔ p = q`. -/
theorem discreteKLDivergence_eq_zero_iff {p q : α → ℝ} (hp : p ∈ discreteSimplex α)
    (hq : q ∈ discreteSimplex α) (hq_pos : ∀ a : α, 0 < q a) :
    discreteKLDivergence p q = 0 ↔ p = q := by
  rw [mem_discreteSimplex_iff] at hp hq
  rw [discreteKLDivergence_eq_sum_klFun (hp.2.trans hq.2.symm) (fun a ↦ (hq_pos a).ne'),
    Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ mul_nonneg (hq_pos a).le
      (InformationTheory.klFun_nonneg (div_nonneg (hp.1 a) (hq_pos a).le)))]
  refine ⟨fun h ↦ funext fun a ↦ ?_,
    by rintro rfl a _; simp [(hq_pos a).ne', InformationTheory.klFun_one]⟩
  have ha := h a (Finset.mem_univ a)
  rw [mul_eq_zero, or_iff_right (hq_pos a).ne',
    InformationTheory.klFun_eq_zero_iff (div_nonneg (hp.1 a) (hq_pos a).le),
    div_eq_one_iff_eq (hq_pos a).ne'] at ha
  exact ha

/-! ### Temperature-Scaled Gibbs Softmin and Policy -/

/-- Temperature-`ε` Gibbs softmin functional on `α`, reusing `Finset.softmin` at `ε⁻¹`.
At `ε = 0`, Lean's totalized division yields `0`; duality and sandwich bounds guard `0 < ε`. -/
noncomputable def gibbsSoftmin (ε : ℝ) (c : α → ℝ) : ℝ := (Finset.univ : Finset α).softmin ε⁻¹ c

lemma gibbsSoftmin_def (ε : ℝ) (c : α → ℝ) :
    gibbsSoftmin ε c = (Finset.univ : Finset α).softmin ε⁻¹ c := by rfl

/-- Explicit log-sum-exp formula: `gibbsSoftmin ε c = -ε * Real.log (∑ a, Real.exp (-c a / ε))`. -/
theorem gibbsSoftmin_eq (ε : ℝ) (c : α → ℝ) :
    gibbsSoftmin ε c = -ε * Real.log (∑ a : α, Real.exp (-c a / ε)) := by
  have hfun : (fun a : α ↦ -(ε⁻¹ * c a)) = fun a : α ↦ -c a / ε := by ext a; ring
  rw [gibbsSoftmin_def, Finset.softmin_def, hfun, Finset.logSumExp_def, div_inv_eq_mul]; ring

@[simp, grind =]
lemma gibbsSoftmin_zero (c : α → ℝ) : gibbsSoftmin 0 c = 0 := by simp [gibbsSoftmin_eq]

/-- Temperature-`ε` Gibbs–Boltzmann optimal policy reusing `Finset.softmax`. At `ε = 0`,
`-c a' / 0 = 0`, so `gibbsPolicy 0 c` evaluates to the uniform distribution on nonempty `α`. -/
noncomputable def gibbsPolicy (ε : ℝ) (c : α → ℝ) (a : α) : ℝ :=
  (Finset.univ : Finset α).softmax (fun a' ↦ -c a' / ε) a

lemma gibbsPolicy_def (ε : ℝ) (c : α → ℝ) :
    gibbsPolicy ε c = (Finset.univ : Finset α).softmax (fun a' ↦ -c a' / ε) := by rfl

lemma gibbsPolicy_apply (ε : ℝ) (c : α → ℝ) (a : α) :
    gibbsPolicy ε c a = Real.exp (-c a / ε) / ∑ a' : α, Real.exp (-c a' / ε) := by rfl

lemma gibbsPolicy_eq_softmax_neg_inv_mul (ε : ℝ) (c : α → ℝ) :
    gibbsPolicy ε c = (Finset.univ : Finset α).softmax (fun a' ↦ -(ε⁻¹ * c a')) := by
  have hfun : (fun a' : α ↦ -c a' / ε) = fun a' : α ↦ -(ε⁻¹ * c a') := by ext a'; ring
  rw [gibbsPolicy_def, hfun]

/-- `gibbsPolicy` entries are nonnegative. -/
theorem gibbsPolicy_nonneg (ε : ℝ) (c : α → ℝ) (a : α) : 0 ≤ gibbsPolicy ε c a :=
  Finset.softmax_nonneg Finset.univ _ a

/-- On a nonempty finite type `α`, every entry of `gibbsPolicy ε c` is strictly positive. -/
theorem gibbsPolicy_pos [Nonempty α] (ε : ℝ) (c : α → ℝ) (a : α) : 0 < gibbsPolicy ε c a :=
  Finset.softmax_pos Finset.univ_nonempty _ a

/-- On a nonempty finite type `α`, `gibbsPolicy ε c` sums to `1`. -/
@[simp, grind =]
theorem sum_gibbsPolicy [Nonempty α] (ε : ℝ) (c : α → ℝ) : ∑ a : α, gibbsPolicy ε c a = 1 :=
  Finset.sum_softmax Finset.univ_nonempty _

/-- On a nonempty finite type `α`, `gibbsPolicy ε c` belongs to `discreteSimplex α`. -/
theorem gibbsPolicy_mem_discreteSimplex [Nonempty α] (ε : ℝ) (c : α → ℝ) :
    gibbsPolicy ε c ∈ discreteSimplex α :=
  Finset.isSimplexWeightOn_softmax Finset.univ_nonempty _

/-- Additive shift invariance of `gibbsSoftmin` for `ε ≠ 0` on nonempty `α`. -/
theorem gibbsSoftmin_add_const [Nonempty α] {ε : ℝ} (hε : ε ≠ 0) (c : α → ℝ) (d : ℝ) :
    gibbsSoftmin ε (fun a ↦ c a + d) = gibbsSoftmin ε c + d :=
  Finset.softmin_add_const Finset.univ_nonempty (inv_ne_zero hε) c d

/-- Additive shift invariance of `gibbsPolicy`. -/
@[simp]
theorem gibbsPolicy_add_const (ε : ℝ) (c : α → ℝ) (d : ℝ) :
    gibbsPolicy ε (fun a ↦ c a + d) = gibbsPolicy ε c := by
  have hfun : (fun a' : α ↦ -(c a' + d) / ε) = fun a' : α ↦ -c a' / ε + (-d / ε) := by
    ext a'; ring
  rw [gibbsPolicy_def, gibbsPolicy_def, hfun, Finset.softmax_add_const]

/-- On a nonempty finite type `α`, the Gibbs policy of a constant cost is uniform. -/
theorem gibbsPolicy_const [Nonempty α] (ε : ℝ) (d : ℝ) (a : α) :
    gibbsPolicy ε (fun _ ↦ d) a = (Fintype.card α : ℝ)⁻¹ := by
  rw [gibbsPolicy_def]
  simpa only [Finset.card_univ] using
    Finset.softmax_const (Finset.univ_nonempty (α := α)) (-d / ε) a

/-- Exact KL variational gap identity: for any `p ∈ discreteSimplex α` and `ε ≠ 0`,
`∑ a, p a * c a + ε * discreteNegEntropy p - gibbsSoftmin ε c` equals
`ε * discreteKLDivergence p (gibbsPolicy ε c)`. -/
theorem sum_mul_add_mul_negEntropy_sub_gibbsSoftmin {p : α → ℝ} (hp : p ∈ discreteSimplex α)
    {ε : ℝ} (hε : ε ≠ 0) (c : α → ℝ) :
    ∑ a : α, p a * c a + ε * discreteNegEntropy p - gibbsSoftmin ε c =
      ε * discreteKLDivergence p (gibbsPolicy ε c) := by
  have : Nonempty α := Finset.univ_nonempty_iff.mp hp.nonempty
  have hkl := Finset.logSumExp_sub_sum_mul_sub_entropy_eq_sum_klFun hp (fun a ↦ -c a / ε)
  have hkl_eq := discreteKLDivergence_eq_sum_klFun
    ((mem_discreteSimplex_iff.mp hp).2.trans (sum_gibbsPolicy ε c).symm)
    (fun a ↦ (gibbsPolicy_pos ε c a).ne')
  rw [hkl_eq, gibbsPolicy_def, ← hkl, gibbsSoftmin_eq, ← Finset.logSumExp_def]
  have hsum_div : ∑ a : α, p a * (-c a / ε) = -(∑ a : α, p a * c a) / ε := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_div, discreteNegEntropy_def]; field_simp [hε]; ring

/-- Gibbs variational lower bound: for `p ∈ discreteSimplex α` and `0 < ε`,
`gibbsSoftmin ε c ≤ ∑ a, p a * c a + ε * discreteNegEntropy p`. -/
theorem gibbsSoftmin_le_sum_mul_add_mul_negEntropy {p : α → ℝ} (hp : p ∈ discreteSimplex α)
    {ε : ℝ} (hε : 0 < ε) (c : α → ℝ) :
    gibbsSoftmin ε c ≤ ∑ a : α, p a * c a + ε * discreteNegEntropy p := by
  simpa only [gibbsSoftmin_def, discreteNegEntropy_def, inv_inv] using
    Finset.softmin_le_sum_mul_add_inv_mul_sum_mul_log hp (inv_pos.mpr hε) c

/-- Equality in the Gibbs variational bound holds for `p ∈ discreteSimplex α` at `0 < ε` if and
only if `p = gibbsPolicy ε c`. -/
theorem sum_mul_add_mul_negEntropy_eq_gibbsSoftmin_iff {p : α → ℝ} (hp : p ∈ discreteSimplex α)
    {ε : ℝ} (hε : 0 < ε) (c : α → ℝ) :
    ∑ a : α, p a * c a + ε * discreteNegEntropy p = gibbsSoftmin ε c ↔ p = gibbsPolicy ε c := by
  have hiff := Finset.sum_mul_add_inv_mul_sum_mul_log_eq_softmin_iff hp (inv_pos.mpr hε) c
  simp only [inv_inv] at hiff
  rw [discreteNegEntropy_def, gibbsSoftmin_def, hiff, gibbsPolicy_eq_softmax_neg_inv_mul]
  exact ⟨fun h ↦ funext fun a ↦ h a (Finset.mem_univ a), by rintro rfl a _; rfl⟩

/-- Evaluating the regularized objective at `gibbsPolicy ε c` attains `gibbsSoftmin ε c`. -/
theorem sum_gibbsPolicy_mul_add_mul_negEntropy [Nonempty α] {ε : ℝ} (hε : 0 < ε) (c : α → ℝ) :
    ∑ a : α, gibbsPolicy ε c a * c a + ε * discreteNegEntropy (gibbsPolicy ε c) =
      gibbsSoftmin ε c :=
  (sum_mul_add_mul_negEntropy_eq_gibbsSoftmin_iff (gibbsPolicy_mem_discreteSimplex ε c) hε c).mpr
    rfl

/-- Variational `IsLeast` characterization of `gibbsSoftmin ε c` over `discreteSimplex α`. -/
theorem isLeast_gibbsSoftmin [Nonempty α] {ε : ℝ} (hε : 0 < ε) (c : α → ℝ) :
    IsLeast
      ((fun p : α → ℝ ↦ ∑ a : α, p a * c a + ε * discreteNegEntropy p) '' discreteSimplex α)
      (gibbsSoftmin ε c) := by
  simpa only [gibbsSoftmin_def, discreteNegEntropy_def, discreteSimplex_def, inv_inv] using
    Finset.isLeast_sum_mul_add_inv_mul_entropy (Finset.univ_nonempty (α := α))
      (inv_pos.mpr hε) c

/-- Zero-temperature lower sandwich bound against `Finset.univ.inf'`. -/
theorem inf'_sub_mul_log_card_le_gibbsSoftmin [Nonempty α] {ε : ℝ} (hε : 0 < ε) (c : α → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty c - ε * Real.log (Fintype.card α) ≤ gibbsSoftmin ε c := by
  have h := Finset.inf'_sub_log_card_div_le_softmin (Finset.univ_nonempty (α := α))
    (inv_pos.mpr hε) c
  rwa [Finset.card_univ, div_inv_eq_mul, mul_comm] at h

/-- Zero-temperature upper sandwich bound: `gibbsSoftmin ε c ≤ Finset.univ.inf' _ c`. -/
theorem gibbsSoftmin_le_inf' [Nonempty α] {ε : ℝ} (hε : 0 < ε) (c : α → ℝ) :
    gibbsSoftmin ε c ≤ Finset.univ.inf' Finset.univ_nonempty c :=
  Finset.softmin_le_inf' (Finset.univ_nonempty (α := α)) (inv_pos.mpr hε) c

/-- `gibbsSoftmin ε` is continuous in the cost vector `c : α → ℝ` when `α` is nonempty. -/
theorem continuous_gibbsSoftmin [Nonempty α] (ε : ℝ) : Continuous (gibbsSoftmin (α := α) ε) := by
  have hsum : Continuous (fun c : α → ℝ ↦ ∑ a : α, Real.exp (-c a / ε)) :=
    continuous_finsetSum Finset.univ fun a _ ↦ by fun_prop
  rw [show gibbsSoftmin (α := α) ε = fun c ↦ -ε * Real.log (∑ a : α, Real.exp (-c a / ε)) from
    funext (gibbsSoftmin_eq ε)]
  exact continuous_const.mul (Continuous.log hsum fun c ↦
    (Finset.sum_exp_pos Finset.univ (Finset.univ_nonempty (α := α)) fun a ↦ -c a / ε).ne')

/-- Pointwise continuity of `c ↦ gibbsPolicy ε c a` on nonempty `α`. -/
theorem continuous_gibbsPolicy_apply [Nonempty α] (ε : ℝ) (a : α) :
    Continuous (fun c : α → ℝ ↦ gibbsPolicy ε c a) :=
  (show Continuous (fun c : α → ℝ ↦ Real.exp (-c a / ε)) by fun_prop).div
    (continuous_finsetSum Finset.univ fun _ _ ↦ by fun_prop) fun c ↦
      (Finset.sum_exp_pos Finset.univ (Finset.univ_nonempty (α := α)) fun a' ↦ -c a' / ε).ne'

/-- Continuity of `gibbsPolicy ε : (α → ℝ) → (α → ℝ)` on nonempty `α`. -/
theorem continuous_gibbsPolicy [Nonempty α] (ε : ℝ) : Continuous (gibbsPolicy (α := α) ε) :=
  continuous_pi fun a ↦ continuous_gibbsPolicy_apply ε a

end SimplexEntropy

/-! ### Discrete Marginal Flows, Policies, and Controlled Markov Kernels -/

/-- The ambient vector space of discrete-time marginal flows `(t : Fin (N + 1)) → S t → ℝ`. -/
abbrev DiscreteFlow {N : ℕ} (S : Fin (N + 1) → Type*) : Type _ :=
  (t : Fin (N + 1)) → S t → ℝ

/-- A randomized Markov policy choosing action weights `π t x : A t x → ℝ` at each time `t` and
state `x : S t.castSucc`. -/
abbrev DiscretePolicy {N : ℕ} {S : Fin (N + 1) → Type*}
    (A : (t : Fin N) → S t.castSucc → Type*) : Type _ :=
  (t : Fin N) → (x : S t.castSucc) → A t x → ℝ

section Flows

variable {N : ℕ} {S : Fin (N + 1) → Type*} [∀ t, Fintype (S t)]

/-- A discrete marginal flow `M : DiscreteFlow S` is admissible if each time-slice `M t` lies in
`discreteSimplex (S t)`. -/
def IsDiscreteFlow (M : DiscreteFlow S) : Prop := ∀ t : Fin (N + 1), M t ∈ discreteSimplex (S t)

lemma isDiscreteFlow_def (M : DiscreteFlow S) :
    IsDiscreteFlow M = ∀ t : Fin (N + 1), M t ∈ discreteSimplex (S t) := by rfl

@[grind =]
lemma isDiscreteFlow_iff {M : DiscreteFlow S} :
    IsDiscreteFlow M ↔ ∀ t : Fin (N + 1), M t ∈ discreteSimplex (S t) := Iff.rfl

/-- Coordinate nonnegativity of an admissible discrete flow. -/
theorem IsDiscreteFlow.nonneg {M : DiscreteFlow S} (hM : IsDiscreteFlow M) (t : Fin (N + 1))
    (x : S t) : 0 ≤ M t x := (mem_discreteSimplex_iff.mp (hM t)).1 x

/-- Coordinate normalization of an admissible discrete flow. -/
theorem IsDiscreteFlow.sum_eq_one {M : DiscreteFlow S} (hM : IsDiscreteFlow M) (t : Fin (N + 1)) :
    ∑ x : S t, M t x = 1 := (mem_discreteSimplex_iff.mp (hM t)).2

variable (S) in
lemma isDiscreteFlow_set_eq_univ_pi :
    {M : DiscreteFlow S | IsDiscreteFlow M} = Set.univ.pi fun t ↦ discreteSimplex (S t) := by
  ext M; simp [IsDiscreteFlow]

variable (S) in
/-- The set `{M : DiscreteFlow S | IsDiscreteFlow M}` of admissible flows is compact. -/
theorem isCompact_isDiscreteFlow : IsCompact {M : DiscreteFlow S | IsDiscreteFlow M} := by
  rw [isDiscreteFlow_set_eq_univ_pi]; exact isCompact_univ_pi fun _ ↦ isCompact_discreteSimplex

variable (S) in
/-- The set `{M : DiscreteFlow S | IsDiscreteFlow M}` of admissible flows is convex. -/
theorem convex_isDiscreteFlow : Convex ℝ {M : DiscreteFlow S | IsDiscreteFlow M} := by
  rw [isDiscreteFlow_set_eq_univ_pi]; exact convex_pi fun _ _ ↦ convex_discreteSimplex

variable (S) in
/-- `{M : DiscreteFlow S | IsDiscreteFlow M}` is nonempty when every `S t` is nonempty. -/
theorem nonempty_isDiscreteFlow [∀ t, Nonempty (S t)] :
    {M : DiscreteFlow S | IsDiscreteFlow M}.Nonempty :=
  ⟨fun _ _ ↦ (Fintype.card _ : ℝ)⁻¹, fun _ ↦ uniform_mem_discreteSimplex⟩

/-- A controlled Markov transition kernel `P t x a y` gives a probability distribution over
`S t.succ` for every time `t : Fin N`, state `x : S t.castSucc`, and action `a : A t x`. -/
def IsMarkovTransitionKernel {A : (t : Fin N) → S t.castSucc → Type*}
    (P : (t : Fin N) → (x : S t.castSucc) → A t x → S t.succ → ℝ) : Prop :=
  (∀ t x a y, 0 ≤ P t x a y) ∧ (∀ t x a, ∑ y : S t.succ, P t x a y = 1)

lemma isMarkovTransitionKernel_def {A : (t : Fin N) → S t.castSucc → Type*}
    (P : (t : Fin N) → (x : S t.castSucc) → A t x → S t.succ → ℝ) :
    IsMarkovTransitionKernel P =
      ((∀ t x a y, 0 ≤ P t x a y) ∧ (∀ t x a, ∑ y : S t.succ, P t x a y = 1)) := by rfl

@[grind =]
lemma isMarkovTransitionKernel_iff {A : (t : Fin N) → S t.castSucc → Type*}
    {P : (t : Fin N) → (x : S t.castSucc) → A t x → S t.succ → ℝ} :
    IsMarkovTransitionKernel P ↔
      (∀ t x a y, 0 ≤ P t x a y) ∧ (∀ t x a, ∑ y : S t.succ, P t x a y = 1) := Iff.rfl

lemma isMarkovTransitionKernel_iff_mem_discreteSimplex {A : (t : Fin N) → S t.castSucc → Type*}
    {P : (t : Fin N) → (x : S t.castSucc) → A t x → S t.succ → ℝ} :
    IsMarkovTransitionKernel P ↔ ∀ t x a, P t x a ∈ discreteSimplex (S t.succ) := by
  simp only [isMarkovTransitionKernel_iff, mem_discreteSimplex_iff]
  exact ⟨fun ⟨h0, h1⟩ t x a ↦ ⟨h0 t x a, h1 t x a⟩,
    fun h ↦ ⟨fun t x a y ↦ (h t x a).1 y, fun t x a ↦ (h t x a).2⟩⟩

end Flows

section Policies

variable {N : ℕ} {S : Fin (N + 1) → Type*} {A : (t : Fin N) → S t.castSucc → Type*}
  [∀ t x, Fintype (A t x)]

/-- Admissibility of a randomized policy: each `π t x` lies in `discreteSimplex (A t x)`. -/
def IsDiscretePolicy (π : DiscretePolicy A) : Prop :=
  ∀ (t : Fin N) (x : S t.castSucc), π t x ∈ discreteSimplex (A t x)

lemma isDiscretePolicy_def (π : DiscretePolicy A) :
    IsDiscretePolicy π =
      ∀ (t : Fin N) (x : S t.castSucc), π t x ∈ discreteSimplex (A t x) := by rfl

@[grind =]
lemma isDiscretePolicy_iff {π : DiscretePolicy A} :
    IsDiscretePolicy π ↔ ∀ (t : Fin N) (x : S t.castSucc), π t x ∈ discreteSimplex (A t x) :=
  Iff.rfl

/-- Induced state-to-state transition probability `T_t(x, y) = ∑ a, π t x a * P t x a y`. -/
def markovPolicyTransition (P : (t : Fin N) → (x : S t.castSucc) → A t x → S t.succ → ℝ)
    (π : DiscretePolicy A) (t : Fin N) (x : S t.castSucc) (y : S t.succ) : ℝ :=
  ∑ a : A t x, π t x a * P t x a y

lemma markovPolicyTransition_def (P : (t : Fin N) → (x : S t.castSucc) → A t x → S t.succ → ℝ)
    (π : DiscretePolicy A) (t : Fin N) (x : S t.castSucc) (y : S t.succ) :
    markovPolicyTransition P π t x y = ∑ a : A t x, π t x a * P t x a y := by rfl

end Policies

/-! ### Entropic Markov Bellman Recursion and Forward Flow -/

section EntropicBellman

variable {N : ℕ} {S : Fin (N + 1) → Type*} {A : (t : Fin N) → S t.castSucc → Type*}
  [∀ t, Fintype (S t)] [∀ t x, Fintype (A t x)]

/-- For an admissible policy `π` and Markov kernel `P`, each row of `markovPolicyTransition` lies
in `discreteSimplex (S t.succ)`. -/
theorem markovPolicyTransition_mem_discreteSimplex
    {P : (t : Fin N) → (x : S t.castSucc) → A t x → S t.succ → ℝ}
    (hP : IsMarkovTransitionKernel P) {π : DiscretePolicy A} (hπ : IsDiscretePolicy π)
    (t : Fin N) (x : S t.castSucc) :
    markovPolicyTransition P π t x ∈ discreteSimplex (S t.succ) := by
  have hπx := mem_discreteSimplex_iff.mp (hπ t x)
  rw [mem_discreteSimplex_iff]
  refine ⟨fun y ↦ Finset.sum_nonneg fun a _ ↦ mul_nonneg (hπx.1 a) (hP.1 t x a y), ?_⟩
  simp only [markovPolicyTransition_def]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hP.2, mul_one]
  exact hπx.2

/-- Forward Kolmogorov propagation of a randomized policy `π` starting from `M₀`. -/
def markovForwardFlow (P : (t : Fin N) → (x : S t.castSucc) → A t x → S t.succ → ℝ)
    (M₀ : S 0 → ℝ) (π : DiscretePolicy A) : DiscreteFlow S :=
  Fin.induction (motive := fun t ↦ S t → ℝ) M₀
    (fun t mCur y ↦ ∑ x : S t.castSucc, mCur x * markovPolicyTransition P π t x y)

@[simp, grind =]
lemma markovForwardFlow_zero (P : (t : Fin N) → (x : S t.castSucc) → A t x → S t.succ → ℝ)
    (M₀ : S 0 → ℝ) (π : DiscretePolicy A) : markovForwardFlow P M₀ π 0 = M₀ :=
  Fin.induction_zero _ _

lemma markovForwardFlow_succ (P : (t : Fin N) → (x : S t.castSucc) → A t x → S t.succ → ℝ)
    (M₀ : S 0 → ℝ) (π : DiscretePolicy A) (t : Fin N) (y : S t.succ) :
    markovForwardFlow P M₀ π t.succ y =
      ∑ x : S t.castSucc,
        markovForwardFlow P M₀ π t.castSucc x * markovPolicyTransition P π t x y :=
  congrFun (Fin.induction_succ (motive := fun s ↦ S s → ℝ) M₀
    (fun s mCur z ↦ ∑ x : S s.castSucc, mCur x * markovPolicyTransition P π s x z) t) y

/-- Simplex invariance of `markovForwardFlow`. -/
theorem isDiscreteFlow_markovForwardFlow
    {P : (t : Fin N) → (x : S t.castSucc) → A t x → S t.succ → ℝ}
    (hP : IsMarkovTransitionKernel P) {M₀ : S 0 → ℝ} (hM₀ : M₀ ∈ discreteSimplex (S 0))
    {π : DiscretePolicy A} (hπ : IsDiscretePolicy π) :
    IsDiscreteFlow (markovForwardFlow P M₀ π) := by
  intro t
  induction t using Fin.induction with
  | zero => simpa only [markovForwardFlow_zero] using hM₀
  | succ s ih =>
    have hcur := mem_discreteSimplex_iff.mp ih
    have hrow (x : S s.castSucc) :=
      mem_discreteSimplex_iff.mp (markovPolicyTransition_mem_discreteSimplex hP hπ s x)
    rw [mem_discreteSimplex_iff]
    refine ⟨fun y ↦ ?_, ?_⟩
    · rw [markovForwardFlow_succ]
      exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hcur.1 x) ((hrow x).1 y)
    · simp_rw [markovForwardFlow_succ]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, fun x ↦ (hrow x).2, mul_one]
      exact hcur.2

variable (P : (t : Fin N) → (x : S t.castSucc) → A t x → S t.succ → ℝ)
  (runningCost : (t : Fin N) → (S t.castSucc → ℝ) → (x : S t.castSucc) → A t x → ℝ)
  (termCost : (S (Fin.last N) → ℝ) → S (Fin.last N) → ℝ)

/-- Backward-recursive entropy-regularized value function `V_t^M(x)` defined from `Fin.last N`
down to `0` by `V_N^M = termCost (M N)` and `V_t^M(x) = gibbsSoftmin ε (Q_t^M(x, ·))`. -/
noncomputable def markovEntropicValue (ε : ℝ) (M : DiscreteFlow S) :
    (t : Fin (N + 1)) → S t → ℝ :=
  Fin.reverseInduction (motive := fun t ↦ S t → ℝ) (termCost (M (Fin.last N)))
    (fun t vNext x ↦ gibbsSoftmin ε (fun a ↦
      runningCost t (M t.castSucc) x a + ∑ y : S t.succ, P t x a y * vNext y))

/-- One-step state-action value
`Q_t^M(x, a) = runningCost t (M t) x a + ∑ y, P t x a y * V_{t+1}^M(y)`. -/
noncomputable def markovEntropicQValue (ε : ℝ) (M : DiscreteFlow S) (t : Fin N)
    (x : S t.castSucc) (a : A t x) : ℝ :=
  runningCost t (M t.castSucc) x a +
    ∑ y : S t.succ, P t x a y * markovEntropicValue P runningCost termCost ε M t.succ y

lemma markovEntropicQValue_def (ε : ℝ) (M : DiscreteFlow S) (t : Fin N) (x : S t.castSucc)
    (a : A t x) :
    markovEntropicQValue P runningCost termCost ε M t x a =
      runningCost t (M t.castSucc) x a +
        ∑ y : S t.succ, P t x a y * markovEntropicValue P runningCost termCost ε M t.succ y := by
  rfl

@[simp, grind =]
lemma markovEntropicValue_last (ε : ℝ) (M : DiscreteFlow S) :
    markovEntropicValue P runningCost termCost ε M (Fin.last N) = termCost (M (Fin.last N)) :=
  Fin.reverseInduction_last

lemma markovEntropicValue_castSucc (ε : ℝ) (M : DiscreteFlow S) (t : Fin N) (x : S t.castSucc) :
    markovEntropicValue P runningCost termCost ε M t.castSucc x =
      gibbsSoftmin ε (markovEntropicQValue P runningCost termCost ε M t x) := by
  simp only [markovEntropicValue, Fin.reverseInduction_castSucc]; rfl

/-- Optimal Gibbs–Boltzmann randomized policy associated with `markovEntropicQValue`. -/
noncomputable def markovEntropicPolicy (ε : ℝ) (M : DiscreteFlow S) : DiscretePolicy A :=
  fun t x a ↦ gibbsPolicy ε (markovEntropicQValue P runningCost termCost ε M t x) a

lemma markovEntropicPolicy_def (ε : ℝ) (M : DiscreteFlow S) (t : Fin N) (x : S t.castSucc) :
    markovEntropicPolicy P runningCost termCost ε M t x =
      gibbsPolicy ε (markovEntropicQValue P runningCost termCost ε M t x) := by rfl

/-- Every entry of `markovEntropicPolicy` is strictly positive when action spaces are nonempty. -/
theorem markovEntropicPolicy_pos [∀ t x, Nonempty (A t x)] (ε : ℝ) (M : DiscreteFlow S)
    (t : Fin N) (x : S t.castSucc) (a : A t x) :
    0 < markovEntropicPolicy P runningCost termCost ε M t x a := gibbsPolicy_pos ε _ a

/-- `markovEntropicPolicy` is an admissible discrete policy when action spaces are nonempty. -/
theorem isDiscretePolicy_markovEntropicPolicy [∀ t x, Nonempty (A t x)] (ε : ℝ)
    (M : DiscreteFlow S) : IsDiscretePolicy (markovEntropicPolicy P runningCost termCost ε M) :=
  fun _ _ ↦ gibbsPolicy_mem_discreteSimplex ε _

/-- State transition kernel induced by the optimal Gibbs policy `markovEntropicPolicy`. -/
noncomputable def markovEntropicTransition (ε : ℝ) (M : DiscreteFlow S) (t : Fin N)
    (x : S t.castSucc) (y : S t.succ) : ℝ :=
  markovPolicyTransition P (markovEntropicPolicy P runningCost termCost ε M) t x y

lemma markovEntropicTransition_def (ε : ℝ) (M : DiscreteFlow S) (t : Fin N) (x : S t.castSucc)
    (y : S t.succ) :
    markovEntropicTransition P runningCost termCost ε M t x y =
      ∑ a : A t x, markovEntropicPolicy P runningCost termCost ε M t x a * P t x a y := by rfl

/-- Best-response operator mapping a mean-field flow `M` to the marginal flow induced by its
optimal Gibbs policy `markovEntropicPolicy`. -/
noncomputable def markovEntropicBestResponse (ε : ℝ) (M₀ : S 0 → ℝ) (M : DiscreteFlow S) :
    DiscreteFlow S := markovForwardFlow P M₀ (markovEntropicPolicy P runningCost termCost ε M)

lemma markovEntropicBestResponse_def (ε : ℝ) (M₀ : S 0 → ℝ) (M : DiscreteFlow S) :
    markovEntropicBestResponse P runningCost termCost ε M₀ M =
      markovForwardFlow P M₀ (markovEntropicPolicy P runningCost termCost ε M) := by rfl

@[simp, grind =]
lemma markovEntropicBestResponse_zero (ε : ℝ) (M₀ : S 0 → ℝ) (M : DiscreteFlow S) :
    markovEntropicBestResponse P runningCost termCost ε M₀ M 0 = M₀ :=
  markovForwardFlow_zero _ _ _

lemma markovEntropicBestResponse_succ (ε : ℝ) (M₀ : S 0 → ℝ) (M : DiscreteFlow S) (t : Fin N)
    (y : S t.succ) :
    markovEntropicBestResponse P runningCost termCost ε M₀ M t.succ y =
      ∑ x : S t.castSucc, markovEntropicBestResponse P runningCost termCost ε M₀ M t.castSucc x *
        markovEntropicTransition P runningCost termCost ε M t x y :=
  markovForwardFlow_succ _ _ _ _ _

/-- Total expected entropy-regularized cost of a flow/policy pair `(M', π')` evaluated against
a mean-field flow `M`. -/
noncomputable def totalEntropicCost (ε : ℝ) (M' : DiscreteFlow S) (π' : DiscretePolicy A)
    (M : DiscreteFlow S) : ℝ :=
  (∑ t : Fin N, ∑ x : S t.castSucc, M' t.castSucc x *
    ((∑ a : A t x, π' t x a * runningCost t (M t.castSucc) x a) +
      ε * discreteNegEntropy (π' t x))) +
    ∑ x : S (Fin.last N), M' (Fin.last N) x * termCost (M (Fin.last N)) x

lemma totalEntropicCost_def (ε : ℝ) (M' : DiscreteFlow S) (π' : DiscretePolicy A)
    (M : DiscreteFlow S) :
    totalEntropicCost runningCost termCost ε M' π' M =
      (∑ t : Fin N, ∑ x : S t.castSucc, M' t.castSucc x *
        ((∑ a : A t x, π' t x a * runningCost t (M t.castSucc) x a) +
          ε * discreteNegEntropy (π' t x))) +
        ∑ x : S (Fin.last N), M' (Fin.last N) x * termCost (M (Fin.last N)) x := by rfl

/-! ### Bellman–KL Telescoping Identity and Continuity -/

private lemma sum_fin_succ_sub_castSucc (Φ : Fin (N + 1) → ℝ) :
    ∑ t : Fin N, (Φ t.succ - Φ t.castSucc) = Φ (Fin.last N) - Φ 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hrew : ∑ i : Fin n, (Φ i.castSucc.succ - Φ i.castSucc.castSucc) =
        ∑ i : Fin n, (Φ i.succ.castSucc - Φ i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
    rw [hrew, ih (fun i ↦ Φ i.castSucc), Fin.succ_last, Fin.castSucc_zero]; ring

private lemma sum_forward_mul_eq (M₀ : S 0 → ℝ) (π' : DiscretePolicy A) (t : Fin N)
    (v : S t.succ → ℝ) :
    ∑ y : S t.succ, markovForwardFlow P M₀ π' t.succ y * v y =
      ∑ x : S t.castSucc, markovForwardFlow P M₀ π' t.castSucc x *
        ∑ a : A t x, π' t x a * ∑ y : S t.succ, P t x a y * v y := by
  simp_rw [markovForwardFlow_succ, markovPolicyTransition_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h1 : ∀ y : S t.succ,
      (markovForwardFlow P M₀ π' t.castSucc x * ∑ a : A t x, π' t x a * P t x a y) * v y =
        markovForwardFlow P M₀ π' t.castSucc x *
          ∑ a : A t x, π' t x a * (P t x a y * v y) := fun y ↦ by
    rw [mul_assoc, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
  simp_rw [h1, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm)

/-- **Bellman–KL telescoping identity**: for any admissible policy `π'` with forward flow
`M' = markovForwardFlow P M₀ π'`, any reference flow `M`, and `ε ≠ 0`, the excess total entropic
cost above `∑ x, M₀ x * V_0^M(x)` equals `ε` times the path-weighted KL divergence from `π'` to
`markovEntropicPolicy ... M`. -/
theorem markovEntropic_cost_diff_eq_kl {ε : ℝ} (hε : ε ≠ 0) (M₀ : S 0 → ℝ) {π' : DiscretePolicy A}
    (hπ' : IsDiscretePolicy π') (M : DiscreteFlow S) :
    totalEntropicCost runningCost termCost ε (markovForwardFlow P M₀ π') π' M -
        ∑ x : S 0, M₀ x * markovEntropicValue P runningCost termCost ε M 0 x =
      ε * ∑ t : Fin N, ∑ x : S t.castSucc, markovForwardFlow P M₀ π' t.castSucc x *
        discreteKLDivergence (π' t x) (markovEntropicPolicy P runningCost termCost ε M t x) := by
  let M' := markovForwardFlow P M₀ π'
  let V := markovEntropicValue P runningCost termCost ε M
  let Φ : Fin (N + 1) → ℝ := fun k ↦ ∑ x : S k, M' k x * V k x
  have hstep (t : Fin N) :
      (∑ x : S t.castSucc, M' t.castSucc x *
          ((∑ a : A t x, π' t x a * runningCost t (M t.castSucc) x a) +
            ε * discreteNegEntropy (π' t x))) + (Φ t.succ - Φ t.castSucc) =
      ε * ∑ x : S t.castSucc, M' t.castSucc x *
        discreteKLDivergence (π' t x) (markovEntropicPolicy P runningCost termCost ε M t x) := by
    rw [show Φ t.succ = ∑ x : S t.castSucc, M' t.castSucc x *
        ∑ a : A t x, π' t x a * ∑ y : S t.succ, P t x a y * V t.succ y from
      sum_forward_mul_eq P M₀ π' t (V t.succ)]
    rw [Finset.mul_sum, show Φ t.castSucc = ∑ x : S t.castSucc, M' t.castSucc x * V t.castSucc x
      from rfl, add_sub_assoc', ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hq : ∑ a : A t x, π' t x a * markovEntropicQValue P runningCost termCost ε M t x a =
        (∑ a : A t x, π' t x a * runningCost t (M t.castSucc) x a) +
          ∑ a : A t x, π' t x a * ∑ y : S t.succ, P t x a y * V t.succ y := by
      simp only [markovEntropicQValue_def, mul_add, Finset.sum_add_distrib, V]
    have hgap := sum_mul_add_mul_negEntropy_sub_gibbsSoftmin (hπ' t x) hε
      (markovEntropicQValue P runningCost termCost ε M t x)
    rw [← markovEntropicValue_castSucc P runningCost termCost ε M t x,
      ← markovEntropicPolicy_def P runningCost termCost ε M t x] at hgap
    change M' t.castSucc x * _ + M' t.castSucc x * _ - M' t.castSucc x * V t.castSucc x = _
    have hV : V t.castSucc x = markovEntropicValue P runningCost termCost ε M t.castSucc x := rfl
    rw [← mul_add, ← mul_sub]
    have hrew : (∑ a : A t x, π' t x a * runningCost t (M t.castSucc) x a) +
        ε * discreteNegEntropy (π' t x) +
        (∑ a : A t x, π' t x a * ∑ y : S t.succ, P t x a y * V t.succ y) - V t.castSucc x =
        ε * discreteKLDivergence (π' t x)
          (markovEntropicPolicy P runningCost termCost ε M t x) := by
      linarith [hq, hgap, hV]
    rw [hrew]; ring
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin N))) rfl fun t _ ↦ hstep t
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_fin_succ_sub_castSucc] at hsum
  have hlast : Φ (Fin.last N) =
      ∑ x : S (Fin.last N), M' (Fin.last N) x * termCost (M (Fin.last N)) x := by
    simp only [Φ, V, markovEntropicValue_last]
  have hzero : Φ 0 = ∑ x : S 0, M₀ x * V 0 x := by simp only [Φ, M', markovForwardFlow_zero]
  rw [totalEntropicCost_def]
  linarith [hsum, hlast, hzero]

/-- Evaluating `totalEntropicCost` at the optimal Gibbs policy and its best-response flow recovers
the Bellman initial expectation `∑ x, M₀ x * V_0^M(x)`. -/
theorem totalEntropicCost_markovEntropicPolicy [∀ t x, Nonempty (A t x)] {ε : ℝ} (hε : ε ≠ 0)
    (M₀ : S 0 → ℝ) (M : DiscreteFlow S) :
    totalEntropicCost runningCost termCost ε
        (markovEntropicBestResponse P runningCost termCost ε M₀ M)
        (markovEntropicPolicy P runningCost termCost ε M) M =
      ∑ x : S 0, M₀ x * markovEntropicValue P runningCost termCost ε M 0 x := by
  have h := markovEntropic_cost_diff_eq_kl P runningCost termCost hε M₀
    (isDiscretePolicy_markovEntropicPolicy P runningCost termCost ε M) M
  simp only [discreteKLDivergence_self, mul_zero, Finset.sum_const_zero] at h
  exact sub_eq_zero.mp h

/-- Coordinatewise continuity of `markovEntropicValue` on `{M | IsDiscreteFlow M}`. -/
theorem continuousOn_markovEntropicValue [∀ t x, Nonempty (A t x)]
    (hrun : ∀ t x a, ContinuousOn (fun μ ↦ runningCost t μ x a) (discreteSimplex (S t.castSucc)))
    (hterm : ∀ x, ContinuousOn (fun μ ↦ termCost μ x) (discreteSimplex (S (Fin.last N))))
    (ε : ℝ) (t : Fin (N + 1)) (x : S t) :
    ContinuousOn (fun M : DiscreteFlow S ↦ markovEntropicValue P runningCost termCost ε M t x)
      {M : DiscreteFlow S | IsDiscreteFlow M} := by
  induction t using Fin.reverseInduction with
  | last =>
    rw [show (fun M : DiscreteFlow S ↦
      markovEntropicValue P runningCost termCost ε M (Fin.last N) x) =
      fun M ↦ termCost (M (Fin.last N)) x from funext fun M ↦ by rw [markovEntropicValue_last]]
    exact (hterm x).comp (continuous_apply (Fin.last N)).continuousOn fun _ hM ↦ hM (Fin.last N)
  | cast s ih =>
    rw [show (fun M : DiscreteFlow S ↦
      markovEntropicValue P runningCost termCost ε M s.castSucc x) =
      fun M ↦ gibbsSoftmin ε (markovEntropicQValue P runningCost termCost ε M s x) from
      funext fun M ↦ markovEntropicValue_castSucc P runningCost termCost ε M s x]
    refine (continuous_gibbsSoftmin ε).comp_continuousOn (continuousOn_pi.mpr fun a ↦ ?_)
    have hr : ContinuousOn (fun M : DiscreteFlow S ↦ runningCost s (M s.castSucc) x a)
        {M : DiscreteFlow S | IsDiscreteFlow M} :=
      (hrun s x a).comp (continuous_apply s.castSucc).continuousOn fun _ hM ↦ hM s.castSucc
    exact hr.add (continuousOn_finsetSum Finset.univ fun y _ ↦ continuousOn_const.mul (ih y))

/-- Coordinatewise continuity of `markovEntropicQValue` on `{M | IsDiscreteFlow M}`. -/
theorem continuousOn_markovEntropicQValue [∀ t x, Nonempty (A t x)]
    (hrun : ∀ t x a, ContinuousOn (fun μ ↦ runningCost t μ x a) (discreteSimplex (S t.castSucc)))
    (hterm : ∀ x, ContinuousOn (fun μ ↦ termCost μ x) (discreteSimplex (S (Fin.last N))))
    (ε : ℝ) (t : Fin N) (x : S t.castSucc) (a : A t x) :
    ContinuousOn (fun M : DiscreteFlow S ↦
        markovEntropicQValue P runningCost termCost ε M t x a)
      {M : DiscreteFlow S | IsDiscreteFlow M} := by
  have hr : ContinuousOn (fun M : DiscreteFlow S ↦ runningCost t (M t.castSucc) x a)
      {M : DiscreteFlow S | IsDiscreteFlow M} :=
    (hrun t x a).comp (continuous_apply t.castSucc).continuousOn fun _ hM ↦ hM t.castSucc
  exact hr.add (continuousOn_finsetSum Finset.univ fun y _ ↦ continuousOn_const.mul
    (continuousOn_markovEntropicValue P runningCost termCost hrun hterm ε t.succ y))

/-- Coordinatewise continuity of `markovEntropicPolicy` on `{M | IsDiscreteFlow M}`. -/
theorem continuousOn_markovEntropicPolicy [∀ t x, Nonempty (A t x)]
    (hrun : ∀ t x a, ContinuousOn (fun μ ↦ runningCost t μ x a) (discreteSimplex (S t.castSucc)))
    (hterm : ∀ x, ContinuousOn (fun μ ↦ termCost μ x) (discreteSimplex (S (Fin.last N))))
    (ε : ℝ) (t : Fin N) (x : S t.castSucc) (a : A t x) :
    ContinuousOn (fun M : DiscreteFlow S ↦
        markovEntropicPolicy P runningCost termCost ε M t x a)
      {M : DiscreteFlow S | IsDiscreteFlow M} :=
  (continuous_gibbsPolicy_apply ε a).comp_continuousOn (continuousOn_pi.mpr fun a' ↦
    continuousOn_markovEntropicQValue P runningCost termCost hrun hterm ε t x a')

/-- Continuity of `markovEntropicBestResponse` on `{M : DiscreteFlow S | IsDiscreteFlow M}`. -/
theorem continuousOn_markovEntropicBestResponse [∀ t x, Nonempty (A t x)]
    (hrun : ∀ t x a, ContinuousOn (fun μ ↦ runningCost t μ x a) (discreteSimplex (S t.castSucc)))
    (hterm : ∀ x, ContinuousOn (fun μ ↦ termCost μ x) (discreteSimplex (S (Fin.last N))))
    (ε : ℝ) (M₀ : S 0 → ℝ) :
    ContinuousOn (markovEntropicBestResponse P runningCost termCost ε M₀)
      {M : DiscreteFlow S | IsDiscreteFlow M} := by
  refine continuousOn_pi.mpr fun t ↦ continuousOn_pi.mpr fun y ↦ ?_
  induction t using Fin.induction with
  | zero =>
    rw [show (fun M : DiscreteFlow S ↦
      markovEntropicBestResponse P runningCost termCost ε M₀ M 0 y) = fun _ ↦ M₀ y from
      funext fun M ↦ by rw [markovEntropicBestResponse_zero]]
    exact continuousOn_const
  | succ s ih =>
    rw [show (fun M : DiscreteFlow S ↦
      markovEntropicBestResponse P runningCost termCost ε M₀ M s.succ y) =
      fun M ↦ ∑ x : S s.castSucc,
        markovEntropicBestResponse P runningCost termCost ε M₀ M s.castSucc x *
          ∑ a : A s x, markovEntropicPolicy P runningCost termCost ε M s x a * P s x a y from
      funext fun M ↦ by simp only [markovEntropicBestResponse_succ, markovEntropicTransition_def]]
    exact continuousOn_finsetSum Finset.univ fun x _ ↦ (ih x).mul
      (continuousOn_finsetSum Finset.univ fun a _ ↦
        (continuousOn_markovEntropicPolicy P runningCost termCost hrun hterm ε s x a).mul
          continuousOn_const)

end EntropicBellman

section MarkovTheorems

variable {N : ℕ} {S : Fin (N + 1) → Type*} {A : (t : Fin N) → S t.castSucc → Type*}
  [∀ t, Fintype (S t)] [∀ t x, Fintype (A t x)] [∀ t x, Nonempty (A t x)]
  {P : (t : Fin N) → (x : S t.castSucc) → A t x → S t.succ → ℝ}

/-- Simplex invariance of `markovEntropicBestResponse` for any `M₀ ∈ discreteSimplex (S 0)` and
Markov kernel `P`, regardless of the input flow `M`. -/
theorem isDiscreteFlow_markovEntropicBestResponse (hP : IsMarkovTransitionKernel P)
    (runningCost : (t : Fin N) → (S t.castSucc → ℝ) → (x : S t.castSucc) → A t x → ℝ)
    (termCost : (S (Fin.last N) → ℝ) → S (Fin.last N) → ℝ)
    (ε : ℝ) {M₀ : S 0 → ℝ} (hM₀ : M₀ ∈ discreteSimplex (S 0)) (M : DiscreteFlow S) :
    IsDiscreteFlow (markovEntropicBestResponse P runningCost termCost ε M₀ M) :=
  isDiscreteFlow_markovForwardFlow hP hM₀
    (isDiscretePolicy_markovEntropicPolicy P runningCost termCost ε M)

omit [∀ t x, Nonempty (A t x)] in
private lemma weighted_kl_term_nonneg {M' : DiscreteFlow S} (hM' : IsDiscreteFlow M')
    {π₁ : DiscretePolicy A} (hπ₁ : IsDiscretePolicy π₁)
    {π₂ : DiscretePolicy A} (hπ₂ : IsDiscretePolicy π₂)
    (hπ₂_pos : ∀ t x a, 0 < π₂ t x a) (t : Fin N) (x : S t.castSucc) :
    0 ≤ M' t.castSucc x * discreteKLDivergence (π₁ t x) (π₂ t x) :=
  mul_nonneg (hM'.nonneg t.castSucc x)
    (discreteKLDivergence_nonneg (hπ₁ t x) (hπ₂ t x) (hπ₂_pos t x))

/-- Global optimality of the entropic Bellman value: for any Markov kernel `P`, initial marginal
`M₀ ∈ discreteSimplex (S 0)`, `0 < ε`, and admissible policy `π'`,
`∑ x, M₀ x * V_0^M(x) ≤ totalEntropicCost ... (markovForwardFlow P M₀ π') π' M`. -/
theorem markovEntropicValue_le_totalEntropicCost (hP : IsMarkovTransitionKernel P)
    (runningCost : (t : Fin N) → (S t.castSucc → ℝ) → (x : S t.castSucc) → A t x → ℝ)
    (termCost : (S (Fin.last N) → ℝ) → S (Fin.last N) → ℝ)
    {ε : ℝ} (hε : 0 < ε) {M₀ : S 0 → ℝ} (hM₀ : M₀ ∈ discreteSimplex (S 0))
    {π' : DiscretePolicy A} (hπ' : IsDiscretePolicy π') (M : DiscreteFlow S) :
    ∑ x : S 0, M₀ x * markovEntropicValue P runningCost termCost ε M 0 x ≤
      totalEntropicCost runningCost termCost ε (markovForwardFlow P M₀ π') π' M := by
  refine sub_nonneg.mp ?_
  rw [markovEntropic_cost_diff_eq_kl P runningCost termCost hε.ne' M₀ hπ' M]
  exact mul_nonneg hε.le (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun x _ ↦
    weighted_kl_term_nonneg (isDiscreteFlow_markovForwardFlow hP hM₀ hπ') hπ'
      (isDiscretePolicy_markovEntropicPolicy P runningCost termCost ε M)
      (markovEntropicPolicy_pos P runningCost termCost ε M) t x)

/-- **Brouwer fixed-point existence of a discrete entropic MFG equilibrium** via
`TauCeti.brouwerFixedPoint_compactConvex_continuousOn`. Nonemptiness of `{M | IsDiscreteFlow M}`
follows automatically from `hM₀` and `hP` via the image of the zero flow, so `[∀ t, Nonempty (S t)]`
is not required as an extra hypothesis. -/
theorem exists_isDiscreteFlow_markovEntropicBestResponse_eq (hP : IsMarkovTransitionKernel P)
    (runningCost : (t : Fin N) → (S t.castSucc → ℝ) → (x : S t.castSucc) → A t x → ℝ)
    (termCost : (S (Fin.last N) → ℝ) → S (Fin.last N) → ℝ)
    (hrun : ∀ t x a, ContinuousOn (fun μ ↦ runningCost t μ x a) (discreteSimplex (S t.castSucc)))
    (hterm : ∀ x, ContinuousOn (fun μ ↦ termCost μ x) (discreteSimplex (S (Fin.last N))))
    (ε : ℝ) {M₀ : S 0 → ℝ} (hM₀ : M₀ ∈ discreteSimplex (S 0)) :
    ∃ M : DiscreteFlow S, IsDiscreteFlow M ∧
      markovEntropicBestResponse P runningCost termCost ε M₀ M = M :=
  TauCeti.brouwerFixedPoint_compactConvex_continuousOn (isCompact_isDiscreteFlow S)
    (convex_isDiscreteFlow S)
    ⟨markovEntropicBestResponse P runningCost termCost ε M₀ (fun _ _ ↦ 0),
      isDiscreteFlow_markovEntropicBestResponse hP runningCost termCost ε hM₀ _⟩
    (continuousOn_markovEntropicBestResponse P runningCost termCost hrun hterm ε M₀)
    (fun M _ ↦ isDiscreteFlow_markovEntropicBestResponse hP runningCost termCost ε hM₀ M)

/-- Existence of an entropy-regularized MFG equilibrium together with global optimality of its
induced Gibbs policy at positive temperature `0 < ε`. -/
theorem exists_markovEntropicEquilibrium (hP : IsMarkovTransitionKernel P)
    (runningCost : (t : Fin N) → (S t.castSucc → ℝ) → (x : S t.castSucc) → A t x → ℝ)
    (termCost : (S (Fin.last N) → ℝ) → S (Fin.last N) → ℝ)
    (hrun : ∀ t x a, ContinuousOn (fun μ ↦ runningCost t μ x a) (discreteSimplex (S t.castSucc)))
    (hterm : ∀ x, ContinuousOn (fun μ ↦ termCost μ x) (discreteSimplex (S (Fin.last N))))
    {ε : ℝ} (hε : 0 < ε) {M₀ : S 0 → ℝ} (hM₀ : M₀ ∈ discreteSimplex (S 0)) :
    ∃ M : DiscreteFlow S, IsDiscreteFlow M ∧
      markovEntropicBestResponse P runningCost termCost ε M₀ M = M ∧
      ∀ π' : DiscretePolicy A, IsDiscretePolicy π' →
        totalEntropicCost runningCost termCost ε M
            (markovEntropicPolicy P runningCost termCost ε M) M ≤
          totalEntropicCost runningCost termCost ε (markovForwardFlow P M₀ π') π' M := by
  obtain ⟨M, hM, hfix⟩ := exists_isDiscreteFlow_markovEntropicBestResponse_eq
    hP runningCost termCost hrun hterm ε hM₀
  refine ⟨M, hM, hfix, fun π' hπ' ↦ ?_⟩
  have h := totalEntropicCost_markovEntropicPolicy P runningCost termCost hε.ne' M₀ M
  rw [hfix] at h; rw [h]
  exact markovEntropicValue_le_totalEntropicCost hP runningCost termCost hε hM₀ hπ' M

end MarkovTheorems

/-! ### Separable Costs, Symmetrized Duality, and Uniqueness under Lasry–Lions Monotonicity -/

section SeparableAndUniqueness

variable {N : ℕ} {S : Fin (N + 1) → Type*} {A : (t : Fin N) → S t.castSucc → Type*}
  [∀ t, Fintype (S t)] [∀ t x, Fintype (A t x)]
  (actionCost : (t : Fin N) → (x : S t.castSucc) → A t x → ℝ)
  (couplingCost : (t : Fin N) → (S t.castSucc → ℝ) → S t.castSucc → ℝ)
  (termCost : (S (Fin.last N) → ℝ) → S (Fin.last N) → ℝ)

/-- Under separable running cost `runningCost t μ x a = actionCost t x a + couplingCost t μ x`,
the difference of `totalEntropicCost` at two mean-field flows `M₂` and `M₁` for a fixed admissible
policy `π'` depends only on the flow `M'` and the coupling/terminal costs. -/
theorem totalEntropicCost_sub_of_separable (ε : ℝ) (M' : DiscreteFlow S) {π' : DiscretePolicy A}
    (hπ' : IsDiscretePolicy π') (M₁ M₂ : DiscreteFlow S) :
    totalEntropicCost (fun t μ x a ↦ actionCost t x a + couplingCost t μ x) termCost ε M' π' M₂ -
      totalEntropicCost (fun t μ x a ↦ actionCost t x a + couplingCost t μ x) termCost ε M' π' M₁ =
      (∑ t : Fin N, ∑ x : S t.castSucc, M' t.castSucc x *
          (couplingCost t (M₂ t.castSucc) x - couplingCost t (M₁ t.castSucc) x)) +
        ∑ x : S (Fin.last N), M' (Fin.last N) x *
          (termCost (M₂ (Fin.last N)) x - termCost (M₁ (Fin.last N)) x) := by
  rw [totalEntropicCost_def, totalEntropicCost_def, add_sub_add_comm,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun t _ ↦ ?_)
    (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by
    have hsum1 : ∑ a : A t x, π' t x a = 1 := (mem_discreteSimplex_iff.mp (hπ' t x)).2
    have hsp (μ : S t.castSucc → ℝ) :
        ∑ a : A t x, π' t x a * (actionCost t x a + couplingCost t μ x) =
          (∑ a : A t x, π' t x a * actionCost t x a) + couplingCost t μ x := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul]
    rw [hsp (M₂ t.castSucc), hsp (M₁ t.castSucc)]; ring

variable [∀ t x, Nonempty (A t x)]

/-- **Symmetrized Bellman–KL duality identity** for separable running costs: for ANY two flows
`M₁, M₂ : DiscreteFlow S` with best-response flows `BR₁, BR₂` and Gibbs policies `π₁, π₂`,
the sum of the symmetrized path-weighted KL divergence (scaled by `ε`) and the cross-monotone
coupling pairing equals `0`. -/
theorem markovEntropic_symmetrized_kl_eq_zero
    (P : (t : Fin N) → (x : S t.castSucc) → A t x → S t.succ → ℝ)
    {ε : ℝ} (hε : ε ≠ 0) (M₀ : S 0 → ℝ) (M₁ M₂ : DiscreteFlow S) :
    let run := fun t μ x a ↦ actionCost t x a + couplingCost t μ x
    let π₁ := markovEntropicPolicy P run termCost ε M₁
    let π₂ := markovEntropicPolicy P run termCost ε M₂
    let BR₁ := markovEntropicBestResponse P run termCost ε M₀ M₁
    let BR₂ := markovEntropicBestResponse P run termCost ε M₀ M₂
    ε * ((∑ t : Fin N, ∑ x : S t.castSucc,
            BR₁ t.castSucc x * discreteKLDivergence (π₁ t x) (π₂ t x)) +
         (∑ t : Fin N, ∑ x : S t.castSucc,
            BR₂ t.castSucc x * discreteKLDivergence (π₂ t x) (π₁ t x))) +
      (∑ t : Fin N, ∑ x : S t.castSucc, (BR₁ t.castSucc x - BR₂ t.castSucc x) *
        (couplingCost t (M₁ t.castSucc) x - couplingCost t (M₂ t.castSucc) x)) +
      (∑ x : S (Fin.last N), (BR₁ (Fin.last N) x - BR₂ (Fin.last N) x) *
        (termCost (M₁ (Fin.last N)) x - termCost (M₂ (Fin.last N)) x)) = 0 := by
  dsimp only
  let run := fun t μ x a ↦ actionCost t x a + couplingCost t μ x
  have hπ₁ := isDiscretePolicy_markovEntropicPolicy P run termCost ε M₁
  have hπ₂ := isDiscretePolicy_markovEntropicPolicy P run termCost ε M₂
  have h12 := markovEntropic_cost_diff_eq_kl P run termCost hε M₀ hπ₁ M₂
  have h21 := markovEntropic_cost_diff_eq_kl P run termCost hε M₀ hπ₂ M₁
  rw [← totalEntropicCost_markovEntropicPolicy P run termCost hε M₀ M₂] at h12
  rw [← totalEntropicCost_markovEntropicPolicy P run termCost hε M₀ M₁] at h21
  have hsub1 := totalEntropicCost_sub_of_separable actionCost couplingCost termCost ε
    (markovEntropicBestResponse P run termCost ε M₀ M₁) hπ₁ M₁ M₂
  have hsub2 := totalEntropicCost_sub_of_separable actionCost couplingCost termCost ε
    (markovEntropicBestResponse P run termCost ε M₀ M₂) hπ₂ M₁ M₂
  have hpr : ∀ (f g : (t : Fin N) → S t.castSucc → ℝ),
      (∑ t : Fin N, ∑ x : S t.castSucc,
          f t x * (couplingCost t (M₂ t.castSucc) x - couplingCost t (M₁ t.castSucc) x)) -
        (∑ t : Fin N, ∑ x : S t.castSucc,
          g t x * (couplingCost t (M₂ t.castSucc) x - couplingCost t (M₁ t.castSucc) x)) =
      -(∑ t : Fin N, ∑ x : S t.castSucc, (f t x - g t x) *
          (couplingCost t (M₁ t.castSucc) x - couplingCost t (M₂ t.castSucc) x)) := fun f g ↦ by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpt : (∑ x : S (Fin.last N),
      markovEntropicBestResponse P run termCost ε M₀ M₁ (Fin.last N) x *
        (termCost (M₂ (Fin.last N)) x - termCost (M₁ (Fin.last N)) x)) -
      (∑ x : S (Fin.last N), markovEntropicBestResponse P run termCost ε M₀ M₂ (Fin.last N) x *
        (termCost (M₂ (Fin.last N)) x - termCost (M₁ (Fin.last N)) x)) =
      -(∑ x : S (Fin.last N),
        (markovEntropicBestResponse P run termCost ε M₀ M₁ (Fin.last N) x -
          markovEntropicBestResponse P run termCost ε M₀ M₂ (Fin.last N) x) *
          (termCost (M₁ (Fin.last N)) x - termCost (M₂ (Fin.last N)) x)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpr' := hpr (fun t x ↦ markovEntropicBestResponse P run termCost ε M₀ M₁ t.castSucc x)
    (fun t x ↦ markovEntropicBestResponse P run termCost ε M₀ M₂ t.castSucc x)
  change _ at h12 h21 hsub1 hsub2 hpr' hpt
  simp only [← markovEntropicBestResponse_def] at h12 h21
  dsimp only [run] at h12 h21 hsub1 hsub2 hpr' hpt
  linarith [h12, h21, hsub1, hsub2, hpr', hpt]

/-- **Symmetrized anti-monotonicity inequality** for two best-response flows under separable costs:
the Lasry–Lions cross-pairing between `BR₁ - BR₂` and `cost(M₁) - cost(M₂)` is nonpositive. -/
theorem markovEntropic_symmetrized_coupling_le_zero
    {P : (t : Fin N) → (x : S t.castSucc) → A t x → S t.succ → ℝ}
    (hP : IsMarkovTransitionKernel P) {ε : ℝ} (hε : 0 < ε)
    {M₀ : S 0 → ℝ} (hM₀ : M₀ ∈ discreteSimplex (S 0)) (M₁ M₂ : DiscreteFlow S) :
    let run := fun t μ x a ↦ actionCost t x a + couplingCost t μ x
    let BR₁ := markovEntropicBestResponse P run termCost ε M₀ M₁
    let BR₂ := markovEntropicBestResponse P run termCost ε M₀ M₂
    (∑ t : Fin N, ∑ x : S t.castSucc, (BR₁ t.castSucc x - BR₂ t.castSucc x) *
      (couplingCost t (M₁ t.castSucc) x - couplingCost t (M₂ t.castSucc) x)) +
      (∑ x : S (Fin.last N), (BR₁ (Fin.last N) x - BR₂ (Fin.last N) x) *
        (termCost (M₁ (Fin.last N)) x - termCost (M₂ (Fin.last N)) x)) ≤ 0 := by
  let run := fun t μ x a ↦ actionCost t x a + couplingCost t μ x
  have hKL1 : 0 ≤ ∑ t : Fin N, ∑ x : S t.castSucc,
      markovEntropicBestResponse P run termCost ε M₀ M₁ t.castSucc x *
        discreteKLDivergence (markovEntropicPolicy P run termCost ε M₁ t x)
          (markovEntropicPolicy P run termCost ε M₂ t x) :=
    Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun x _ ↦
      weighted_kl_term_nonneg (isDiscreteFlow_markovEntropicBestResponse hP run termCost ε hM₀ M₁)
        (isDiscretePolicy_markovEntropicPolicy P run termCost ε M₁)
        (isDiscretePolicy_markovEntropicPolicy P run termCost ε M₂)
        (markovEntropicPolicy_pos P run termCost ε M₂) t x
  have hKL2 : 0 ≤ ∑ t : Fin N, ∑ x : S t.castSucc,
      markovEntropicBestResponse P run termCost ε M₀ M₂ t.castSucc x *
        discreteKLDivergence (markovEntropicPolicy P run termCost ε M₂ t x)
          (markovEntropicPolicy P run termCost ε M₁ t x) :=
    Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun x _ ↦
      weighted_kl_term_nonneg (isDiscreteFlow_markovEntropicBestResponse hP run termCost ε hM₀ M₂)
        (isDiscretePolicy_markovEntropicPolicy P run termCost ε M₂)
        (isDiscretePolicy_markovEntropicPolicy P run termCost ε M₁)
        (markovEntropicPolicy_pos P run termCost ε M₁) t x
  have hid := markovEntropic_symmetrized_kl_eq_zero actionCost couplingCost termCost P hε.ne'
    M₀ M₁ M₂
  dsimp only [run] at hid hKL1 hKL2 ⊢
  nlinarith

/-- **Uniqueness of discrete entropic MFG equilibria under Lasry–Lions monotonicity** without
requiring `M_t(x) > 0` everywhere: any two fixed points starting from the same
`M₀ ∈ discreteSimplex (S 0)` coincide, even when `M₀` is degenerate or states have zero mass. -/
theorem markovEntropicBestResponse_eq_of_lasryLions
    {P : (t : Fin N) → (x : S t.castSucc) → A t x → S t.succ → ℝ}
    (hP : IsMarkovTransitionKernel P)
    (hmono_c : ∀ (t : Fin N) (μ ν : S t.castSucc → ℝ),
      μ ∈ discreteSimplex (S t.castSucc) → ν ∈ discreteSimplex (S t.castSucc) →
        0 ≤ ∑ x : S t.castSucc, (μ x - ν x) * (couplingCost t μ x - couplingCost t ν x))
    (hmono_g : ∀ (μ ν : S (Fin.last N) → ℝ),
      μ ∈ discreteSimplex (S (Fin.last N)) → ν ∈ discreteSimplex (S (Fin.last N)) →
        0 ≤ ∑ x : S (Fin.last N), (μ x - ν x) * (termCost μ x - termCost ν x))
    {ε : ℝ} (hε : 0 < ε) {M₀ : S 0 → ℝ} (hM₀ : M₀ ∈ discreteSimplex (S 0))
    {M₁ M₂ : DiscreteFlow S}
    (hfix₁ : markovEntropicBestResponse P
      (fun t μ x a ↦ actionCost t x a + couplingCost t μ x) termCost ε M₀ M₁ = M₁)
    (hfix₂ : markovEntropicBestResponse P
      (fun t μ x a ↦ actionCost t x a + couplingCost t μ x) termCost ε M₀ M₂ = M₂) :
    M₁ = M₂ := by
  let run := fun t μ x a ↦ actionCost t x a + couplingCost t μ x
  let π₁ := markovEntropicPolicy P run termCost ε M₁
  let π₂ := markovEntropicPolicy P run termCost ε M₂
  have hM₁ : IsDiscreteFlow M₁ :=
    hfix₁ ▸ isDiscreteFlow_markovEntropicBestResponse hP run termCost ε hM₀ M₁
  have hM₂ : IsDiscreteFlow M₂ :=
    hfix₂ ▸ isDiscreteFlow_markovEntropicBestResponse hP run termCost ε hM₀ M₂
  have hKL1_term (t : Fin N) (x : S t.castSucc) :
      0 ≤ M₁ t.castSucc x * discreteKLDivergence (π₁ t x) (π₂ t x) :=
    weighted_kl_term_nonneg hM₁ (isDiscretePolicy_markovEntropicPolicy P run termCost ε M₁)
      (isDiscretePolicy_markovEntropicPolicy P run termCost ε M₂)
      (markovEntropicPolicy_pos P run termCost ε M₂) t x
  have hKL1_nn : 0 ≤ ∑ t : Fin N, ∑ x : S t.castSucc,
      M₁ t.castSucc x * discreteKLDivergence (π₁ t x) (π₂ t x) :=
    Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun x _ ↦ hKL1_term t x
  have hKL2_nn : 0 ≤ ∑ t : Fin N, ∑ x : S t.castSucc,
      M₂ t.castSucc x * discreteKLDivergence (π₂ t x) (π₁ t x) :=
    Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun x _ ↦
      weighted_kl_term_nonneg hM₂ (isDiscretePolicy_markovEntropicPolicy P run termCost ε M₂)
        (isDiscretePolicy_markovEntropicPolicy P run termCost ε M₁)
        (markovEntropicPolicy_pos P run termCost ε M₁) t x
  have hmc : 0 ≤ ∑ t : Fin N, ∑ x : S t.castSucc, (M₁ t.castSucc x - M₂ t.castSucc x) *
      (couplingCost t (M₁ t.castSucc) x - couplingCost t (M₂ t.castSucc) x) :=
    Finset.sum_nonneg fun t _ ↦
      hmono_c t (M₁ t.castSucc) (M₂ t.castSucc) (hM₁ t.castSucc) (hM₂ t.castSucc)
  have hmg : 0 ≤ ∑ x : S (Fin.last N), (M₁ (Fin.last N) x - M₂ (Fin.last N) x) *
      (termCost (M₁ (Fin.last N)) x - termCost (M₂ (Fin.last N)) x) :=
    hmono_g (M₁ (Fin.last N)) (M₂ (Fin.last N)) (hM₁ (Fin.last N)) (hM₂ (Fin.last N))
  have hid := markovEntropic_symmetrized_kl_eq_zero actionCost couplingCost termCost P hε.ne'
    M₀ M₁ M₂
  dsimp only at hid
  rw [show markovEntropicBestResponse P run termCost ε M₀ M₁ = M₁ from hfix₁,
      show markovEntropicBestResponse P run termCost ε M₀ M₂ = M₂ from hfix₂] at hid
  have hKL1_zero : ∑ t : Fin N, ∑ x : S t.castSucc,
      M₁ t.castSucc x * discreteKLDivergence (π₁ t x) (π₂ t x) = 0 := by nlinarith
  have hzero_tx (t : Fin N) (x : S t.castSucc) :
      M₁ t.castSucc x * discreteKLDivergence (π₁ t x) (π₂ t x) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ hKL1_term t z).mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦
        Finset.sum_nonneg fun z _ ↦ hKL1_term s z).mp hKL1_zero t (Finset.mem_univ t))
      x (Finset.mem_univ x)
  have htrans (t : Fin N) (x : S t.castSucc) (y : S t.succ) :
      M₁ t.castSucc x * markovPolicyTransition P π₁ t x y =
        M₁ t.castSucc x * markovPolicyTransition P π₂ t x y := by
    by_cases hm0 : M₁ t.castSucc x = 0
    · simp [hm0]
    · have hπeq : π₁ t x = π₂ t x :=
        (discreteKLDivergence_eq_zero_iff
          (isDiscretePolicy_markovEntropicPolicy P run termCost ε M₁ t x)
          (isDiscretePolicy_markovEntropicPolicy P run termCost ε M₂ t x)
          (markovEntropicPolicy_pos P run termCost ε M₂ t x)).mp
          ((mul_eq_zero.mp (hzero_tx t x)).resolve_left hm0)
      simp only [markovPolicyTransition_def, hπeq]
  funext t
  induction t using Fin.induction with
  | zero => rw [← hfix₁, ← hfix₂, markovEntropicBestResponse_zero, markovEntropicBestResponse_zero]
  | succ s ih =>
    funext y
    rw [← hfix₁, ← hfix₂, markovEntropicBestResponse_succ, markovEntropicBestResponse_succ]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change markovEntropicBestResponse P run termCost ε M₀ M₁ s.castSucc x *
        markovPolicyTransition P π₁ s x y =
      markovEntropicBestResponse P run termCost ε M₀ M₂ s.castSucc x *
        markovPolicyTransition P π₂ s x y
    rw [show markovEntropicBestResponse P run termCost ε M₀ M₁ = M₁ from hfix₁,
        show markovEntropicBestResponse P run termCost ε M₀ M₂ = M₂ from hfix₂,
        htrans s x y, ih]

/-- Existence and uniqueness (`∃!`) of the discrete entropic MFG equilibrium under continuity
and Lasry–Lions monotonicity at positive temperature `0 < ε`. -/
theorem existsUnique_markovEntropicEquilibrium_of_lasryLions
    {P : (t : Fin N) → (x : S t.castSucc) → A t x → S t.succ → ℝ}
    (hP : IsMarkovTransitionKernel P)
    (hc_cont : ∀ t x, ContinuousOn (fun μ ↦ couplingCost t μ x) (discreteSimplex (S t.castSucc)))
    (hg_cont : ∀ x, ContinuousOn (fun μ ↦ termCost μ x) (discreteSimplex (S (Fin.last N))))
    (hmono_c : ∀ (t : Fin N) (μ ν : S t.castSucc → ℝ),
      μ ∈ discreteSimplex (S t.castSucc) → ν ∈ discreteSimplex (S t.castSucc) →
        0 ≤ ∑ x : S t.castSucc, (μ x - ν x) * (couplingCost t μ x - couplingCost t ν x))
    (hmono_g : ∀ (μ ν : S (Fin.last N) → ℝ),
      μ ∈ discreteSimplex (S (Fin.last N)) → ν ∈ discreteSimplex (S (Fin.last N)) →
        0 ≤ ∑ x : S (Fin.last N), (μ x - ν x) * (termCost μ x - termCost ν x))
    {ε : ℝ} (hε : 0 < ε) {M₀ : S 0 → ℝ} (hM₀ : M₀ ∈ discreteSimplex (S 0)) :
    ∃! M : DiscreteFlow S, IsDiscreteFlow M ∧
      markovEntropicBestResponse P
        (fun t μ x a ↦ actionCost t x a + couplingCost t μ x) termCost ε M₀ M = M := by
  obtain ⟨M, hM, hfix⟩ := exists_isDiscreteFlow_markovEntropicBestResponse_eq
    hP (fun t μ x a ↦ actionCost t x a + couplingCost t μ x) termCost
    (fun t x _ ↦ continuousOn_const.add (hc_cont t x)) hg_cont ε hM₀
  exact ⟨M, ⟨hM, hfix⟩, fun M' ⟨_, hfix'⟩ ↦
    markovEntropicBestResponse_eq_of_lasryLions actionCost couplingCost termCost hP
      hmono_c hmono_g hε hM₀ hfix' hfix⟩

end SeparableAndUniqueness

/-! ### Non-Vacuity Witnesses and Monotonicity Sharpness Counterexample -/

section Witnesses

private lemma isMarkov_fin2Switch :
    IsMarkovTransitionKernel (S := fun _ : Fin 2 ↦ Fin 2) (A := fun _ _ ↦ Fin 2)
      (fun _ _ a y ↦ if y = a then 1 else 0) :=
  ⟨fun _ _ a y ↦ by dsimp; split_ifs <;> norm_num, fun _ _ _ ↦ by simp⟩

private lemma fin2Dirac0_mem :
    (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) ∈ discreteSimplex (Fin 2) := by
  rw [mem_discreteSimplex_iff]
  exact ⟨fun _ ↦ by split_ifs <;> norm_num, by simp⟩

private lemma fin2_br_one_eq_gibbs
    (c : (Fin 2 → ℝ) → Fin 2 → ℝ) (g : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (M : DiscreteFlow (N := 1) (fun _ ↦ Fin 2)) (y : Fin 2) :
    markovEntropicBestResponse (S := fun _ : Fin 2 ↦ Fin 2) (A := fun _ _ ↦ Fin 2)
      (fun _ _ a y ↦ if y = a then 1 else 0) (fun _ μ x _ ↦ c μ x) g 1
      (fun i ↦ if i = 0 then 1 else 0) M 1 y =
      gibbsPolicy 1 (g (M 1)) y := by
  change markovEntropicBestResponse (S := fun _ : Fin 2 ↦ Fin 2) (A := fun _ _ ↦ Fin 2)
    (fun _ _ a y ↦ if y = a then 1 else 0) (fun _ μ x _ ↦ c μ x) g 1
    (fun i ↦ if i = 0 then 1 else 0) M (0 : Fin 1).succ y = _
  rw [markovEntropicBestResponse_succ]
  have hq (x : Fin 2) :
      markovEntropicQValue (S := fun _ : Fin 2 ↦ Fin 2) (A := fun _ _ ↦ Fin 2)
        (fun _ _ a y ↦ if y = a then 1 else 0) (fun _ μ x _ ↦ c μ x) g 1 M 0 x =
        fun a ↦ g (M 1) a + c (M 0) x := by
    ext a
    rw [markovEntropicQValue_def, show (0 : Fin 1).succ = Fin.last 1 from rfl,
      markovEntropicValue_last, show (Fin.last 1 : Fin 2) = 1 from rfl,
      show (0 : Fin 1).castSucc = 0 from rfl]
    simp [add_comm]
  have hpol (x : Fin 2) :
      markovEntropicPolicy (S := fun _ : Fin 2 ↦ Fin 2) (A := fun _ _ ↦ Fin 2)
        (fun _ _ a y ↦ if y = a then 1 else 0) (fun _ μ x _ ↦ c μ x) g 1 M 0 x =
        gibbsPolicy 1 (g (M 1)) := by
    rw [markovEntropicPolicy_def, hq x, gibbsPolicy_add_const]
  have htr (x : Fin 2) :
      markovEntropicTransition (S := fun _ : Fin 2 ↦ Fin 2) (A := fun _ _ ↦ Fin 2)
        (fun _ _ a y ↦ if y = a then 1 else 0) (fun _ μ x _ ↦ c μ x) g 1 M 0 x y =
        gibbsPolicy 1 (g (M 1)) y := by
    rw [markovEntropicTransition_def]
    simp [hpol]
  simp [htr, markovEntropicBestResponse_zero]

/-- Positive and negative witnesses for `discreteSimplex (Fin 2)`. -/
theorem exists_mem_and_notMem_discreteSimplex_fin2 :
    (∃ p : Fin 2 → ℝ, p ∈ discreteSimplex (Fin 2)) ∧
      (∃ q : Fin 2 → ℝ, q ∉ discreteSimplex (Fin 2)) := by
  refine ⟨⟨fun _ ↦ (2 : ℝ)⁻¹, by simp [mem_discreteSimplex_iff]⟩, ⟨fun _ ↦ 0, fun h ↦ ?_⟩⟩
  have hsum := (mem_discreteSimplex_iff.mp h).2; norm_num at hsum

/-- Positive and negative witnesses for `IsDiscreteFlow` on `N = 1`, `S _ = Fin 2`. -/
theorem exists_isDiscreteFlow_and_not_fin2 :
    (∃ M : DiscreteFlow (N := 1) (fun _ ↦ Fin 2), IsDiscreteFlow M) ∧
      (∃ M : DiscreteFlow (N := 1) (fun _ ↦ Fin 2), ¬ IsDiscreteFlow M) := by
  refine ⟨nonempty_isDiscreteFlow (N := 1) (fun _ ↦ Fin 2), ⟨fun _ _ ↦ 0, fun h ↦ ?_⟩⟩
  have hsum := h.sum_eq_one 0; norm_num at hsum

/-- Positive and negative witnesses for `IsMarkovTransitionKernel` on `N = 1`, `Fin 2`. -/
theorem exists_isMarkovTransitionKernel_and_not_fin2 :
    (∃ P : (t : Fin 1) → (x : Fin 2) → Fin 2 → Fin 2 → ℝ,
        IsMarkovTransitionKernel (S := fun _ : Fin 2 ↦ Fin 2) (A := fun _ _ ↦ Fin 2) P) ∧
      (∃ P : (t : Fin 1) → (x : Fin 2) → Fin 2 → Fin 2 → ℝ,
        ¬ IsMarkovTransitionKernel (S := fun _ : Fin 2 ↦ Fin 2) (A := fun _ _ ↦ Fin 2) P) := by
  refine ⟨⟨fun _ _ a y ↦ if y = a then 1 else 0, isMarkov_fin2Switch⟩,
    ⟨fun _ _ _ _ ↦ 0, fun h ↦ ?_⟩⟩
  have hsum := h.2 0 0 0; norm_num at hsum

/-- Strict positivity witness for `discreteKLDivergence` on `Fin 2`: between the Dirac point mass
at `0` and the uniform distribution `(1/2, 1/2)`, `discreteKLDivergence = Real.log 2 > 0`. -/
theorem exists_discreteKLDivergence_pos_fin2 :
    ∃ p q : Fin 2 → ℝ, p ∈ discreteSimplex (Fin 2) ∧ q ∈ discreteSimplex (Fin 2) ∧
      (∀ i, 0 < q i) ∧ p ≠ q ∧ 0 < discreteKLDivergence p q := by
  refine ⟨fun i ↦ if i = 0 then 1 else 0, fun _ ↦ (2 : ℝ)⁻¹, fin2Dirac0_mem,
    by simp [mem_discreteSimplex_iff], fun _ ↦ by norm_num, fun h ↦ ?_, ?_⟩
  · have h0 := congrFun h 0; norm_num at h0
  · rw [discreteKLDivergence_def, Fin.sum_univ_two]
    simp only [↓reduceIte, one_ne_zero, one_mul, zero_mul, add_zero, div_inv_eq_mul]
    exact Real.log_pos (by norm_num)

/-- Explicit `[Nontrivial]` `N = 1`, `S _ = Fin 2`, `A _ _ = Fin 2` congestion MFG equilibrium
witness with a **degenerate** initial distribution (`M₀ 1 = 0`), verifying existence and
uniqueness without strict positivity of `M_t(x)`. -/
theorem existsUnique_fin2_congestion_equilibrium :
    let M₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let Mstar : DiscreteFlow (N := 1) (fun _ ↦ Fin 2) :=
      fun t x ↦ if t = 0 then M₀ x else (2 : ℝ)⁻¹
    Mstar 0 1 = 0 ∧ IsDiscreteFlow Mstar ∧
      markovEntropicBestResponse (S := fun _ : Fin 2 ↦ Fin 2) (A := fun _ _ ↦ Fin 2)
        (fun _ _ a y ↦ if y = a then 1 else 0) (fun _ μ x _ ↦ (0 : ℝ) + μ x) (fun μ x ↦ μ x)
        1 M₀ Mstar = Mstar ∧
      ∀ M' : DiscreteFlow (N := 1) (fun _ ↦ Fin 2),
        markovEntropicBestResponse (S := fun _ : Fin 2 ↦ Fin 2) (A := fun _ _ ↦ Fin 2)
          (fun _ _ a y ↦ if y = a then 1 else 0) (fun _ μ x _ ↦ (0 : ℝ) + μ x) (fun μ x ↦ μ x)
          1 M₀ M' = M' → M' = Mstar := by
  let M₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let Mstar : DiscreteFlow (N := 1) (fun _ ↦ Fin 2) :=
    fun t x ↦ if t = 0 then M₀ x else (2 : ℝ)⁻¹
  have hflow : IsDiscreteFlow Mstar := fun t ↦ by
    fin_cases t
    · exact fin2Dirac0_mem
    · change (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹) ∈ discreteSimplex (Fin 2)
      simp [mem_discreteSimplex_iff]
  have hfix : markovEntropicBestResponse (S := fun _ : Fin 2 ↦ Fin 2) (A := fun _ _ ↦ Fin 2)
      (fun _ _ a y ↦ if y = a then 1 else 0) (fun _ μ x _ ↦ (0 : ℝ) + μ x) (fun μ x ↦ μ x)
      1 M₀ Mstar = Mstar := by
    funext t y
    fin_cases t
    · simp [Mstar, markovEntropicBestResponse_zero]
    · change markovEntropicBestResponse (S := fun _ : Fin 2 ↦ Fin 2) (A := fun _ _ ↦ Fin 2)
        (fun _ _ a y ↦ if y = a then 1 else 0) (fun _ μ x _ ↦ (0 : ℝ) + μ x) (fun μ x ↦ μ x)
        1 M₀ Mstar 1 y = (2 : ℝ)⁻¹
      rw [fin2_br_one_eq_gibbs (fun μ x ↦ (0 : ℝ) + μ x) (fun μ x ↦ μ x) Mstar y]
      have hM1 : Mstar 1 = fun _ ↦ (2 : ℝ)⁻¹ := by ext x; simp [Mstar]
      rw [hM1, gibbsPolicy_const]; norm_num
  have hmono : ∀ (μ ν : Fin 2 → ℝ), 0 ≤ ∑ x : Fin 2, (μ x - ν x) * (μ x - ν x) :=
    fun μ ν ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  refine ⟨by norm_num [Mstar, M₀], hflow, hfix, fun M' hfix' ↦ ?_⟩
  exact markovEntropicBestResponse_eq_of_lasryLions (S := fun _ : Fin 2 ↦ Fin 2)
    (A := fun _ _ ↦ Fin 2) (fun _ _ _ ↦ (0 : ℝ)) (fun _ μ x ↦ μ x) (fun μ x ↦ μ x)
    isMarkov_fin2Switch (fun _ μ ν _ _ ↦ hmono μ ν) (fun μ ν _ _ ↦ hmono μ ν)
    zero_lt_one fin2Dirac0_mem hfix' hfix

/-- **Sharpness counterexample**: dropping Lasry–Lions monotonicity breaks uniqueness even on
`N = 1`, `S _ = Fin 2`, `A _ _ = Fin 2` with `ε = 1`. Under the anti-monotone attraction cost
`g(μ)(y) = -4 * μ y`, the symmetric equilibrium `(1/2, 1/2)` coexists with an asymmetric
equilibrium `(p*, 1 - p*)` with `p* ∈ [3/4, 1]`. -/
theorem exists_distinct_fin2_attraction_equilibria :
    let M₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    ∃ M₁ M₂ : DiscreteFlow (N := 1) (fun _ ↦ Fin 2),
      IsDiscreteFlow M₁ ∧ IsDiscreteFlow M₂ ∧ M₁ ≠ M₂ ∧
      markovEntropicBestResponse (S := fun _ : Fin 2 ↦ Fin 2) (A := fun _ _ ↦ Fin 2)
        (fun _ _ a y ↦ if y = a then 1 else 0) (fun _ _ _ _ ↦ 0) (fun μ x ↦ -4 * μ x)
        1 M₀ M₁ = M₁ ∧
      markovEntropicBestResponse (S := fun _ : Fin 2 ↦ Fin 2) (A := fun _ _ ↦ Fin 2)
        (fun _ _ a y ↦ if y = a then 1 else 0) (fun _ _ _ _ ↦ 0) (fun μ x ↦ -4 * μ x)
        1 M₀ M₂ = M₂ := by
  let M₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let mkFlow : ℝ → DiscreteFlow (N := 1) (fun _ ↦ Fin 2) := fun p t x ↦
    if t = 0 then M₀ x else if x = 0 then p else 1 - p
  have hmk_flow (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsDiscreteFlow (mkFlow p) := fun t ↦ by
    fin_cases t
    · exact fin2Dirac0_mem
    · change (fun x : Fin 2 ↦ if x = 0 then p else 1 - p) ∈ discreteSimplex (Fin 2)
      rw [mem_discreteSimplex_iff]
      exact ⟨fun x ↦ by fin_cases x <;> dsimp <;> linarith, by simp [Fin.sum_univ_two]⟩
  have hbr_eval (p : ℝ) :
      markovEntropicBestResponse (S := fun _ : Fin 2 ↦ Fin 2) (A := fun _ _ ↦ Fin 2)
        (fun _ _ a y ↦ if y = a then 1 else 0) (fun _ _ _ _ ↦ 0) (fun μ x ↦ -4 * μ x)
        1 M₀ (mkFlow p) 1 0 = Real.exp (4 * p) / (Real.exp (4 * p) + Real.exp (4 * (1 - p))) := by
    rw [fin2_br_one_eq_gibbs (fun _ _ ↦ 0) (fun μ x ↦ -4 * μ x) (mkFlow p) 0,
      gibbsPolicy_apply, Fin.sum_univ_two]
    have h0 : mkFlow p 1 0 = p := by simp [mkFlow]
    have h1 : mkFlow p 1 1 = 1 - p := by simp [mkFlow]
    rw [h0, h1]; norm_num
  have hbr_eq_mk (p : ℝ)
      (hp : Real.exp (4 * p) / (Real.exp (4 * p) + Real.exp (4 * (1 - p))) = p) :
      markovEntropicBestResponse (S := fun _ : Fin 2 ↦ Fin 2) (A := fun _ _ ↦ Fin 2)
        (fun _ _ a y ↦ if y = a then 1 else 0) (fun _ _ _ _ ↦ 0) (fun μ x ↦ -4 * μ x)
        1 M₀ (mkFlow p) = mkFlow p := by
    have hflow := isDiscreteFlow_markovEntropicBestResponse isMarkov_fin2Switch
      (fun _ _ _ _ ↦ 0) (fun μ x ↦ -4 * μ x) 1 fin2Dirac0_mem (mkFlow p)
    funext t y
    fin_cases t
    · simp [mkFlow, markovEntropicBestResponse_zero]
    · fin_cases y
      · simpa [mkFlow] using (hbr_eval p).trans hp
      · have hsum := hflow.sum_eq_one 1
        rw [Fin.sum_univ_two, (hbr_eval p).trans hp] at hsum
        dsimp [mkFlow]; linarith
  have hsym := hbr_eq_mk (1 / 2) (by
    have hpos : Real.exp 2 ≠ 0 := (Real.exp_pos 2).ne'
    have h4 : (4 : ℝ) * (1 / 2) = 2 := by norm_num
    have h4' : (4 : ℝ) * (1 - 1 / 2) = 2 := by norm_num
    rw [h4, h4']; field_simp [hpos]; ring)
  let φ : ℝ → ℝ := fun p ↦ Real.exp (4 * p) / (Real.exp (4 * p) + Real.exp (4 * (1 - p))) - p
  have hφ_cont : ContinuousOn φ (Set.Icc (3 / 4 : ℝ) 1) :=
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).div
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).add
        (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))))
      fun _ ↦ (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne').sub continuous_id).continuousOn
  have hφ_1 : φ 1 ≤ 0 := by
    dsimp only [φ]
    rw [sub_nonpos, div_le_one (add_pos (Real.exp_pos _) (Real.exp_pos _))]
    linarith [Real.exp_pos (4 * (1 - 1 : ℝ))]
  have hφ_34 : 0 ≤ φ (3 / 4) := by
    dsimp only [φ]
    rw [sub_nonneg, le_div_iff₀ (add_pos (Real.exp_pos _) (Real.exp_pos _))]
    have he1 : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
    have he3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have h4a : (4 : ℝ) * (3 / 4) = 3 := by norm_num
    have h4b : (4 : ℝ) * (1 - 3 / 4) = 1 := by norm_num
    rw [h4a, h4b]
    have he2 : (4 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
    have hmul : 3 * Real.exp 1 < Real.exp 3 := by rw [he3]; nlinarith [Real.exp_pos (1 : ℝ)]
    linarith
  obtain ⟨pstar, ⟨hp_lo, hp_hi⟩, hφ_zero⟩ := intermediate_value_Icc' (by norm_num : (3 / 4 : ℝ) ≤ 1)
    hφ_cont ⟨hφ_1, hφ_34⟩
  refine ⟨mkFlow (1 / 2), mkFlow pstar, hmk_flow (1 / 2) (by norm_num) (by norm_num),
    hmk_flow pstar (by linarith) hp_hi, fun heq ↦ ?_, hsym,
    hbr_eq_mk pstar (sub_eq_zero.mp hφ_zero)⟩
  have hval := congrFun (congrFun heq 1) 0
  simp only [mkFlow, one_ne_zero, ↓reduceIte] at hval; linarith

end Witnesses

end PaperLib.ProbabilityTheory
