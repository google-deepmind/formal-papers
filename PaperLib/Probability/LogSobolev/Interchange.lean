module

public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
public import PaperLib.Probability.LogSobolev.Entropy
public import PaperLib.Probability.MarkovChain.DisjointDecomposition

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Interchange Process Dirichlet Form and Modified Logarithmic Sobolev Inequality

This module develops the discrete interchange process on the symmetric group $\mathfrak{S}_n =
\mathrm{Perm}(\mathrm{Fin}\,n)$ equipped with its uniform probability measure
`Equiv.Perm.uniformMeasure (Fin n)`:

1. **Interchange transition matrix, generator, and Dirichlet form**: the reversible stochastic
   transition matrix `Equiv.Perm.interchangeTransitionMatrix`, the generator
   `Equiv.Perm.interchangeGenerator` ($L f(\sigma) = (P f)(\sigma) - f(\sigma) =
   \frac{1}{n(n-1)} \sum_{i,j} (f(\sigma \tau_{ij}) - f(\sigma))$), the symmetric Dirichlet form
   `Equiv.Perm.interchangeDirichletForm` ($\mathcal{E}_{\mathfrak{S}_n}(f, g) =
   \frac{1}{2n(n-1)} \mathbb{E}\sum_{i,j} (f(\sigma \tau_{ij}) - f(\sigma))(g(\sigma \tau_{ij}) -
   g(\sigma))$), its identification with the canonical Markov-chain `Matrix.dirichletForm` /
   `Matrix.dirichletEnergy`, upper-triangular simplification, and the positive-part reversibility
   identity for monotone pairs (`interchangeDirichletForm_eq_posPart_of_antitone` / `monotone`).
2. **Joint convexity of the symmetric logarithmic divergence**:
   $\Phi(u, v) = (u - v)(\log u - \log v) = \mathrm{entropyDefect}\,u\,v +
   \mathrm{entropyDefect}\,v\,u$ on $(0, \infty)^2$, proved without calculus via Fenchel duality
   for `MeasureTheory.entropyDefect` (`entropyDefect_weighted_sum_le`).
3. **Modified logarithmic Sobolev inequality for the interchange process**:
   For $n \ge 2$ and every strictly positive observable $f : \mathrm{Perm}(\mathrm{Fin}\,n) \to
   \mathbb{R}$,
   $\frac{1}{n - 1} \mathrm{Ent}_{\pi_n}(f) \le \mathcal{E}_{\mathfrak{S}_n}(f, \log f)$
   (Gao–Quastel / Bobkov–Tetali). Proved unconditionally under standard Lean axioms by induction on
   $n$ via coordinatewise conditioning on $\sigma(r) = k$, the fiber equivalence
   $\mathrm{Perm}(\mathrm{Fin}\,(n - 1)) \simeq \{\sigma : \sigma(r) = k\}$, marginal entropy
   domination via concavity of $\log$, and the transposition bijection
   $\sigma \mapsto \sigma \tau_{r, \sigma^{-1}(l)}$ between fibers.
4. **Edge cases and concrete witness**: vanishing statements for $n = 0, 1$, explicit
   exponential-tilt corollary (`entropy_exp_le_interchange_posPart`), and a nontrivial verified
   instance on `Equiv.Perm (Fin 3)` with strict positivity on both sides.

## Main declarations

* `Equiv.Perm.interchangeTransitionMatrix`, `Equiv.Perm.interchangeTransitionMatrix_apply`,
  `Equiv.Perm.isStochasticMatrix_interchangeTransitionMatrix`,
  `Equiv.Perm.isReversibleMeasure_interchangeTransitionMatrix`
* `Equiv.Perm.interchangeGenerator`, `Equiv.Perm.interchangeGenerator_def`,
  `Equiv.Perm.interchangeGenerator_eq_mulVec_sub`, `Equiv.Perm.interchangeGenerator_eq_sum_lt`
* `Equiv.Perm.interchangeDirichletForm`, `Equiv.Perm.interchangeDirichletForm_def`,
  `Equiv.Perm.interchangeDirichletForm_eq_matrix_dirichletForm`,
  `Equiv.Perm.interchangeDirichletForm_self_eq_matrix_dirichletEnergy`,
  `Equiv.Perm.interchangeDirichletForm_comm`,
  `Equiv.Perm.interchangeDirichletForm_eq_sum_lt`,
  `Equiv.Perm.interchangeDirichletForm_eq_neg_integral_mul_generator`,
  `Equiv.Perm.interchangeDirichletForm_eq_posPart_of_antitone`,
  `Equiv.Perm.interchangeDirichletForm_eq_posPart_of_monotone`
* `Equiv.Perm.symLogDiff`, `Equiv.Perm.symLogDiff_def`, `Equiv.Perm.symLogDiff_nonneg`,
  `Equiv.Perm.symLogDiff_weighted_sum_le`
* `Equiv.Perm.entropy_uniformMeasure_le_interchangeDirichletForm`,
  `Equiv.Perm.inv_sub_one_mul_entropy_le_interchangeDirichletForm`,
  `Equiv.Perm.entropy_exp_le_interchange_posPart`
* `Equiv.Perm.interchange_logSobolev_zero`, `Equiv.Perm.interchange_logSobolev_one`,
  `Equiv.Perm.exists_interchange_logSobolev_witness_fin3`

## References

* Bartłomiej Polaczyk, *Concentration bounds for sampling without replacement and Hoeffding
  statistics*, arXiv:2301.03096 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset MeasureTheory Real
open scoped BigOperators Matrix

namespace Equiv.Perm

section GeneratorAndDirichletForm

private lemma sum_swap_mulRight {n : ℕ} (f : Perm (Fin n) → ℝ) (i j : Fin n) :
    ∑ σ : Perm (Fin n), f (σ * swap i j) = ∑ σ : Perm (Fin n), f σ :=
  Equiv.sum_comp (Equiv.mulRight (swap i j)) f

private lemma swap_inv_self {α : Type*} [DecidableEq α] (i j : α) :
    (swap i j)⁻¹ = swap i j := by
  ext x
  by_cases hi : x = i <;> by_cases hj : x = j <;> simp [hi, hj, swap_apply_def]

private lemma sum_fin_eq_two_mul_sum_lt {n : ℕ} (F : Fin n → Fin n → ℝ)
    (hdiag : ∀ i, F i i = 0) (hsym : ∀ i j, F i j = F j i) :
    ∑ i : Fin n, ∑ j : Fin n, F i j =
      2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), F i j := by
  have hrow : ∀ i : Fin n, ∑ j : Fin n, F i j =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), F i j) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), F i j := fun i ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ i < j)]
    congr 1
    have hge : Finset.univ.filter (fun j : Fin n ↦ ¬ i < j) =
        insert i (Finset.univ.filter (fun j : Fin n ↦ j < i)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_lt]
      omega
    rw [hge, Finset.sum_insert (by simp), hdiag, zero_add]
  simp_rw [hrow, Finset.sum_add_distrib]
  have hrev : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), F i j) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), F i j := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun p hp ↦ by simpa using hp)
      (fun ⟨a, b⟩ _ ⟨c, d⟩ _ h ↦ ?_)
      (fun q hq ↦ ⟨⟨q.2, q.1⟩, by simpa using hq, rfl⟩) (fun p _ ↦ hsym p.1 p.2)
    simp only [Sigma.mk.inj_iff] at h
    exact Sigma.ext (eq_of_heq h.2) (heq_of_eq h.1)
  rw [hrev, two_mul]

/-- Transition matrix of the discrete interchange Markov chain on `Perm (Fin n)`
(the identity matrix for `n < 2`, and uniform over ordered distinct transpositions for
`n ≥ 2`). -/
noncomputable def interchangeTransitionMatrix (n : ℕ) :
    Matrix (Perm (Fin n)) (Perm (Fin n)) ℝ :=
  if n < 2 then 1
  else Matrix.of fun σ τ ↦
    ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, if σ * swap i j = τ then (1 : ℝ) else 0

/-- Entrywise evaluation of `Equiv.Perm.interchangeTransitionMatrix`. -/
theorem interchangeTransitionMatrix_apply (n : ℕ) (σ τ : Perm (Fin n)) :
    interchangeTransitionMatrix n σ τ =
      if n < 2 then (if σ = τ then 1 else 0)
      else ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, if σ * swap i j = τ then (1 : ℝ) else 0 := by
  by_cases hn : n < 2 <;> simp [interchangeTransitionMatrix, hn, Matrix.one_apply]

private lemma sum_interchangeTransitionMatrix_mul {n : ℕ} (hn : ¬ n < 2)
    (σ : Perm (Fin n)) (h : Perm (Fin n) → ℝ) :
    ∑ τ : Perm (Fin n), interchangeTransitionMatrix n σ τ * h τ =
      ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, h (σ * swap i j) := by
  simp only [interchangeTransitionMatrix_apply, hn, ↓reduceIte, mul_assoc]
  rw [← Finset.mul_sum]; congr 1
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm.trans
    (Finset.sum_congr rfl fun j _ ↦ by simp [ite_mul])

/-- `Equiv.Perm.interchangeTransitionMatrix n` is a row-stochastic Markov transition matrix. -/
theorem isStochasticMatrix_interchangeTransitionMatrix (n : ℕ) :
    ProbabilityTheory.IsStochasticMatrix (interchangeTransitionMatrix n) := by
  by_cases hn : n < 2
  · have h1 : interchangeTransitionMatrix n = 1 := by simp [interchangeTransitionMatrix, hn]
    rw [h1]; exact ProbabilityTheory.isStochasticMatrix_one
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hpos : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
    rw [ProbabilityTheory.isStochasticMatrix_iff]
    refine ⟨fun σ τ ↦ ?_, fun σ ↦ ?_⟩
    · simp only [interchangeTransitionMatrix_apply, hn, ↓reduceIte]
      exact mul_nonneg (inv_nonneg.mpr hpos.le)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
    · have h1 := sum_interchangeTransitionMatrix_mul hn σ (fun _ ↦ 1)
      simp only [mul_one, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      rw [h1, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, inv_mul_cancel₀ hpos.ne']

/-- The uniform distribution on `Perm (Fin n)` is reversible for
`Equiv.Perm.interchangeTransitionMatrix n`. -/
theorem isReversibleMeasure_interchangeTransitionMatrix (n : ℕ) :
    ProbabilityTheory.IsReversibleMeasure (interchangeTransitionMatrix n)
      (fun _ ↦ (Fintype.card (Perm (Fin n)) : ℝ)⁻¹) := by
  rw [ProbabilityTheory.isReversibleMeasure_iff]; intro σ τ; congr 1
  by_cases hn : n < 2
  · simp [interchangeTransitionMatrix_apply, hn, eq_comm]
  · simp only [interchangeTransitionMatrix_apply, hn, ↓reduceIte]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hiff : σ * swap i j = τ ↔ τ * swap i j = σ :=
      ⟨fun h ↦ by rw [← h, mul_assoc, swap_mul_self, mul_one],
       fun h ↦ by rw [← h, mul_assoc, swap_mul_self, mul_one]⟩
    simp [hiff]

/-- The discrete interchange process generator acting on `f : Perm (Fin n) → ℝ`:
`(L f)(σ) = (1 / (n * (n - 1))) * ∑ i, ∑ j, (f (σ * swap i j) - f σ)`. -/
@[expose] noncomputable def interchangeGenerator {n : ℕ} (f : Perm (Fin n) → ℝ)
    (σ : Perm (Fin n)) : ℝ :=
  ((n : ℝ) * ((n : ℝ) - 1))⁻¹ * ∑ i : Fin n, ∑ j : Fin n, (f (σ * swap i j) - f σ)

/-- Definitional unfolding of `Equiv.Perm.interchangeGenerator`. -/
lemma interchangeGenerator_def {n : ℕ} (f : Perm (Fin n) → ℝ) (σ : Perm (Fin n)) :
    interchangeGenerator f σ =
      ((n : ℝ) * ((n : ℝ) - 1))⁻¹ * ∑ i : Fin n, ∑ j : Fin n, (f (σ * swap i j) - f σ) :=
  rfl

/-- Application lemma for `Equiv.Perm.interchangeGenerator`. -/
@[simp]
lemma interchangeGenerator_apply {n : ℕ} (f : Perm (Fin n) → ℝ) (σ : Perm (Fin n)) :
    interchangeGenerator f σ =
      ((n : ℝ) * ((n : ℝ) - 1))⁻¹ * ∑ i : Fin n, ∑ j : Fin n, (f (σ * swap i j) - f σ) :=
  rfl

/-- The interchange generator is the discrete Markov generator `P - I` of
`Equiv.Perm.interchangeTransitionMatrix n`. -/
theorem interchangeGenerator_eq_mulVec_sub {n : ℕ} (f : Perm (Fin n) → ℝ) (σ : Perm (Fin n)) :
    interchangeGenerator f σ = (interchangeTransitionMatrix n *ᵥ f) σ - f σ := by
  by_cases hn : n < 2
  · have hzero : (n : ℝ) * ((n : ℝ) - 1) = 0 := by
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> norm_num
    simp [interchangeTransitionMatrix, hn, hzero]
  · have hrow := ((ProbabilityTheory.isStochasticMatrix_iff _).mp
      (isStochasticMatrix_interchangeTransitionMatrix n)).2 σ
    have hsub : (interchangeTransitionMatrix n *ᵥ f) σ - f σ =
        ∑ τ : Perm (Fin n), interchangeTransitionMatrix n σ τ * (f τ - f σ) := by
      simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hrow, one_mul]
    rw [hsub, sum_interchangeTransitionMatrix_mul hn σ (fun τ ↦ f τ - f σ),
      interchangeGenerator_def]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; simp [swap_self, ← Equiv.Perm.one_def]

/-- Upper-triangular `i < j` form of the interchange process generator:
`(L f)(σ) = (2 / (n * (n - 1))) * ∑ i, ∑ j with i < j, (f (σ * swap i j) - f σ)`. -/
theorem interchangeGenerator_eq_sum_lt {n : ℕ} (f : Perm (Fin n) → ℝ) (σ : Perm (Fin n)) :
    interchangeGenerator f σ =
      (2 / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          (f (σ * swap i j) - f σ) := by
  rw [interchangeGenerator_def, sum_fin_eq_two_mul_sum_lt _
    (fun i ↦ by simp [swap_self, ← Equiv.Perm.one_def]) (fun i j ↦ by rw [Equiv.swap_comm])]
  ring

/-- The symmetric Dirichlet form of the interchange process on `Perm (Fin n)`:
`E(f, g) = (1 / (2 * n * (n - 1))) * E_σ [∑ i, ∑ j, (f (σ * swap i j) - f σ) *
(g (σ * swap i j) - g σ)]`. -/
@[expose] noncomputable def interchangeDirichletForm {n : ℕ}
    [MeasurableSpace (Perm (Fin n))] (f g : Perm (Fin n) → ℝ) : ℝ :=
  (2 * ((n : ℝ) * ((n : ℝ) - 1)))⁻¹ *
    ∫ σ : Perm (Fin n),
      ∑ i : Fin n, ∑ j : Fin n, (f (σ * swap i j) - f σ) * (g (σ * swap i j) - g σ)
      ∂uniformMeasure (Fin n)

/-- Definitional unfolding of `Equiv.Perm.interchangeDirichletForm`. -/
lemma interchangeDirichletForm_def {n : ℕ}
    [MeasurableSpace (Perm (Fin n))] (f g : Perm (Fin n) → ℝ) :
    interchangeDirichletForm f g =
      (2 * ((n : ℝ) * ((n : ℝ) - 1)))⁻¹ *
        ∫ σ : Perm (Fin n),
          ∑ i : Fin n, ∑ j : Fin n, (f (σ * swap i j) - f σ) * (g (σ * swap i j) - g σ)
          ∂uniformMeasure (Fin n) := rfl

/-- Application lemma for `Equiv.Perm.interchangeDirichletForm`. -/
@[simp]
lemma interchangeDirichletForm_apply {n : ℕ}
    [MeasurableSpace (Perm (Fin n))] (f g : Perm (Fin n) → ℝ) :
    interchangeDirichletForm f g =
      (2 * ((n : ℝ) * ((n : ℝ) - 1)))⁻¹ *
        ∫ σ : Perm (Fin n),
          ∑ i : Fin n, ∑ j : Fin n, (f (σ * swap i j) - f σ) * (g (σ * swap i j) - g σ)
          ∂uniformMeasure (Fin n) := rfl

/-- Identification of `Equiv.Perm.interchangeDirichletForm` with the canonical Markov-chain
Dirichlet form `Matrix.dirichletForm` of `Equiv.Perm.interchangeTransitionMatrix n` with respect
to the uniform distribution on `Perm (Fin n)`. -/
theorem interchangeDirichletForm_eq_matrix_dirichletForm {n : ℕ}
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (f g : Perm (Fin n) → ℝ) :
    interchangeDirichletForm f g =
      (interchangeTransitionMatrix n).dirichletForm
        (fun _ ↦ (Fintype.card (Perm (Fin n)) : ℝ)⁻¹) f g := by
  rw [Matrix.dirichletForm_eq_half_sum_mul_sub
    (isStochasticMatrix_interchangeTransitionMatrix n)
    (isReversibleMeasure_interchangeTransitionMatrix n)]
  by_cases hn : n < 2
  · have hzero : (n : ℝ) * ((n : ℝ) - 1) = 0 := by
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> norm_num
    rw [interchangeDirichletForm_def, hzero, mul_zero, inv_zero, zero_mul]
    symm
    refine mul_eq_zero_of_right _
      (Finset.sum_eq_zero fun σ _ ↦ Finset.sum_eq_zero fun τ _ ↦ ?_)
    simp only [interchangeTransitionMatrix_apply, hn, ↓reduceIte]
    by_cases hστ : σ = τ <;> simp [hστ]
  · rw [interchangeDirichletForm_def, integral_uniformMeasure, smul_eq_mul, Fintype.card_perm,
      one_div, mul_inv]
    have hσ : ∀ σ : Perm (Fin n),
        ∑ τ : Perm (Fin n), interchangeTransitionMatrix n σ τ * ((f σ - f τ) * (g σ - g τ)) =
          ((n : ℝ) * ((n : ℝ) - 1))⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
            (f (σ * swap i j) - f σ) * (g (σ * swap i j) - g σ) := fun σ ↦ by
      rw [sum_interchangeTransitionMatrix_mul hn]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [swap_self, ← Equiv.Perm.one_def, mul_one, sub_self, mul_zero, zero_add]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [mul_assoc, ← Finset.mul_sum, hσ, ← Finset.mul_sum]; ring

/-- Identification of the diagonal interchange Dirichlet form with the canonical Markov-chain
Dirichlet energy `Matrix.dirichletEnergy` of `Equiv.Perm.interchangeTransitionMatrix n`. -/
theorem interchangeDirichletForm_self_eq_matrix_dirichletEnergy {n : ℕ}
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (f : Perm (Fin n) → ℝ) :
    interchangeDirichletForm f f =
      (interchangeTransitionMatrix n).dirichletEnergy
        (fun _ ↦ (Fintype.card (Perm (Fin n)) : ℝ)⁻¹) f := by
  rw [Matrix.dirichletEnergy_def, interchangeDirichletForm_eq_matrix_dirichletForm]

/-- Symmetry of the interchange Dirichlet form: `E(f, g) = E(g, f)`. -/
theorem interchangeDirichletForm_comm {n : ℕ}
    [MeasurableSpace (Perm (Fin n))] (f g : Perm (Fin n) → ℝ) :
    interchangeDirichletForm f g = interchangeDirichletForm g f := by
  simp only [interchangeDirichletForm_def]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun σ ↦ ?_)
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Upper-triangular `i < j` form of the interchange Dirichlet form:
`E(f, g) = (n * (n - 1))⁻¹ * E_σ [∑ i, ∑ j with i < j, (g (σ * swap i j) - g σ) *
(f (σ * swap i j) - f σ)]`. -/
theorem interchangeDirichletForm_eq_sum_lt {n : ℕ}
    [MeasurableSpace (Perm (Fin n))] (f g : Perm (Fin n) → ℝ) :
    interchangeDirichletForm f g =
      ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
        ∫ σ : Perm (Fin n),
          ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
            (g (σ * swap i j) - g σ) * (f (σ * swap i j) - f σ)
          ∂uniformMeasure (Fin n) := by
  rw [interchangeDirichletForm_def]
  have hsum : ∀ σ : Perm (Fin n),
      (∑ i : Fin n, ∑ j : Fin n, (f (σ * swap i j) - f σ) * (g (σ * swap i j) - g σ)) =
        2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          (g (σ * swap i j) - g σ) * (f (σ * swap i j) - f σ) := fun σ ↦ by
    rw [sum_fin_eq_two_mul_sum_lt _ (fun i ↦ by simp [swap_self, ← Equiv.Perm.one_def])
      (fun i j ↦ by rw [Equiv.swap_comm])]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  simp_rw [hsum, integral_const_mul]
  rw [mul_inv, ← mul_assoc, mul_comm _ (2 : ℝ), ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]

/-- Integration-by-parts (symmetry of the generator) identity:
`E(f, g) = - ∫ σ, g σ * L f σ ∂(uniformMeasure (Fin n))`. -/
theorem interchangeDirichletForm_eq_neg_integral_mul_generator {n : ℕ}
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (f g : Perm (Fin n) → ℝ) :
    interchangeDirichletForm f g =
      -(∫ σ : Perm (Fin n), g σ * interchangeGenerator f σ ∂uniformMeasure (Fin n)) := by
  rw [interchangeDirichletForm_eq_matrix_dirichletForm,
    Matrix.dirichletForm_symm (isReversibleMeasure_interchangeTransitionMatrix n),
    Matrix.dirichletForm_def, ProbabilityTheory.l2Inner_def,
    integral_uniformMeasure, smul_eq_mul, ← Finset.mul_sum, ← mul_neg, ← Finset.sum_neg_distrib,
    Fintype.card_perm]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Pi.sub_apply, interchangeGenerator_eq_mulVec_sub]
  ring

/-- Positive-part reversibility identity for the interchange Dirichlet form when `f` and `g` are
antitone with respect to the same real ordering (`g x ≤ g y → f x ≤ f y`):
`E(f, g) = (n * (n - 1))⁻¹ * E_σ [∑ i, ∑ j, max (g (σ * swap i j) - g σ) 0 *
max (f (σ * swap i j) - f σ) 0]`. -/
theorem interchangeDirichletForm_eq_posPart_of_antitone {n : ℕ}
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (f g : Perm (Fin n) → ℝ) (hmono : ∀ σ τ, g σ ≤ g τ → f σ ≤ f τ) :
    interchangeDirichletForm f g =
      ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
        ∫ σ : Perm (Fin n),
          ∑ i : Fin n, ∑ j : Fin n,
            max (g (σ * swap i j) - g σ) 0 * max (f (σ * swap i j) - f σ) 0
          ∂uniformMeasure (Fin n) := by
  rw [interchangeDirichletForm_def, integral_uniformMeasure, integral_uniformMeasure,
    smul_eq_mul, smul_eq_mul]
  have hpair : ∀ i j : Fin n,
      ∑ σ : Perm (Fin n), (f (σ * swap i j) - f σ) * (g (σ * swap i j) - g σ) =
        2 * ∑ σ : Perm (Fin n),
          max (g (σ * swap i j) - g σ) 0 * max (f (σ * swap i j) - f σ) 0 := by
    intro i j
    have hsplit : ∀ σ : Perm (Fin n),
        (f (σ * swap i j) - f σ) * (g (σ * swap i j) - g σ) =
          max (g (σ * swap i j) - g σ) 0 * max (f (σ * swap i j) - f σ) 0 +
            max (g σ - g (σ * swap i j)) 0 * max (f σ - f (σ * swap i j)) 0 := by
      intro σ
      rcases le_total (g σ) (g (σ * swap i j)) with h | h
      · have hf := hmono σ (σ * swap i j) h
        rw [max_eq_left (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr hf),
          max_eq_right (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr hf)]
        ring
      · have hf := hmono (σ * swap i j) σ h
        rw [max_eq_right (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr hf),
          max_eq_left (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr hf)]
        ring
    have hrev :
        ∑ σ : Perm (Fin n),
            max (g σ - g (σ * swap i j)) 0 * max (f σ - f (σ * swap i j)) 0 =
          ∑ σ : Perm (Fin n),
            max (g (σ * swap i j) - g σ) 0 * max (f (σ * swap i j) - f σ) 0 := by
      rw [← sum_swap_mulRight
        (fun σ ↦ max (g (σ * swap i j) - g σ) 0 * max (f (σ * swap i j) - f σ) 0) i j]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [mul_assoc, swap_mul_self, mul_one]
    rw [Finset.sum_congr rfl fun σ _ ↦ hsplit σ, Finset.sum_add_distrib, hrev, two_mul]
  have hcomm : ∀ F : Perm (Fin n) → Fin n → Fin n → ℝ,
      ∑ σ : Perm (Fin n), ∑ i : Fin n, ∑ j : Fin n, F σ i j =
        ∑ i : Fin n, ∑ j : Fin n, ∑ σ : Perm (Fin n), F σ i j := fun F ↦ by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hcomm, hcomm]
  simp_rw [hpair, ← Finset.mul_sum]
  rw [mul_inv]
  ring

/-- Reversibility positive-part formula for `E(f, g)` when `f σ = φ (g σ)` for a monotone real
function `φ : ℝ → ℝ`. -/
theorem interchangeDirichletForm_eq_posPart_of_monotone {n : ℕ}
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (g : Perm (Fin n) → ℝ) {φ : ℝ → ℝ} (hφ : Monotone φ) :
    interchangeDirichletForm (fun σ ↦ φ (g σ)) g =
      ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
        ∫ σ : Perm (Fin n),
          ∑ i : Fin n, ∑ j : Fin n,
            max (g (σ * swap i j) - g σ) 0 * max (φ (g (σ * swap i j)) - φ (g σ)) 0
          ∂uniformMeasure (Fin n) :=
  interchangeDirichletForm_eq_posPart_of_antitone (fun σ ↦ φ (g σ)) g fun _ _ h ↦ hφ h

end GeneratorAndDirichletForm

section SymLogDiff

/-- Symmetric logarithmic divergence `symLogDiff u v = (u - v) * (log u - log v)` on `ℝ × ℝ`. -/
@[expose] noncomputable def symLogDiff (u v : ℝ) : ℝ :=
  (u - v) * (Real.log u - Real.log v)

/-- Definitional unfolding of `Equiv.Perm.symLogDiff`. -/
lemma symLogDiff_def (u v : ℝ) :
    symLogDiff u v = (u - v) * (Real.log u - Real.log v) :=
  rfl

/-- Application lemma for `Equiv.Perm.symLogDiff`. -/
@[simp]
lemma symLogDiff_apply (u v : ℝ) :
    symLogDiff u v = (u - v) * (Real.log u - Real.log v) :=
  rfl

/-- `symLogDiff u v` vanishes on the diagonal. -/
lemma symLogDiff_self (u : ℝ) : symLogDiff u u = 0 := by
  simp [symLogDiff]

/-- `symLogDiff` is symmetric in its two arguments. -/
lemma symLogDiff_comm (u v : ℝ) : symLogDiff u v = symLogDiff v u := by
  simp only [symLogDiff]
  ring

/-- `symLogDiff u v` is nonnegative for positive arguments `0 < u`, `0 < v`. -/
lemma symLogDiff_nonneg {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 ≤ symLogDiff u v := by
  rw [symLogDiff_def]
  rcases le_total u v with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
      (sub_nonpos.mpr (Real.log_le_log hu h))
  · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (Real.log_le_log hv h))

/-- Decomposition of `symLogDiff u v` as the symmetrized relative-entropy defect
`entropyDefect u v + entropyDefect v u` for `u, v : ℝ`. -/
lemma symLogDiff_eq_entropyDefect_add {u v : ℝ} :
    symLogDiff u v = entropyDefect u v + entropyDefect v u := by
  simp only [symLogDiff, entropyDefect_apply]
  ring

private lemma linear_le_entropyDefect {u v t : ℝ} (hu : 0 < u) (hv : 0 < v) :
    v * t - u * (Real.exp t - 1) ≤ entropyDefect u v := by
  have hdef := entropyDefect_nonneg (t := u * Real.exp t) (x := v) (mul_pos hu (Real.exp_pos t))
    hv.le
  rw [entropyDefect_apply, Real.log_mul hu.ne' (Real.exp_pos t).ne', Real.log_exp] at hdef
  rw [entropyDefect_apply]
  nlinarith

private lemma entropyDefect_eq_linear_at {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    entropyDefect u v = v * Real.log (v / u) - u * (Real.exp (Real.log (v / u)) - 1) := by
  rw [Real.exp_log (div_pos hv hu), Real.log_div hv.ne' hu.ne', entropyDefect_apply]
  field_simp [hu.ne']
  ring

/-- **Joint convexity of `entropyDefect`** on `(0, ∞) × (0, ∞)` for normalized nonnegative
weights. -/
theorem entropyDefect_weighted_sum_le {ι : Type*} (s : Finset ι) (w u v : ι → ℝ)
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hu_pos : ∀ i ∈ s, 0 < u i) (hv_pos : ∀ i ∈ s, 0 < v i) :
    entropyDefect (∑ i ∈ s, w i * u i) (∑ i ∈ s, w i * v i) ≤
      ∑ i ∈ s, w i * entropyDefect (u i) (v i) := by
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · simp at hw_sum
  have hU_pos : 0 < ∑ i ∈ s, w i * u i := by
    have hex : ∃ i₀ ∈ s, 0 < w i₀ := by
      by_contra h
      push Not at h
      have h0 : ∑ i ∈ s, w i = 0 := Finset.sum_eq_zero fun i hi ↦ le_antisymm (h i hi) (hw_nn i hi)
      linarith
    obtain ⟨i₀, hi₀, hw₀⟩ := hex
    exact lt_of_lt_of_le (mul_pos hw₀ (hu_pos i₀ hi₀))
      (Finset.single_le_sum (fun i hi ↦ mul_nonneg (hw_nn i hi) (hu_pos i hi).le) hi₀)
  have hV_pos : 0 < ∑ i ∈ s, w i * v i := by
    have hex : ∃ i₀ ∈ s, 0 < w i₀ := by
      by_contra h
      push Not at h
      have h0 : ∑ i ∈ s, w i = 0 := Finset.sum_eq_zero fun i hi ↦ le_antisymm (h i hi) (hw_nn i hi)
      linarith
    obtain ⟨i₀, hi₀, hw₀⟩ := hex
    exact lt_of_lt_of_le (mul_pos hw₀ (hv_pos i₀ hi₀))
      (Finset.single_le_sum (fun i hi ↦ mul_nonneg (hw_nn i hi) (hv_pos i hi).le) hi₀)
  let t : ℝ := Real.log ((∑ i ∈ s, w i * v i) / (∑ i ∈ s, w i * u i))
  calc
    entropyDefect (∑ i ∈ s, w i * u i) (∑ i ∈ s, w i * v i)
        = (∑ i ∈ s, w i * v i) * t - (∑ i ∈ s, w i * u i) * (Real.exp t - 1) :=
          entropyDefect_eq_linear_at hU_pos hV_pos
    _ = ∑ i ∈ s, w i * (v i * t - u i * (Real.exp t - 1)) := by
          simp_rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i ∈ s, w i * entropyDefect (u i) (v i) :=
          Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left (linear_le_entropyDefect (hu_pos i hi) (hv_pos i hi))
              (hw_nn i hi)

/-- **Joint convexity of `symLogDiff`** on `(0, ∞) × (0, ∞)` for normalized nonnegative weights. -/
theorem symLogDiff_weighted_sum_le {ι : Type*} (s : Finset ι) (w u v : ι → ℝ)
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hu_pos : ∀ i ∈ s, 0 < u i) (hv_pos : ∀ i ∈ s, 0 < v i) :
    symLogDiff (∑ i ∈ s, w i * u i) (∑ i ∈ s, w i * v i) ≤
      ∑ i ∈ s, w i * symLogDiff (u i) (v i) := by
  simp_rw [symLogDiff_eq_entropyDefect_add, mul_add, Finset.sum_add_distrib]
  exact add_le_add
    (entropyDefect_weighted_sum_le s w u v hw_nn hw_sum hu_pos hv_pos)
    (entropyDefect_weighted_sum_le s w v u hw_nn hw_sum hv_pos hu_pos)

end SymLogDiff

section ModifiedLogSobolev

private noncomputable def unifAvg {ι : Type*} [Fintype ι] (g : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, g i

private noncomputable def discEnt {ι : Type*} [Fintype ι] (g : ι → ℝ) : ℝ :=
  unifAvg (fun i ↦ g i * Real.log (g i)) - unifAvg g * Real.log (unifAvg g)

private lemma discEnt_eq_entropy_uniformMeasure {n : ℕ}
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (f : Perm (Fin n) → ℝ) :
    (uniformMeasure (Fin n)).entropy f = discEnt f := by
  rw [Measure.entropy_def, discEnt, unifAvg, unifAvg, integral_uniformMeasure,
    integral_uniformMeasure, smul_eq_mul, smul_eq_mul, Fintype.card_perm, Fintype.card_fin]

private lemma unifAvg_pos {ι : Type*} [Fintype ι] [Nonempty ι] {g : ι → ℝ}
    (hg : ∀ i : ι, 0 < g i) : 0 < unifAvg g := by
  rw [unifAvg]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    (Finset.sum_pos (fun i _ ↦ hg i) Finset.univ_nonempty)

private lemma discEnt_le_symLogDiff_complete {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : ι → ℝ) (hg : ∀ i : ι, 0 < g i) :
    discEnt g ≤ (2 * (Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ k : ι, ∑ l : ι, symLogDiff (g k) (g l) := by
  let N : ℝ := (Fintype.card ι : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hN_ne : N ≠ 0 := hN_pos.ne'
  have hjensen : N⁻¹ * ∑ l : ι, Real.log (g l) ≤ Real.log (unifAvg g) := by
    have hconc := StrictConcaveOn.concaveOn strictConcaveOn_log_Ioi
    have hm := ConcaveOn.le_map_sum hconc (t := (Finset.univ : Finset ι)) (w := fun _ ↦ N⁻¹)
      (p := g) (fun _ _ ↦ inv_nonneg.mpr hN_pos.le)
      (by simp [N, Finset.card_univ])
      (fun i _ ↦ hg i)
    simpa [smul_eq_mul, ← Finset.mul_sum, unifAvg, N] using hm
  have hmean_nn : 0 ≤ unifAvg g := (unifAvg_pos hg).le
  have hle1 : discEnt g ≤ unifAvg (fun k ↦ g k * Real.log (g k)) -
      unifAvg g * (N⁻¹ * ∑ l : ι, Real.log (g l)) := by
    rw [discEnt]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hjensen hmean_nn) _
  have heq_sum :
      unifAvg (fun k ↦ g k * Real.log (g k)) - unifAvg g * (N⁻¹ * ∑ l : ι, Real.log (g l)) =
        (2 * N ^ 2)⁻¹ * ∑ k : ι, ∑ l : ι, symLogDiff (g k) (g l) := by
    have h1 : unifAvg (fun k ↦ g k * Real.log (g k)) =
        (N ^ 2)⁻¹ * ∑ k : ι, ∑ _l : ι, g k * Real.log (g k) := by
      simp only [unifAvg, N, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      field_simp [hN_ne]
    have h2 : unifAvg g * (N⁻¹ * ∑ l : ι, Real.log (g l)) =
        (N ^ 2)⁻¹ * ∑ k : ι, ∑ l : ι, g k * Real.log (g l) := by
      simp only [unifAvg, N]
      calc
        N⁻¹ * (∑ k : ι, g k) * (N⁻¹ * ∑ l : ι, Real.log (g l))
            = (N ^ 2)⁻¹ * ((∑ k : ι, g k) * ∑ l : ι, Real.log (g l)) := by
              rw [sq, mul_inv]; ring
        _ = (N ^ 2)⁻¹ * ∑ k : ι, ∑ l : ι, g k * Real.log (g l) := by
              rw [Finset.sum_mul]
              congr 1
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.mul_sum]
    have h3 :
        ∑ k : ι, ∑ l : ι, symLogDiff (g k) (g l) =
          2 * ∑ k : ι, ∑ l : ι, (g k * Real.log (g k) - g k * Real.log (g l)) := by
      have hcomm :
          ∑ k : ι, ∑ l : ι, (g l * Real.log (g l) - g l * Real.log (g k)) =
            ∑ k : ι, ∑ l : ι, (g k * Real.log (g k) - g k * Real.log (g l)) :=
        Finset.sum_comm
      have hsub :
          ∑ k : ι, ∑ l : ι, symLogDiff (g k) (g l) =
            (∑ k : ι, ∑ l : ι, (g k * Real.log (g k) - g k * Real.log (g l))) +
              ∑ k : ι, ∑ l : ι, (g l * Real.log (g l) - g l * Real.log (g k)) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [symLogDiff]
        ring
      rw [hsub, hcomm, two_mul]
    rw [h1, h2, h3, ← mul_sub]
    simp_rw [← Finset.sum_sub_distrib]
    rw [mul_inv]
    ring
  exact hle1.trans_eq heq_sum

private noncomputable def fiberPerm {m : ℕ} (r k : Fin (m + 1)) (τ : Perm (Fin m)) :
    Perm (Fin (m + 1)) :=
  swap 0 k * decomposeFin.symm (0, τ) * swap 0 r

private lemma fiberPerm_apply_r {m : ℕ} (r k : Fin (m + 1)) (τ : Perm (Fin m)) :
    fiberPerm r k τ r = k := by
  simp [fiberPerm, mul_apply]

private lemma fiberPerm_mul_swap {m : ℕ} (r k : Fin (m + 1)) (τ : Perm (Fin m)) (x y : Fin m) :
    fiberPerm r k τ * swap ((swap 0 r) x.succ) ((swap 0 r) y.succ) =
      fiberPerm r k (τ * swap x y) := by
  ext z
  simp only [fiberPerm, mul_apply]
  have hswap : ∀ u : Fin (m + 1),
      (swap 0 r) ((swap ((swap 0 r) x.succ) ((swap 0 r) y.succ)) u) =
        swap x.succ y.succ (swap 0 r u) := by
    intro u
    by_cases hux : u = swap 0 r x.succ
    · rw [hux, swap_apply_left, swap_apply_self, swap_apply_self, swap_apply_left]
    · by_cases huy : u = swap 0 r y.succ
      · rw [huy, swap_apply_right, swap_apply_self, swap_apply_self, swap_apply_right]
      · have h1 : swap 0 r u ≠ x.succ := fun h ↦
          hux ((swap 0 r).injective (by rw [h, swap_apply_self]))
        have h2 : swap 0 r u ≠ y.succ := fun h ↦
          huy ((swap 0 r).injective (by rw [h, swap_apply_self]))
        rw [swap_apply_of_ne_of_ne hux huy, swap_apply_of_ne_of_ne h1 h2]
  rw [hswap z]
  refine Fin.cases ?_ ?_ (swap 0 r z)
  · rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero x).symm (Fin.succ_ne_zero y).symm,
      decomposeFin_symm_apply_zero, decomposeFin_symm_apply_zero]
  · intro w
    have hsucc : swap x.succ y.succ w.succ = (swap x y w).succ := by
      by_cases hwx : w = x
      · subst hwx; simp
      · by_cases hwy : w = y
        · subst hwy; simp
        · rw [swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne hwx)
              (Fin.succ_injective _ |>.ne hwy),
            swap_apply_of_ne_of_ne hwx hwy]
    rw [hsucc, decomposeFin_symm_apply_succ, decomposeFin_symm_apply_succ]
    simp [mul_apply]

private noncomputable def fiberDecomposeEquiv {m : ℕ} (r : Fin (m + 1)) :
    Fin (m + 1) × Perm (Fin m) ≃ Perm (Fin (m + 1)) where
  toFun p := fiberPerm r p.1 p.2
  invFun σ := (σ r, (decomposeFin (swap 0 (σ r) * σ * swap 0 r)).2)
  left_inv p := by
    rcases p with ⟨k, τ⟩
    have hk : fiberPerm r k τ r = k := fiberPerm_apply_r r k τ
    ext1
    · exact hk
    · dsimp only
      rw [hk, fiberPerm]
      have hconj : swap 0 k * (swap 0 k * decomposeFin.symm (0, τ) * swap 0 r) * swap 0 r =
          decomposeFin.symm (0, τ) := by
        ext z
        simp [mul_apply]
      rw [hconj, Equiv.apply_symm_apply]
  right_inv σ := by
    dsimp only [fiberPerm]
    let ρ : Perm (Fin (m + 1)) := swap 0 (σ r) * σ * swap 0 r
    have hρ0 : ρ 0 = 0 := by simp [ρ, mul_apply]
    have hdec : (decomposeFin ρ).1 = 0 := by
      have happ := congrArg (fun η : Perm (Fin (m + 1)) ↦ η 0) (decomposeFin.symm_apply_apply ρ)
      have h0 : decomposeFin.symm (decomposeFin ρ) 0 = (decomposeFin ρ).1 :=
        decomposeFin_symm_apply_zero _ _
      exact h0.symm.trans (happ.trans hρ0)
    have hre : decomposeFin.symm (0, (decomposeFin ρ).2) = ρ := by
      nth_rw 1 [← hdec]
      exact decomposeFin.symm_apply_apply ρ
    rw [hre]
    ext z
    simp [ρ, mul_apply]

private noncomputable def fixedFiberEquiv {m : ℕ} (r k : Fin (m + 1)) :
    Perm (Fin m) ≃ {σ : Perm (Fin (m + 1)) // σ r = k} where
  toFun τ := ⟨fiberPerm r k τ, fiberPerm_apply_r r k τ⟩
  invFun σ := (decomposeFin (swap 0 k * σ.val * swap 0 r)).2
  left_inv τ := by
    dsimp only
    have hconj : swap 0 k * fiberPerm r k τ * swap 0 r = decomposeFin.symm (0, τ) := by
      ext z
      simp [fiberPerm, mul_apply]
    rw [hconj, Equiv.apply_symm_apply]
  right_inv σ := by
    ext1
    dsimp only [fiberPerm]
    let ρ : Perm (Fin (m + 1)) := swap 0 k * σ.val * swap 0 r
    have hρ0 : ρ 0 = 0 := by simp [ρ, mul_apply, σ.property]
    have hdec : (decomposeFin ρ).1 = 0 := by
      have happ := congrArg (fun η : Perm (Fin (m + 1)) ↦ η 0) (decomposeFin.symm_apply_apply ρ)
      have h0 : decomposeFin.symm (decomposeFin ρ) 0 = (decomposeFin ρ).1 :=
        decomposeFin_symm_apply_zero _ _
      exact h0.symm.trans (happ.trans hρ0)
    have hre : decomposeFin.symm (0, (decomposeFin ρ).2) = ρ := by
      nth_rw 1 [← hdec]
      exact decomposeFin.symm_apply_apply ρ
    rw [hre]
    ext z
    simp [ρ, mul_apply]

private def swapFiberEquiv {m : ℕ} (r k l : Fin (m + 1)) :
    {σ : Perm (Fin (m + 1)) // σ r = k} ≃ {η : Perm (Fin (m + 1)) // η r = l} where
  toFun σ := ⟨σ.val * swap r (σ.val⁻¹ l), by simp [mul_apply]⟩
  invFun η := ⟨η.val * swap r (η.val⁻¹ k), by simp [mul_apply]⟩
  left_inv σ := by
    ext1
    dsimp only
    have hsr : σ.val⁻¹ k = r := σ.val.inv_eq_iff_eq.mpr σ.property.symm
    have hinv : (σ.val * swap r (σ.val⁻¹ l))⁻¹ k = σ.val⁻¹ l := by
      rw [mul_inv_rev, swap_inv_self, mul_apply, hsr, swap_apply_left]
    rw [hinv, mul_assoc, swap_mul_self, mul_one]
  right_inv η := by
    ext1
    dsimp only
    have hsr : η.val⁻¹ l = r := η.val.inv_eq_iff_eq.mpr η.property.symm
    have hinv : (η.val * swap r (η.val⁻¹ k))⁻¹ l = η.val⁻¹ k := by
      rw [mul_inv_rev, swap_inv_self, mul_apply, hsr, swap_apply_left]
    rw [hinv, mul_assoc, swap_mul_self, mul_one]

private lemma sum_fiberPerm_swap_ne {m : ℕ} (r k : Fin (m + 1))
    (f : Perm (Fin (m + 1)) → ℝ) :
    ∑ τ : Perm (Fin m), ∑ x : Fin m, ∑ y : Fin m,
        symLogDiff (f (fiberPerm r k (τ * swap x y))) (f (fiberPerm r k τ)) =
      ∑ τ : Perm (Fin m),
        ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i ≠ r),
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j ≠ r),
          symLogDiff (f (fiberPerm r k τ * swap i j)) (f (fiberPerm r k τ)) := by
  let g : Fin m → Fin (m + 1) := fun x ↦ swap 0 r x.succ
  have hg_inj : Function.Injective g := fun x y h ↦
    Fin.succ_injective _ ((swap 0 r).injective h)
  have hg_mem : ∀ x : Fin m, g x ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i ≠ r) := by
    intro x
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun h ↦ ?_⟩
    have heq := (swap 0 r).injective (h.trans (swap_apply_left 0 r).symm)
    exact Fin.succ_ne_zero x heq
  have hg_bij : Finset.univ.filter (fun i : Fin (m + 1) ↦ i ≠ r) = Finset.univ.image g := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi
      have hne0 : swap 0 r i ≠ 0 := fun h ↦
        hi ((swap 0 r).injective (h.trans (swap_apply_right 0 r).symm))
      obtain ⟨x, hx⟩ := Fin.exists_succ_eq.mpr hne0
      exact ⟨x, (swap 0 r).injective (by simp [g, hx])⟩
    · rintro ⟨x, rfl⟩
      exact (Finset.mem_filter.mp (hg_mem x)).2
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [hg_bij, Finset.sum_image (fun x _ y _ h ↦ hg_inj h)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_image (fun x _ y _ h ↦ hg_inj h)]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [fiberPerm_mul_swap]

private lemma discEnt_chain_rule {m : ℕ} (r : Fin (m + 1)) (f : Perm (Fin (m + 1)) → ℝ) :
    let fm : Fin (m + 1) → ℝ := fun k ↦ unifAvg (fun τ : Perm (Fin m) ↦ f (fiberPerm r k τ))
    discEnt f =
      ((m + 1 : ℝ))⁻¹ * ∑ k : Fin (m + 1), discEnt (fun τ : Perm (Fin m) ↦ f (fiberPerm r k τ)) +
        discEnt fm := by
  intro fm
  have hcard_p : (Fintype.card (Perm (Fin (m + 1))) : ℝ) =
      (m + 1 : ℝ) * (Nat.factorial m : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ]
    push_cast
    ring
  have hsum_eq : ∀ g : Perm (Fin (m + 1)) → ℝ,
      unifAvg g = ((m + 1 : ℝ))⁻¹ * ∑ k : Fin (m + 1),
        unifAvg (fun τ : Perm (Fin m) ↦ g (fiberPerm r k τ)) := by
    intro g
    rw [unifAvg, hcard_p]
    have hcomp := (Equiv.sum_comp (fiberDecomposeEquiv r) g).symm
    rw [Fintype.sum_prod_type] at hcomp
    rw [hcomp]
    simp only [fiberDecomposeEquiv, Equiv.coe_fn_mk, unifAvg, Fintype.card_perm, Fintype.card_fin]
    rw [← Finset.mul_sum, mul_inv]
    ring
  have hmean_fm : unifAvg fm = unifAvg f := by
    rw [hsum_eq f]
    simp only [unifAvg, Fintype.card_fin, Nat.cast_add, Nat.cast_one, fm]
  rw [discEnt, discEnt, hmean_fm, hsum_eq (fun σ ↦ f σ * Real.log (f σ))]
  simp only [discEnt, fm]
  have hfm_avg :
      unifAvg (fun k : Fin (m + 1) ↦
        unifAvg (fun τ : Perm (Fin m) ↦ f (fiberPerm r k τ)) *
          Real.log (unifAvg (fun τ : Perm (Fin m) ↦ f (fiberPerm r k τ)))) =
      ((m + 1 : ℝ))⁻¹ * ∑ k : Fin (m + 1),
        unifAvg (fun τ : Perm (Fin m) ↦ f (fiberPerm r k τ)) *
          Real.log (unifAvg (fun τ : Perm (Fin m) ↦ f (fiberPerm r k τ))) := by
    simp only [unifAvg, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  rw [hfm_avg, Finset.sum_sub_distrib, mul_sub]
  ring

private lemma discEnt_le_inductive : ∀ n : ℕ, 2 ≤ n → ∀ f : Perm (Fin n) → ℝ, (∀ σ, 0 < f σ) →
    discEnt f ≤
      (2 * (n : ℝ) * (Nat.factorial n : ℝ))⁻¹ *
        ∑ σ : Perm (Fin n), ∑ i : Fin n, ∑ j : Fin n, symLogDiff (f (σ * swap i j)) (f σ)
  | 0, hn, _, _ => by omega
  | 1, hn, _, _ => by omega
  | m + 1, hn, f, hf => by
    have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hm1_ne : (m + 1 : ℝ) ≠ 0 := hm1_pos.ne'
    have hm_fac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hm_fac_ne : (Nat.factorial m : ℝ) ≠ 0 := hm_fac_pos.ne'
    have hm1_fac_ne : (Nat.factorial (m + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    let fm : Fin (m + 1) → Fin (m + 1) → ℝ :=
      fun r k ↦ unifAvg (fun τ : Perm (Fin m) ↦ f (fiberPerm r k τ))
    have hfm_pos : ∀ r k, 0 < fm r k := fun r k ↦ unifAvg_pos fun τ ↦ hf _
    have hmarginal : ∀ r : Fin (m + 1),
        discEnt (fm r) ≤
          (2 * (m + 1 : ℝ) * (Nat.factorial (m + 1) : ℝ))⁻¹ *
            ∑ σ : Perm (Fin (m + 1)), ∑ i : Fin (m + 1),
              symLogDiff (f (σ * swap r i)) (f σ) := by
      intro r
      have hj1 := discEnt_le_symLogDiff_complete (fm r) (hfm_pos r)
      rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hj1
      have hfm_sub : ∀ k : Fin (m + 1),
          fm r k = ∑ σ : {σ : Perm (Fin (m + 1)) // σ r = k},
            (Nat.factorial m : ℝ)⁻¹ * f σ.val := by
        intro k
        rw [← Equiv.sum_comp (fixedFiberEquiv r k)]
        simp only [fm, unifAvg, Fintype.card_perm, Fintype.card_fin, fixedFiberEquiv,
          Equiv.coe_fn_mk, Finset.mul_sum]
      have hfm_sub2 : ∀ k l : Fin (m + 1),
          fm r l = ∑ σ : {σ : Perm (Fin (m + 1)) // σ r = k},
            (Nat.factorial m : ℝ)⁻¹ * f (σ.val * swap r (σ.val⁻¹ l)) := by
        intro k l
        rw [hfm_sub l, ← Equiv.sum_comp (swapFiberEquiv r k l)]
        rfl
      have hw_sum : ∀ k : Fin (m + 1),
          ∑ _σ : {σ : Perm (Fin (m + 1)) // σ r = k}, (Nat.factorial m : ℝ)⁻¹ = 1 := by
        intro k
        rw [Finset.sum_const, Finset.card_univ, ← Fintype.card_congr (fixedFiberEquiv r k),
          Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hm_fac_ne]
      have hpair : ∀ k l : Fin (m + 1),
          symLogDiff (fm r k) (fm r l) ≤
            (Nat.factorial m : ℝ)⁻¹ * ∑ σ : {σ : Perm (Fin (m + 1)) // σ r = k},
              symLogDiff (f (σ.val * swap r (σ.val⁻¹ l))) (f σ.val) := by
        intro k l
        rw [hfm_sub k, hfm_sub2 k l]
        have hc := symLogDiff_weighted_sum_le Finset.univ
          (fun _ : {σ : Perm (Fin (m + 1)) // σ r = k} ↦ (Nat.factorial m : ℝ)⁻¹)
          (fun σ ↦ f σ.val)
          (fun σ ↦ f (σ.val * swap r (σ.val⁻¹ l)))
          (fun _ _ ↦ inv_nonneg.mpr hm_fac_pos.le) (hw_sum k)
          (fun σ _ ↦ hf σ.val) (fun σ _ ↦ hf _)
        refine hc.trans_eq ?_
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun σ _ ↦ symLogDiff_comm _ _
      have hsum_kl :
          ∑ k : Fin (m + 1), ∑ l : Fin (m + 1), symLogDiff (fm r k) (fm r l) ≤
            (Nat.factorial m : ℝ)⁻¹ * ∑ σ : Perm (Fin (m + 1)), ∑ i : Fin (m + 1),
              symLogDiff (f (σ * swap r i)) (f σ) := by
        have h1 :
            ∑ k : Fin (m + 1), ∑ l : Fin (m + 1), symLogDiff (fm r k) (fm r l) ≤
              (Nat.factorial m : ℝ)⁻¹ * ∑ k : Fin (m + 1),
                ∑ σ : {σ : Perm (Fin (m + 1)) // σ r = k}, ∑ l : Fin (m + 1),
                  symLogDiff (f (σ.val * swap r (σ.val⁻¹ l))) (f σ.val) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          exact Finset.sum_le_sum fun l _ ↦ hpair k l
        refine h1.trans_eq ?_
        congr 1
        have hreidx : ∀ k (σ : {σ : Perm (Fin (m + 1)) // σ r = k}),
            ∑ l : Fin (m + 1), symLogDiff (f (σ.val * swap r (σ.val⁻¹ l))) (f σ.val) =
              ∑ i : Fin (m + 1), symLogDiff (f (σ.val * swap r i)) (f σ.val) :=
          fun _ σ ↦ Equiv.sum_comp (σ.val⁻¹ : Equiv (Fin (m + 1)) (Fin (m + 1)))
            (fun i ↦ symLogDiff (f (σ.val * swap r i)) (f σ.val))
        simp_rw [hreidx]
        let ePart : (Σ k : Fin (m + 1), {σ : Perm (Fin (m + 1)) // σ r = k}) ≃
            Perm (Fin (m + 1)) :=
          { toFun := fun p ↦ p.2.val
            invFun := fun σ ↦ ⟨σ r, ⟨σ, rfl⟩⟩
            left_inv := fun ⟨k, ⟨σ, hσ⟩⟩ ↦ by subst hσ; rfl
            right_inv := fun _ ↦ rfl }
        rw [← Fintype.sum_sigma
          (fun p : Σ k : Fin (m + 1), {σ : Perm (Fin (m + 1)) // σ r = k} ↦
            ∑ i : Fin (m + 1), symLogDiff (f (p.2.val * swap r i)) (f p.2.val))]
        exact Equiv.sum_comp ePart
          (fun σ ↦ ∑ i : Fin (m + 1), symLogDiff (f (σ * swap r i)) (f σ))
      have hfac_rel :
          (2 * (m + 1 : ℝ) ^ 2)⁻¹ * (Nat.factorial m : ℝ)⁻¹ =
            (2 * (m + 1 : ℝ) * (Nat.factorial (m + 1) : ℝ))⁻¹ := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        field_simp [hm1_ne, hm_fac_ne]
      refine hj1.trans ((mul_le_mul_of_nonneg_left hsum_kl (by positivity)).trans_eq ?_)
      rw [← mul_assoc, hfac_rel]
    have hfiber : ∀ r : Fin (m + 1),
        ((m + 1 : ℝ))⁻¹ * ∑ k : Fin (m + 1),
            discEnt (fun τ : Perm (Fin m) ↦ f (fiberPerm r k τ)) ≤
          if hm_ge : 2 ≤ m then
            (2 * (m : ℝ) * (Nat.factorial (m + 1) : ℝ))⁻¹ *
              ∑ σ : Perm (Fin (m + 1)),
              ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i ≠ r),
              ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j ≠ r),
                symLogDiff (f (σ * swap i j)) (f σ)
          else 0 := by
      intro r
      by_cases hm_ge : 2 ≤ m
      · split_ifs
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hIH : ∀ k : Fin (m + 1),
            discEnt (fun τ : Perm (Fin m) ↦ f (fiberPerm r k τ)) ≤
              (2 * (m : ℝ) * (Nat.factorial m : ℝ))⁻¹ *
                ∑ τ : Perm (Fin m), ∑ x : Fin m, ∑ y : Fin m,
                  symLogDiff (f (fiberPerm r k (τ * swap x y))) (f (fiberPerm r k τ)) :=
          fun k ↦ discEnt_le_inductive m hm_ge (fun τ ↦ f (fiberPerm r k τ)) (fun τ ↦ hf _)
        have hstep :
            ((m + 1 : ℝ))⁻¹ * ∑ k : Fin (m + 1),
                discEnt (fun τ : Perm (Fin m) ↦ f (fiberPerm r k τ)) ≤
              ((m + 1 : ℝ))⁻¹ * ((2 * (m : ℝ) * (Nat.factorial m : ℝ))⁻¹ *
                ∑ k : Fin (m + 1), ∑ τ : Perm (Fin m),
                  ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i ≠ r),
                  ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j ≠ r),
                    symLogDiff (f (fiberPerm r k τ * swap i j)) (f (fiberPerm r k τ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hm1_pos.le)
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [← sum_fiberPerm_swap_ne r k f]
          exact hIH k
        refine hstep.trans_eq ?_
        have hcomp := Equiv.sum_comp (fiberDecomposeEquiv r)
          (fun σ ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i ≠ r),
            ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j ≠ r),
              symLogDiff (f (σ * swap i j)) (f σ))
        rw [Fintype.sum_prod_type] at hcomp
        simp only [fiberDecomposeEquiv, Equiv.coe_fn_mk] at hcomp
        rw [hcomp, ← mul_assoc]
        congr 1
        rw [Nat.factorial_succ]
        push_cast
        field_simp [hm_pos.ne', hm1_ne, hm_fac_ne]
      · split_ifs
        have hm_eq : m = 1 := by omega
        subst hm_eq
        have hzero : ∀ k : Fin 2,
            discEnt (fun τ : Perm (Fin 1) ↦ f (fiberPerm r k τ)) = 0 := by
          intro k
          have : Subsingleton (Perm (Fin 1)) := inferInstance
          simp [discEnt, unifAvg]
        simp [hzero]
    have hchain_avg :
        discEnt f =
          ((m + 1 : ℝ))⁻¹ * ∑ r : Fin (m + 1),
            (((m + 1 : ℝ))⁻¹ *
              ∑ k : Fin (m + 1), discEnt (fun τ : Perm (Fin m) ↦ f (fiberPerm r k τ)) +
              discEnt (fm r)) := by
      have hconst : ∀ r : Fin (m + 1),
          discEnt f =
            ((m + 1 : ℝ))⁻¹ *
              ∑ k : Fin (m + 1), discEnt (fun τ : Perm (Fin m) ↦ f (fiberPerm r k τ)) +
              discEnt (fm r) :=
        fun r ↦ discEnt_chain_rule r f
      calc
        discEnt f = ((m + 1 : ℝ))⁻¹ * ∑ _r : Fin (m + 1), discEnt f := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one, inv_mul_cancel_left₀ hm1_ne]
        _ = ((m + 1 : ℝ))⁻¹ * ∑ r : Fin (m + 1),
              (((m + 1 : ℝ))⁻¹ *
                ∑ k : Fin (m + 1), discEnt (fun τ : Perm (Fin m) ↦ f (fiberPerm r k τ)) +
                discEnt (fm r)) := by
            congr 1
            exact Finset.sum_congr rfl fun r _ ↦ hconst r
    rw [hchain_avg, Finset.sum_add_distrib, mul_add]
    have hm_bound_avg :
        ((m + 1 : ℝ))⁻¹ * ∑ r : Fin (m + 1), discEnt (fm r) ≤
          (2 * (m + 1 : ℝ) ^ 2 * (Nat.factorial (m + 1) : ℝ))⁻¹ *
            ∑ σ : Perm (Fin (m + 1)), ∑ r : Fin (m + 1), ∑ i : Fin (m + 1),
              symLogDiff (f (σ * swap r i)) (f σ) := by
      have hsum_le :
          ∑ r : Fin (m + 1), discEnt (fm r) ≤
            ∑ r : Fin (m + 1), (2 * (m + 1 : ℝ) * (Nat.factorial (m + 1) : ℝ))⁻¹ *
              ∑ σ : Perm (Fin (m + 1)), ∑ i : Fin (m + 1),
                symLogDiff (f (σ * swap r i)) (f σ) :=
        Finset.sum_le_sum fun r _ ↦ hmarginal r
      have h1 := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ ((m + 1 : ℝ))⁻¹)
      refine h1.trans_eq ?_
      rw [← Finset.mul_sum]
      have hswap :
          ∑ r : Fin (m + 1), ∑ σ : Perm (Fin (m + 1)), ∑ i : Fin (m + 1),
              symLogDiff (f (σ * swap r i)) (f σ) =
            ∑ σ : Perm (Fin (m + 1)), ∑ r : Fin (m + 1), ∑ i : Fin (m + 1),
              symLogDiff (f (σ * swap r i)) (f σ) :=
        Finset.sum_comm
      rw [hswap, ← mul_assoc]
      congr 1
      field_simp [hm1_ne, hm1_fac_ne]
    by_cases hm_ge : 2 ≤ m
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      have hf_bound_avg :
          ((m + 1 : ℝ))⁻¹ * ∑ r : Fin (m + 1),
              ((m + 1 : ℝ))⁻¹ *
                ∑ k : Fin (m + 1), discEnt (fun τ : Perm (Fin m) ↦ f (fiberPerm r k τ)) ≤
            ((m : ℝ) - 1) / (2 * (m : ℝ) * (m + 1 : ℝ) * (Nat.factorial (m + 1) : ℝ)) *
              ∑ σ : Perm (Fin (m + 1)), ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
                symLogDiff (f (σ * swap i j)) (f σ) := by
        have hfib_r : ∀ r : Fin (m + 1),
            ((m + 1 : ℝ))⁻¹ *
              ∑ k : Fin (m + 1), discEnt (fun τ : Perm (Fin m) ↦ f (fiberPerm r k τ)) ≤
            (2 * (m : ℝ) * (Nat.factorial (m + 1) : ℝ))⁻¹ *
              ∑ σ : Perm (Fin (m + 1)),
              ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i ≠ r),
              ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j ≠ r),
                symLogDiff (f (σ * swap i j)) (f σ) := by
          intro r
          have h := hfiber r
          split_ifs at h
          exact h
        have hsum_fib :
            ∑ r : Fin (m + 1),
                ((m + 1 : ℝ))⁻¹ *
                  ∑ k : Fin (m + 1), discEnt (fun τ : Perm (Fin m) ↦ f (fiberPerm r k τ)) ≤
              ∑ r : Fin (m + 1),
                (2 * (m : ℝ) * (Nat.factorial (m + 1) : ℝ))⁻¹ *
                  ∑ σ : Perm (Fin (m + 1)),
                  ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i ≠ r),
                  ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j ≠ r),
                    symLogDiff (f (σ * swap i j)) (f σ) :=
          Finset.sum_le_sum fun r _ ↦ hfib_r r
        have h1 := mul_le_mul_of_nonneg_left hsum_fib (by positivity : 0 ≤ ((m + 1 : ℝ))⁻¹)
        refine h1.trans_eq ?_
        rw [← Finset.mul_sum]
        have hcount_r : ∀ σ : Perm (Fin (m + 1)),
            ∑ r : Fin (m + 1),
              ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i ≠ r),
              ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j ≠ r),
                symLogDiff (f (σ * swap i j)) (f σ) =
            ((m : ℝ) - 1) * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              symLogDiff (f (σ * swap i j)) (f σ) := by
          intro σ
          simp_rw [Finset.sum_filter]
          have hpush : ∀ r i : Fin (m + 1),
              (if i ≠ r then
                ∑ j : Fin (m + 1), if j ≠ r then symLogDiff (f (σ * swap i j)) (f σ) else 0
              else 0) =
              ∑ j : Fin (m + 1),
                (if r ≠ i ∧ r ≠ j then symLogDiff (f (σ * swap i j)) (f σ) else 0) := by
            intro r i
            by_cases hri : i ≠ r
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hri h)]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              by_cases hrj : j ≠ r
              · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrj h),
                  ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hri.symm, hrj.symm⟩ h)]
              · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrj),
                  ite_eq_right_iff.mpr (fun h ↦ absurd h.2.symm hrj)]
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hri)]
              symm
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              exact ite_eq_right_iff.mpr (fun h ↦ absurd h.1.symm hri)
          simp_rw [hpush]
          calc
            ∑ r : Fin (m + 1), ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
                (if r ≠ i ∧ r ≠ j then symLogDiff (f (σ * swap i j)) (f σ) else 0)
                = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ r : Fin (m + 1),
                    (if r ≠ i ∧ r ≠ j then symLogDiff (f (σ * swap i j)) (f σ) else 0) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
            _ = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
                  ((m : ℝ) - 1) * symLogDiff (f (σ * swap i j)) (f σ) := by
                refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                by_cases hij : i = j
                · subst hij
                  have hrefl : σ * Equiv.refl (Fin (m + 1)) = σ := rfl
                  simp [hrefl]
                · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                  have hcard_f :
                      #(Finset.univ.filter (fun r : Fin (m + 1) ↦ r ≠ i ∧ r ≠ j)) = m - 1 := by
                    have hcomp_eq :
                        Finset.univ.filter (fun r : Fin (m + 1) ↦ r ≠ i ∧ r ≠ j) =
                          ({i, j} : Finset (Fin (m + 1)))ᶜ := by
                      ext r
                      simp
                    rw [hcomp_eq, Finset.card_compl, Fintype.card_fin, Finset.card_pair hij]
                    omega
                  rw [hcard_f, Nat.cast_sub (by omega), Nat.cast_one]
            _ = ((m : ℝ) - 1) * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
                  symLogDiff (f (σ * swap i j)) (f σ) := by
                simp_rw [← Finset.mul_sum]
        have hswap_r :
            ∑ r : Fin (m + 1), ∑ σ : Perm (Fin (m + 1)),
                ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i ≠ r),
                ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j ≠ r),
                  symLogDiff (f (σ * swap i j)) (f σ) =
              ∑ σ : Perm (Fin (m + 1)), ∑ r : Fin (m + 1),
                ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i ≠ r),
                ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j ≠ r),
                  symLogDiff (f (σ * swap i j)) (f σ) :=
          Finset.sum_comm
        rw [hswap_r]
        simp_rw [hcount_r, ← Finset.mul_sum, ← mul_assoc]
        congr 1
        field_simp [hm_ne, hm1_ne, hm1_fac_ne]
      have htot_nonneg :
          0 ≤ ∑ σ : Perm (Fin (m + 1)), ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            symLogDiff (f (σ * swap i j)) (f σ) :=
        Finset.sum_nonneg fun σ _ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          symLogDiff_nonneg (hf _) (hf _)
      have hcoeff_le :
          ((m : ℝ) - 1) / (2 * (m : ℝ) * (m + 1 : ℝ) * (Nat.factorial (m + 1) : ℝ)) +
            (2 * (m + 1 : ℝ) ^ 2 * (Nat.factorial (m + 1) : ℝ))⁻¹ ≤
          (2 * ((m + 1 : ℕ) : ℝ) * (Nat.factorial (m + 1) : ℝ))⁻¹ := by
        rw [← one_div, ← one_div]
        push_cast
        have hden1 : 0 < 2 * (m : ℝ) * ((m : ℝ) + 1) ^ 2 * (Nat.factorial (m + 1) : ℝ) := by
          positivity
        have hsub :
            1 / (2 * ((m : ℝ) + 1) * (Nat.factorial (m + 1) : ℝ)) -
              (((m : ℝ) - 1) / (2 * (m : ℝ) * ((m : ℝ) + 1) * (Nat.factorial (m + 1) : ℝ)) +
                1 / (2 * ((m : ℝ) + 1) ^ 2 * (Nat.factorial (m + 1) : ℝ))) =
              1 / (2 * (m : ℝ) * ((m : ℝ) + 1) ^ 2 * (Nat.factorial (m + 1) : ℝ)) := by
          field_simp [hm_ne, hm1_ne, hm1_fac_ne]
          ring
        linarith [div_nonneg zero_le_one hden1.le]
      refine (add_le_add hf_bound_avg hm_bound_avg).trans ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hcoeff_le htot_nonneg
    · have hm_eq : m = 1 := by omega
      subst hm_eq
      have hf_zero :
          (((1 : ℕ) + 1 : ℝ))⁻¹ * ∑ r : Fin (1 + 1),
              (((1 : ℕ) + 1 : ℝ))⁻¹ *
                ∑ k : Fin (1 + 1), discEnt (fun τ : Perm (Fin 1) ↦ f (fiberPerm r k τ)) ≤ 0 := by
        have hfib_r : ∀ r : Fin (1 + 1),
            (((1 : ℕ) + 1 : ℝ))⁻¹ *
              ∑ k : Fin (1 + 1), discEnt (fun τ : Perm (Fin 1) ↦ f (fiberPerm r k τ)) ≤ 0 := by
          intro r
          have h := hfiber r
          split_ifs at h
          exact h
        have hsum0 : ∑ r : Fin (1 + 1),
            (((1 : ℕ) + 1 : ℝ))⁻¹ *
              ∑ k : Fin (1 + 1), discEnt (fun τ : Perm (Fin 1) ↦ f (fiberPerm r k τ)) ≤ 0 :=
          Finset.sum_nonpos fun r _ ↦ hfib_r r
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hsum0
      have htot_nonneg :
          0 ≤ ∑ σ : Perm (Fin (1 + 1)), ∑ i : Fin (1 + 1), ∑ j : Fin (1 + 1),
            symLogDiff (f (σ * swap i j)) (f σ) :=
        Finset.sum_nonneg fun σ _ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          symLogDiff_nonneg (hf _) (hf _)
      have hcoeff_le :
          (2 * ((1 : ℕ) + 1 : ℝ) ^ 2 * (Nat.factorial (1 + 1) : ℝ))⁻¹ ≤
            (2 * (((1 + 1 : ℕ) : ℝ)) * (Nat.factorial (1 + 1) : ℝ))⁻¹ := by
        norm_num
      have h2 := add_le_add hf_zero hm_bound_avg
      rw [zero_add] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right hcoeff_le htot_nonneg)

/-- **Modified logarithmic Sobolev inequality for the interchange process** (`n ≥ 2`):
for every strictly positive observable `f : Perm (Fin n) → ℝ`,
`Ent_{uniformMeasure (Fin n)} f ≤ (n - 1) * E_{S_n}(f, log f)`. -/
theorem entropy_uniformMeasure_le_interchangeDirichletForm {n : ℕ}
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (hn : 2 ≤ n) (f : Perm (Fin n) → ℝ) (hf : ∀ σ : Perm (Fin n), 0 < f σ) :
    (uniformMeasure (Fin n)).entropy f ≤
      ((n : ℝ) - 1) * interchangeDirichletForm f (fun σ ↦ Real.log (f σ)) := by
  rw [discEnt_eq_entropy_uniformMeasure, interchangeDirichletForm_def, integral_uniformMeasure,
    smul_eq_mul, Fintype.card_fin]
  have h1 := discEnt_le_inductive n hn f hf
  refine h1.trans_eq ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hfac_ne : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp_rw [symLogDiff_def]
  field_simp [hn_pos.ne', hn1_pos.ne', hfac_ne]

/-- **Standard mLS constant form** (`ρ₀ = 1 / (n - 1)`) for the interchange process (`n ≥ 2`):
`((n : ℝ) - 1)⁻¹ * (uniformMeasure (Fin n)).entropy f ≤ E_{S_n}(f, log f)`. -/
theorem inv_sub_one_mul_entropy_le_interchangeDirichletForm {n : ℕ}
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (hn : 2 ≤ n) (f : Perm (Fin n) → ℝ) (hf : ∀ σ : Perm (Fin n), 0 < f σ) :
    ((n : ℝ) - 1)⁻¹ * (uniformMeasure (Fin n)).entropy f ≤
      interchangeDirichletForm f (fun σ ↦ Real.log (f σ)) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [inv_mul_le_iff₀ hn1_pos]
  exact entropy_uniformMeasure_le_interchangeDirichletForm hn f hf

/-- **Exponential-tilt mLS specialization** for the interchange process (`n ≥ 1`, `l ≥ 0`):
for any real observable `g : Perm (Fin n) → ℝ`,
`Ent_{uniformMeasure (Fin n)}(exp (l * g)) ≤
  (l / n) * E_σ [exp (l * g σ) * ∑ i, ∑ j, (1 - exp (-l * max (g σ - g (σ * swap i j)) 0)) *
    max (g σ - g (σ * swap i j)) 0]`.
Note that the factor `(1 / (n - 1))⁻¹ = n - 1` cancels against `1 / (n * (n - 1))` in the
Dirichlet form, yielding the dimension-optimal `1 / n` factor for all `n ≥ 1`. -/
theorem entropy_exp_le_interchange_posPart {n : ℕ}
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (hn : 1 ≤ n) (g : Perm (Fin n) → ℝ) {l : ℝ} (hl : 0 ≤ l) :
    (uniformMeasure (Fin n)).entropy (fun σ ↦ Real.exp (l * g σ)) ≤
      (l / (n : ℝ)) *
        ∫ σ : Perm (Fin n),
          Real.exp (l * g σ) *
            ∑ i : Fin n, ∑ j : Fin n,
              max (1 - Real.exp (-l * (g σ - g (σ * swap i j)))) 0 *
                max (g σ - g (σ * swap i j)) 0
          ∂uniformMeasure (Fin n) := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have : Subsingleton (Perm (Fin 1)) := inferInstance
    have hlhs : (uniformMeasure (Fin 1)).entropy (fun σ ↦ Real.exp (l * g σ)) = 0 :=
      Measure.entropy_eq_zero_of_subsingleton _ _
    have hrhs :
        (l / ((1 : ℕ) : ℝ)) * ∫ σ : Perm (Fin 1),
          Real.exp (l * g σ) * ∑ i : Fin 1, ∑ j : Fin 1,
            max (1 - Real.exp (-l * (g σ - g (σ * swap i j)))) 0 *
              max (g σ - g (σ * swap i j)) 0 ∂uniformMeasure (Fin 1) = 0 := by
      have h0 : ∀ σ : Perm (Fin 1),
          Real.exp (l * g σ) * ∑ i : Fin 1, ∑ j : Fin 1,
            max (1 - Real.exp (-l * (g σ - g (σ * swap i j)))) 0 *
              max (g σ - g (σ * swap i j)) 0 = 0 := by
        intro σ
        simp [Fin.eq_zero, ← Equiv.Perm.one_def]
      simp_rw [h0]
      simp
    rw [hlhs, hrhs]
  · have hmls := entropy_uniformMeasure_le_interchangeDirichletForm hn2
      (fun σ ↦ Real.exp (l * g σ)) (fun _ ↦ Real.exp_pos _)
    have hlog : (fun σ ↦ Real.log (Real.exp (l * g σ))) = fun σ ↦ l * g σ := by
      ext σ; rw [Real.log_exp]
    rw [hlog] at hmls
    have hmono : ∀ σ τ : Perm (Fin n),
        l * g σ ≤ l * g τ → Real.exp (l * g σ) ≤ Real.exp (l * g τ) :=
      fun _ _ h ↦ Real.exp_le_exp.mpr h
    rw [interchangeDirichletForm_eq_posPart_of_antitone
      (fun σ ↦ Real.exp (l * g σ)) (fun σ ↦ l * g σ) hmono] at hmls
    have hrev_int :
        (∫ σ : Perm (Fin n),
          ∑ i : Fin n, ∑ j : Fin n,
            max (l * g (σ * swap i j) - l * g σ) 0 *
              max (Real.exp (l * g (σ * swap i j)) - Real.exp (l * g σ)) 0
          ∂uniformMeasure (Fin n)) =
        ∫ σ : Perm (Fin n),
          Real.exp (l * g σ) *
            ∑ i : Fin n, ∑ j : Fin n,
              max (1 - Real.exp (-l * (g σ - g (σ * swap i j)))) 0 *
                (l * max (g σ - g (σ * swap i j)) 0)
          ∂uniformMeasure (Fin n) := by
      simp_rw [integral_uniformMeasure, smul_eq_mul]
      congr 1
      have hcomm1 :
          ∑ σ : Perm (Fin n), ∑ i : Fin n, ∑ j : Fin n,
              max (l * g (σ * swap i j) - l * g σ) 0 *
                max (Real.exp (l * g (σ * swap i j)) - Real.exp (l * g σ)) 0 =
            ∑ i : Fin n, ∑ j : Fin n, ∑ σ : Perm (Fin n),
              max (l * g (σ * swap i j) - l * g σ) 0 *
                max (Real.exp (l * g (σ * swap i j)) - Real.exp (l * g σ)) 0 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      have hcomm2 :
          ∑ σ : Perm (Fin n), Real.exp (l * g σ) *
              ∑ i : Fin n, ∑ j : Fin n,
                max (1 - Real.exp (-l * (g σ - g (σ * swap i j)))) 0 *
                  (l * max (g σ - g (σ * swap i j)) 0) =
            ∑ i : Fin n, ∑ j : Fin n, ∑ σ : Perm (Fin n),
              Real.exp (l * g σ) *
                (max (1 - Real.exp (-l * (g σ - g (σ * swap i j)))) 0 *
                  (l * max (g σ - g (σ * swap i j)) 0)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hcomm1, hcomm2]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← sum_swap_mulRight
        (fun σ ↦ max (l * g (σ * swap i j) - l * g σ) 0 *
          max (Real.exp (l * g (σ * swap i j)) - Real.exp (l * g σ)) 0) i j]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [mul_assoc, swap_mul_self, mul_one]
      have hsub_mul : l * g σ - l * g (σ * swap i j) = l * (g σ - g (σ * swap i j)) := by ring
      rw [hsub_mul, show max (l * (g σ - g (σ * swap i j))) 0 = l * max (g σ - g (σ * swap i j)) 0
        from by
          rcases le_total (g (σ * swap i j)) (g σ) with h | h
          · rw [max_eq_left (mul_nonneg hl (sub_nonneg.mpr h)),
              max_eq_left (sub_nonneg.mpr h)]
          · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hl (sub_nonpos.mpr h)),
              max_eq_right (sub_nonpos.mpr h), mul_zero]]
      rcases le_total (g (σ * swap i j)) (g σ) with h | h
      · have hle : Real.exp (l * g (σ * swap i j)) ≤ Real.exp (l * g σ) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hl)
        have hprod : Real.exp (l * g σ) * (1 - Real.exp (-l * (g σ - g (σ * swap i j)))) =
            Real.exp (l * g σ) - Real.exp (l * g (σ * swap i j)) := by
          rw [mul_sub, mul_one, ← Real.exp_add]
          congr 2
          ring
        have hnn1 : 0 ≤ 1 - Real.exp (-l * (g σ - g (σ * swap i j))) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl) (sub_nonneg.mpr h)))
        rw [max_eq_left (sub_nonneg.mpr hle), max_eq_left hnn1]
        calc
          (l * max (g σ - g (σ * swap i j)) 0) *
              (Real.exp (l * g σ) - Real.exp (l * g (σ * swap i j)))
              = (Real.exp (l * g σ) * (1 - Real.exp (-l * (g σ - g (σ * swap i j))))) *
                  (l * max (g σ - g (σ * swap i j)) 0) := by
                rw [hprod]; ring
          _ = Real.exp (l * g σ) *
                ((1 - Real.exp (-l * (g σ - g (σ * swap i j)))) *
                  (l * max (g σ - g (σ * swap i j)) 0)) := by
                ring
      · have hlt : l * g σ ≤ l * g (σ * swap i j) := mul_le_mul_of_nonneg_left h hl
        have hnp : Real.exp (l * g σ) - Real.exp (l * g (σ * swap i j)) ≤ 0 :=
          sub_nonpos.mpr (Real.exp_le_exp.mpr hlt)
        have hnp1 : 1 - Real.exp (-l * (g σ - g (σ * swap i j))) ≤ 0 :=
          sub_nonpos.mpr (Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hl)
            (sub_nonpos.mpr h)))
        rw [max_eq_right hnp, max_eq_right hnp1]
        ring
    rw [hrev_int] at hmls
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hl_pull :
        (∫ σ : Perm (Fin n),
          Real.exp (l * g σ) *
            ∑ i : Fin n, ∑ j : Fin n,
              max (1 - Real.exp (-l * (g σ - g (σ * swap i j)))) 0 *
                (l * max (g σ - g (σ * swap i j)) 0)
          ∂uniformMeasure (Fin n)) =
        l * ∫ σ : Perm (Fin n),
          Real.exp (l * g σ) *
            ∑ i : Fin n, ∑ j : Fin n,
              max (1 - Real.exp (-l * (g σ - g (σ * swap i j)))) 0 *
                max (g σ - g (σ * swap i j)) 0
          ∂uniformMeasure (Fin n) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun σ ↦ ?_)
      simp_rw [← mul_assoc _ l _, mul_comm _ l, mul_assoc l, ← Finset.mul_sum]
      ring
    rw [hl_pull] at hmls
    refine hmls.trans_eq ?_
    field_simp [hn_pos.ne', hn1_pos.ne']

end ModifiedLogSobolev

section EdgeCasesAndWitness

/-- Degenerate `n = 0` case: on `Perm (Fin 0)`, every function is constant (up to unique element),
so both entropy and Dirichlet form vanish. -/
theorem interchange_logSobolev_zero
    (instM : MeasurableSpace (Perm (Fin 0)))
    (instS : MeasurableSingletonClass (Perm (Fin 0)))
    (f : Perm (Fin 0) → ℝ) :
    (uniformMeasure (Fin 0)).entropy f = 0 ∧
      interchangeDirichletForm f (fun σ ↦ Real.log (f σ)) = 0 := by
  have : Subsingleton (Perm (Fin 0)) := inferInstance
  have hf : f = fun _ ↦ f 1 := funext fun σ ↦ congrArg f (Subsingleton.elim σ 1)
  rw [hf, Measure.entropy_const]
  simp

/-- Degenerate `n = 1` case: on `Perm (Fin 1)`, every function is constant, so both entropy and
Dirichlet form vanish. -/
theorem interchange_logSobolev_one
    (instM : MeasurableSpace (Perm (Fin 1)))
    (instS : MeasurableSingletonClass (Perm (Fin 1)))
    (f : Perm (Fin 1) → ℝ) :
    (uniformMeasure (Fin 1)).entropy f = 0 ∧
      interchangeDirichletForm f (fun σ ↦ Real.log (f σ)) = 0 := by
  have : Subsingleton (Perm (Fin 1)) := inferInstance
  have hf : f = fun _ ↦ f 1 := funext fun σ ↦ congrArg f (Subsingleton.elim σ 1)
  rw [hf, Measure.entropy_const]
  simp

private lemma exists_interchange_logSobolev_witness_of_eq_three {n : ℕ}
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (hn : n = 3) :
    ∃ f : Perm (Fin n) → ℝ,
      (∀ σ, 0 < f σ) ∧
      0 < (uniformMeasure (Fin n)).entropy f ∧
      0 < interchangeDirichletForm f (fun σ ↦ Real.log (f σ)) ∧
      ((n : ℝ) - 1)⁻¹ * (uniformMeasure (Fin n)).entropy f ≤
        interchangeDirichletForm f (fun σ ↦ Real.log (f σ)) := by
  subst hn
  let f : Perm (Fin 3) → ℝ := fun σ ↦ if σ 0 = 0 then 2 else 1
  have hf : ∀ σ, 0 < f σ := fun σ ↦ by dsimp only [f]; split_ifs <;> norm_num
  have hnot : ¬ (f =ᵐ[uniformMeasure (Fin 3)] fun _ ↦ ∫ σ, f σ ∂uniformMeasure (Fin 3)) := by
    intro hae
    have h0 := ae_iff.mp hae
    have hid : f 1 = ∫ σ, f σ ∂uniformMeasure (Fin 3) := by
      by_contra hne
      have hne0 : uniformMeasure (Fin 3) {(1 : Perm (Fin 3))} ≠ 0 := by
        rw [uniformMeasure_singleton]
        simp
      have hpos : (0 : ENNReal) <
          uniformMeasure (Fin 3)
            {σ : Perm (Fin 3) | ¬ f σ = ∫ τ, f τ ∂uniformMeasure (Fin 3)} :=
        lt_of_lt_of_le (pos_iff_ne_zero.mpr hne0)
          (measure_mono (Set.singleton_subset_iff.mpr hne))
      exact hpos.ne' h0
    have hsw : f (swap 0 1) = ∫ σ, f σ ∂uniformMeasure (Fin 3) := by
      by_contra hne
      have hne0 : uniformMeasure (Fin 3) {(swap (0 : Fin 3) 1)} ≠ 0 := by
        rw [uniformMeasure_singleton]
        simp
      have hpos : (0 : ENNReal) <
          uniformMeasure (Fin 3)
            {σ : Perm (Fin 3) | ¬ f σ = ∫ τ, f τ ∂uniformMeasure (Fin 3)} :=
        lt_of_lt_of_le (pos_iff_ne_zero.mpr hne0)
          (measure_mono (Set.singleton_subset_iff.mpr hne))
      exact hpos.ne' h0
    have h1 : f 1 = 2 := by simp [f]
    have h2 : f (swap 0 1) = 1 := by
      dsimp only [f]
      rw [ite_eq_right_iff.mpr (by decide)]
    linarith
  have hf_int : Integrable f (uniformMeasure (Fin 3)) := integrable_uniformMeasure f
  have hf_log : Integrable (fun σ ↦ f σ * Real.log (f σ)) (uniformMeasure (Fin 3)) :=
    integrable_uniformMeasure _
  have hent_pos : 0 < (uniformMeasure (Fin 3)).entropy f := by
    have hnn := Measure.entropy_nonneg (uniformMeasure (Fin 3)) (ae_of_all _ fun σ ↦ (hf σ).le)
      hf_int hf_log
    refine lt_of_le_of_ne hnn fun h0 ↦ hnot ?_
    exact (Measure.entropy_eq_zero_iff (uniformMeasure (Fin 3)) (ae_of_all _ fun σ ↦ (hf σ).le)
      hf_int hf_log).mp h0.symm
  have hmls := inv_sub_one_mul_entropy_le_interchangeDirichletForm (n := 3) (by omega) f hf
  have hdir_pos : 0 < interchangeDirichletForm f (fun σ ↦ Real.log (f σ)) :=
    lt_of_lt_of_le (mul_pos (by norm_num) hent_pos) hmls
  exact ⟨f, hf, hent_pos, hdir_pos, hmls⟩

/-- Concrete `[Nontrivial]` witness on `Equiv.Perm (Fin 3)` (size `6`) verifying strict positivity
of both the functional entropy and the interchange Dirichlet form along with the sharp
`1 / (n - 1) = 1 / 2` modified log-Sobolev inequality. -/
theorem exists_interchange_logSobolev_witness_fin3 :
    ∃ (_ : MeasurableSpace (Perm (Fin 3)))
      (_ : MeasurableSingletonClass (Perm (Fin 3)))
      (f : Perm (Fin 3) → ℝ),
      (∀ σ, 0 < f σ) ∧
      0 < (uniformMeasure (Fin 3)).entropy f ∧
      0 < interchangeDirichletForm f (fun σ ↦ Real.log (f σ)) ∧
      ((3 : ℝ) - 1)⁻¹ * (uniformMeasure (Fin 3)).entropy f ≤
        interchangeDirichletForm f (fun σ ↦ Real.log (f σ)) :=
  ⟨⊤, inferInstance, @exists_interchange_logSobolev_witness_of_eq_three 3 ⊤ inferInstance rfl⟩

end EdgeCasesAndWitness

end Equiv.Perm
