module

public import PaperLib.Probability.RandomAssignment.Basic

/-!
# Quadratic Assignment Problems and Koopmans–Beckmann Trace Identities

This module develops Lawler's four-index Quadratic Assignment Problem (QAP), its diagonal
specialization to the Linear Assignment Problem (`ProbabilityTheory.matchingCost` and
`ProbabilityTheory.minAssignmentCost`), and the Koopmans–Beckmann two-matrix QAP formulation with
its permutation-matrix trace representations:

1. **Lawler's four-index Quadratic Assignment Problem**: the quadratic assignment objective
   `QuadraticAssignment.quadAssignmentCost`, optimal value
   `QuadraticAssignment.minQuadAssignmentCost`, chosen minimizer
   `QuadraticAssignment.optQuadAssignmentPerm`, and optimality predicate
   `QuadraticAssignment.IsQuadAssignmentMin`, together with linearity, monotonicity, reindexing
   invariance, finite-infimum attainment, constant-shift formulas, and diagonal specialization to
   `ProbabilityTheory.matchingCost` and `ProbabilityTheory.minAssignmentCost`.
2. **Koopmans–Beckmann matrix QAP and trace representations**: the two-matrix objective
   `QuadraticAssignment.koopmansBeckmannCost`, its equivalence with
   `QuadraticAssignment.quadAssignmentCost`, permutation-matrix conjugation
   `(σ.permMatrix ℝ * B * (σ.permMatrix ℝ)ᵀ) i k = B (σ i) (σ k)`, and the trace formulas
   `QuadraticAssignment.koopmansBeckmannCost_eq_trace_transpose_mul` and
   `QuadraticAssignment.koopmansBeckmannCost_eq_trace_mul_transpose`.
3. **Nontrivial two-point optimality and non-optimality witnesses**: explicit `Fin 2` diagonal
   witnesses showing that `QuadraticAssignment.IsQuadAssignmentMin` holds at a non-identity
   permutation and fails at a suboptimal permutation on a `[Nontrivial]` finite carrier.

## Main declarations

- `QuadraticAssignment.quadAssignmentCost`, `QuadraticAssignment.minQuadAssignmentCost`,
  `QuadraticAssignment.optQuadAssignmentPerm`, `QuadraticAssignment.IsQuadAssignmentMin`:
  Lawler four-index QAP objective, optimal value, chosen minimizer, and optimality predicate.
- `QuadraticAssignment.quadAssignmentCost_ite_eq_matchingCost`,
  `QuadraticAssignment.minQuadAssignmentCost_ite_eq_minAssignmentCost`: diagonal embedding of
  `ProbabilityTheory.matchingCost` and `ProbabilityTheory.minAssignmentCost` into QAP.
- `QuadraticAssignment.koopmansBeckmannCost`,
  `QuadraticAssignment.koopmansBeckmannCost_eq_quadAssignmentCost`,
  `QuadraticAssignment.permMatrix_mul_mul_transpose_permMatrix_apply`,
  `QuadraticAssignment.koopmansBeckmannCost_eq_trace_transpose_mul`,
  `QuadraticAssignment.koopmansBeckmannCost_eq_trace_mul_transpose`: Koopmans–Beckmann matrix QAP
  objective, permutation-matrix conjugation, and trace identities.
- `QuadraticAssignment.exists_nontrivial_isQuadAssignmentMin`,
  `QuadraticAssignment.exists_nontrivial_not_isQuadAssignmentMin`: `[Nontrivial]` positive and
  negative witnesses for `QuadraticAssignment.IsQuadAssignmentMin`.

## References

* Dennis Adelhütte, Frauke Liers, *Gamma counterparts for robust nonlinear combinatorial and
  discrete optimization*, arXiv:2304.01688 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace QuadraticAssignment

/-! ### Lawler's four-index Quadratic Assignment Problem -/

section LawlerQAP

open Finset

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Lawler's four-index Quadratic Assignment Problem (QAP) objective
$\sum_{i \in n} \sum_{k \in n} q(i, k, \sigma(i), \sigma(k))$ for a cost tensor
$q : n \to n \to n \to n \to \mathbb{R}$ and a permutation $\sigma \in \mathfrak{S}_n$. -/
def quadAssignmentCost (q : n → n → n → n → ℝ) (σ : Equiv.Perm n) : ℝ :=
  ∑ i : n, ∑ k : n, q i k (σ i) (σ k)

/-- Function-level definition of `quadAssignmentCost`. -/
lemma quadAssignmentCost_def (q : n → n → n → n → ℝ) :
    quadAssignmentCost q = fun σ ↦ ∑ i : n, ∑ k : n, q i k (σ i) (σ k) :=
  rfl

/-- Explicit double-sum formula for `quadAssignmentCost`. -/
@[grind =]
lemma quadAssignmentCost_eq_sum (q : n → n → n → n → ℝ) (σ : Equiv.Perm n) :
    quadAssignmentCost q σ = ∑ i : n, ∑ k : n, q i k (σ i) (σ k) :=
  rfl

/-- Evaluating `quadAssignmentCost` on the zero four-index tensor gives $0$. -/
@[simp, grind =]
lemma quadAssignmentCost_zero (σ : Equiv.Perm n) :
    quadAssignmentCost (0 : n → n → n → n → ℝ) σ = 0 := by
  simp [quadAssignmentCost_eq_sum]

/-- `quadAssignmentCost` is additive in the four-index cost tensor. -/
lemma quadAssignmentCost_add (q₁ q₂ : n → n → n → n → ℝ) (σ : Equiv.Perm n) :
    quadAssignmentCost (q₁ + q₂) σ = quadAssignmentCost q₁ σ + quadAssignmentCost q₂ σ := by
  simp [quadAssignmentCost_eq_sum, sum_add_distrib]

/-- Negating the four-index cost tensor negates `quadAssignmentCost`. -/
@[simp, grind =]
lemma quadAssignmentCost_neg (q : n → n → n → n → ℝ) (σ : Equiv.Perm n) :
    quadAssignmentCost (-q) σ = -quadAssignmentCost q σ := by
  simp [quadAssignmentCost_eq_sum, sum_neg_distrib]

/-- `quadAssignmentCost` is subtractive in the four-index cost tensor. -/
lemma quadAssignmentCost_sub (q₁ q₂ : n → n → n → n → ℝ) (σ : Equiv.Perm n) :
    quadAssignmentCost (q₁ - q₂) σ = quadAssignmentCost q₁ σ - quadAssignmentCost q₂ σ := by
  simp [quadAssignmentCost_eq_sum, sum_sub_distrib]

/-- Scalar multiplication of the four-index cost tensor factors out of `quadAssignmentCost`. -/
@[simp, grind =]
lemma quadAssignmentCost_smul (a : ℝ) (q : n → n → n → n → ℝ) (σ : Equiv.Perm n) :
    quadAssignmentCost (a • q) σ = a * quadAssignmentCost q σ := by
  simp [quadAssignmentCost_eq_sum, mul_sum]

/-- On a constant four-index cost tensor $r$, `quadAssignmentCost` equals $|n|^2 \cdot r$. -/
lemma quadAssignmentCost_const (r : ℝ) (σ : Equiv.Perm n) :
    quadAssignmentCost (fun _ _ _ _ ↦ r) σ = (Fintype.card n : ℝ) ^ 2 * r := by
  simp [quadAssignmentCost_eq_sum, sq, mul_assoc]

/-- At the identity permutation $1$, `quadAssignmentCost` evaluates
$\sum_{i, k} q(i, k, i, k)$. -/
lemma quadAssignmentCost_one (q : n → n → n → n → ℝ) :
    quadAssignmentCost q 1 = ∑ i : n, ∑ k : n, q i k i k :=
  rfl

/-- At `Equiv.refl n`, `quadAssignmentCost` evaluates $\sum_{i, k} q(i, k, i, k)$. -/
lemma quadAssignmentCost_refl (q : n → n → n → n → ℝ) :
    quadAssignmentCost q (Equiv.refl n) = ∑ i : n, ∑ k : n, q i k i k :=
  rfl

/-- Evaluating `quadAssignmentCost` at $\sigma^{-1}$ swaps the domain pair $(i, k)$ with the
codomain pair $(j, l)$ in the four-index tensor. -/
lemma quadAssignmentCost_inv (q : n → n → n → n → ℝ) (σ : Equiv.Perm n) :
    quadAssignmentCost q σ⁻¹ = quadAssignmentCost (fun i k j l ↦ q j l i k) σ := by
  rw [quadAssignmentCost_eq_sum, quadAssignmentCost_eq_sum,
    ← Equiv.sum_comp σ (fun i ↦ ∑ k : n, q i k (σ⁻¹ i) (σ⁻¹ k))]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← Equiv.sum_comp σ (fun k ↦ q (σ i) k (σ⁻¹ (σ i)) (σ⁻¹ k))]
  simp

/-- Simultaneously swapping $(i, k)$ and $(j, l)$ in the four-index tensor leaves
`quadAssignmentCost` invariant. -/
lemma quadAssignmentCost_flip (q : n → n → n → n → ℝ) (σ : Equiv.Perm n) :
    quadAssignmentCost (fun i k j l ↦ q k i l j) σ = quadAssignmentCost q σ := by
  rw [quadAssignmentCost_eq_sum, quadAssignmentCost_eq_sum, sum_comm]

/-- Pointwise dominance of four-index cost tensors implies monotonicity of `quadAssignmentCost`. -/
lemma quadAssignmentCost_mono {q₁ q₂ : n → n → n → n → ℝ}
    (hq : ∀ i k j l, q₁ i k j l ≤ q₂ i k j l) (σ : Equiv.Perm n) :
    quadAssignmentCost q₁ σ ≤ quadAssignmentCost q₂ σ :=
  sum_le_sum fun i _ ↦ sum_le_sum fun k _ ↦ hq i k (σ i) (σ k)

/-- A pointwise nonnegative four-index cost tensor has nonnegative `quadAssignmentCost`. -/
lemma quadAssignmentCost_nonneg {q : n → n → n → n → ℝ}
    (hq : ∀ i k j l, 0 ≤ q i k j l) (σ : Equiv.Perm n) :
    0 ≤ quadAssignmentCost q σ :=
  sum_nonneg fun i _ ↦ sum_nonneg fun k _ ↦ hq i k (σ i) (σ k)

/-- Reindexing a four-index cost tensor along an equivalence $e : m \simeq n$ conjugates the
permutation in `quadAssignmentCost`. -/
lemma quadAssignmentCost_reindex (e : m ≃ n) (q : n → n → n → n → ℝ) (σ : Equiv.Perm m) :
    quadAssignmentCost (fun i k j l ↦ q (e i) (e k) (e j) (e l)) σ =
      quadAssignmentCost q (e.symm.trans (σ.trans e)) := by
  rw [quadAssignmentCost_eq_sum, quadAssignmentCost_eq_sum, ← e.sum_comp]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← e.sum_comp]
  simp

/-- The optimal objective value
$\inf_{\sigma \in \mathfrak{S}_n} \sum_{i \in n} \sum_{k \in n} q(i, k, \sigma(i), \sigma(k))$
of Lawler's Quadratic Assignment Problem on a finite index type $n$. -/
noncomputable def minQuadAssignmentCost (q : n → n → n → n → ℝ) : ℝ :=
  sInf (Set.range (quadAssignmentCost q))

/-- Function-level definition of `minQuadAssignmentCost`. -/
lemma minQuadAssignmentCost_def :
    minQuadAssignmentCost (n := n) = fun q ↦ sInf (Set.range (quadAssignmentCost q)) :=
  rfl

/-- Characterization of `minQuadAssignmentCost` as the greatest lower bound of the range of
`quadAssignmentCost`. -/
lemma minQuadAssignmentCost_eq_sInf (q : n → n → n → n → ℝ) :
    minQuadAssignmentCost q = sInf (Set.range (quadAssignmentCost q)) :=
  rfl

/-- The range of `quadAssignmentCost` is nonempty, witnessed by `Equiv.refl n`. -/
lemma range_quadAssignmentCost_nonempty (q : n → n → n → n → ℝ) :
    (Set.range (quadAssignmentCost q)).Nonempty :=
  ⟨quadAssignmentCost q (Equiv.refl n), Equiv.refl n, rfl⟩

/-- The range of `quadAssignmentCost` on a finite index type is bounded below. -/
lemma bddBelow_range_quadAssignmentCost (q : n → n → n → n → ℝ) :
    BddBelow (Set.range (quadAssignmentCost q)) :=
  (Set.finite_range (quadAssignmentCost q)).bddBelow

/-- Every permutation $\sigma \in \mathfrak{S}_n$ has quadratic assignment cost at least
`minQuadAssignmentCost`. -/
theorem minQuadAssignmentCost_le (q : n → n → n → n → ℝ) (σ : Equiv.Perm n) :
    minQuadAssignmentCost q ≤ quadAssignmentCost q σ :=
  csInf_le (bddBelow_range_quadAssignmentCost q) ⟨σ, rfl⟩

/-- Any uniform lower bound on `quadAssignmentCost` across all permutations is at most
`minQuadAssignmentCost`. -/
lemma le_minQuadAssignmentCost {q : n → n → n → n → ℝ} {b : ℝ}
    (hb : ∀ σ : Equiv.Perm n, b ≤ quadAssignmentCost q σ) :
    b ≤ minQuadAssignmentCost q :=
  le_csInf (range_quadAssignmentCost_nonempty q) <| by
    rintro _ ⟨σ, rfl⟩
    exact hb σ

/-- Universal lower-bound characterization of `minQuadAssignmentCost`. -/
theorem le_minQuadAssignmentCost_iff {q : n → n → n → n → ℝ} {b : ℝ} :
    b ≤ minQuadAssignmentCost q ↔ ∀ σ : Equiv.Perm n, b ≤ quadAssignmentCost q σ :=
  ⟨fun hb σ ↦ hb.trans (minQuadAssignmentCost_le q σ), le_minQuadAssignmentCost⟩

/-- Upper bound on `minQuadAssignmentCost` by the identity permutation cost
$\sum_{i, k} q(i, k, i, k)$. -/
theorem minQuadAssignmentCost_le_sum_diag (q : n → n → n → n → ℝ) :
    minQuadAssignmentCost q ≤ ∑ i : n, ∑ k : n, q i k i k :=
  minQuadAssignmentCost_le q 1

/-- Attainment of the optimal value in Lawler's Quadratic Assignment Problem: there exists a
permutation $\sigma \in \mathfrak{S}_n$ achieving `minQuadAssignmentCost`. -/
theorem exists_quadAssignmentCost_eq_minQuadAssignmentCost (q : n → n → n → n → ℝ) :
    ∃ σ : Equiv.Perm n, quadAssignmentCost q σ = minQuadAssignmentCost q := by
  simpa [minQuadAssignmentCost_eq_sInf, eq_comm] using
    (Set.finite_range (quadAssignmentCost q)).isCompact.sInf_mem
      (range_quadAssignmentCost_nonempty q)

/-- A chosen optimal permutation minimizing `quadAssignmentCost` for a tensor $q$. -/
noncomputable def optQuadAssignmentPerm (q : n → n → n → n → ℝ) : Equiv.Perm n :=
  (exists_quadAssignmentCost_eq_minQuadAssignmentCost q).choose

/-- Function-level definition of `optQuadAssignmentPerm`. -/
lemma optQuadAssignmentPerm_def (q : n → n → n → n → ℝ) :
    optQuadAssignmentPerm q = (exists_quadAssignmentCost_eq_minQuadAssignmentCost q).choose :=
  rfl

/-- The chosen optimal permutation `optQuadAssignmentPerm` attains `minQuadAssignmentCost`. -/
@[simp, grind =]
lemma quadAssignmentCost_optQuadAssignmentPerm (q : n → n → n → n → ℝ) :
    quadAssignmentCost q (optQuadAssignmentPerm q) = minQuadAssignmentCost q :=
  (exists_quadAssignmentCost_eq_minQuadAssignmentCost q).choose_spec

/-- When equality on $n$ is decidable, `minQuadAssignmentCost` coincides with the finite infimum
over `Finset.univ` of `quadAssignmentCost`. -/
theorem minQuadAssignmentCost_eq_inf' [DecidableEq n] (q : n → n → n → n → ℝ) :
    minQuadAssignmentCost q = Finset.univ.inf' Finset.univ_nonempty (quadAssignmentCost q) := by
  apply le_antisymm
  · exact le_inf' _ _ fun σ _ ↦ minQuadAssignmentCost_le q σ
  · exact le_minQuadAssignmentCost fun σ ↦ inf'_le _ (mem_univ σ)

/-- The optimal quadratic assignment cost of the zero tensor is $0$. -/
@[simp]
lemma minQuadAssignmentCost_zero :
    minQuadAssignmentCost (0 : n → n → n → n → ℝ) = 0 :=
  le_antisymm (by simpa using minQuadAssignmentCost_le (0 : n → n → n → n → ℝ) 1)
    (le_minQuadAssignmentCost fun _ ↦ by simp)

/-- On an empty index type, `minQuadAssignmentCost` is $0$. -/
lemma minQuadAssignmentCost_isEmpty [IsEmpty n] (q : n → n → n → n → ℝ) :
    minQuadAssignmentCost q = 0 :=
  le_antisymm (by simpa using minQuadAssignmentCost_le_sum_diag q)
    (le_minQuadAssignmentCost fun _ ↦ by simp [quadAssignmentCost_eq_sum])

/-- On a constant four-index tensor $r$, `minQuadAssignmentCost` equals $|n|^2 \cdot r$. -/
lemma minQuadAssignmentCost_const (r : ℝ) :
    minQuadAssignmentCost (fun _ _ _ _ : n ↦ r) = (Fintype.card n : ℝ) ^ 2 * r :=
  le_antisymm
    (by simpa [quadAssignmentCost_const] using
      minQuadAssignmentCost_le (fun _ _ _ _ : n ↦ r) 1)
    (le_minQuadAssignmentCost fun σ ↦ (quadAssignmentCost_const r σ).symm.le)

/-- Pointwise dominance of four-index tensors implies monotonicity of `minQuadAssignmentCost`. -/
lemma minQuadAssignmentCost_mono {q₁ q₂ : n → n → n → n → ℝ}
    (hq : ∀ i k j l, q₁ i k j l ≤ q₂ i k j l) :
    minQuadAssignmentCost q₁ ≤ minQuadAssignmentCost q₂ :=
  le_minQuadAssignmentCost fun σ ↦
    (minQuadAssignmentCost_le q₁ σ).trans (quadAssignmentCost_mono hq σ)

/-- A pointwise nonnegative four-index tensor has nonnegative `minQuadAssignmentCost`. -/
lemma minQuadAssignmentCost_nonneg {q : n → n → n → n → ℝ} (hq : ∀ i k j l, 0 ≤ q i k j l) :
    0 ≤ minQuadAssignmentCost q :=
  le_minQuadAssignmentCost fun σ ↦ quadAssignmentCost_nonneg hq σ

/-- Positive homogeneity of `minQuadAssignmentCost` under nonnegative scalar multiplication. -/
theorem minQuadAssignmentCost_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (q : n → n → n → n → ℝ) :
    minQuadAssignmentCost (c • q) = c * minQuadAssignmentCost q := by
  apply le_antisymm
  · calc
      minQuadAssignmentCost (c • q)
          ≤ quadAssignmentCost (c • q) (optQuadAssignmentPerm q) :=
        minQuadAssignmentCost_le (c • q) (optQuadAssignmentPerm q)
      _ = c * minQuadAssignmentCost q := by
        rw [quadAssignmentCost_smul, quadAssignmentCost_optQuadAssignmentPerm]
  · refine le_minQuadAssignmentCost fun σ ↦ ?_
    rw [quadAssignmentCost_smul]
    exact mul_le_mul_of_nonneg_left (minQuadAssignmentCost_le q σ) hc

/-- Simultaneously swapping $(i, k)$ and $(j, l)$ in $q$ preserves `minQuadAssignmentCost`. -/
lemma minQuadAssignmentCost_flip (q : n → n → n → n → ℝ) :
    minQuadAssignmentCost (fun i k j l ↦ q k i l j) = minQuadAssignmentCost q := by
  simp_rw [minQuadAssignmentCost_eq_sInf, funext (quadAssignmentCost_flip q)]

/-- Interchanging the domain pair $(i, k)$ with the codomain pair $(j, l)$ preserves
`minQuadAssignmentCost`. -/
lemma minQuadAssignmentCost_swap_pairs (q : n → n → n → n → ℝ) :
    minQuadAssignmentCost (fun i k j l ↦ q j l i k) = minQuadAssignmentCost q := by
  apply le_antisymm
  · exact le_minQuadAssignmentCost fun σ ↦ by
      rw [← quadAssignmentCost_inv]
      exact minQuadAssignmentCost_le _ σ⁻¹
  · exact le_minQuadAssignmentCost fun σ ↦ by
      rw [← quadAssignmentCost_inv]
      exact minQuadAssignmentCost_le q σ⁻¹

/-- Reindexing a four-index cost tensor along an equivalence $e : m \simeq n$ preserves
`minQuadAssignmentCost`. -/
lemma minQuadAssignmentCost_reindex (e : m ≃ n) (q : n → n → n → n → ℝ) :
    minQuadAssignmentCost (fun i k j l ↦ q (e i) (e k) (e j) (e l)) = minQuadAssignmentCost q := by
  apply le_antisymm
  · exact le_minQuadAssignmentCost fun σ ↦ by
      have h := minQuadAssignmentCost_le
        (fun i k j l ↦ q (e i) (e k) (e j) (e l)) (e.trans (σ.trans e.symm))
      rw [quadAssignmentCost_reindex] at h
      have heq : e.symm.trans ((e.trans (σ.trans e.symm)).trans e) = σ := by
        ext x
        simp
      rwa [heq] at h
  · exact le_minQuadAssignmentCost fun σ ↦ by
      rw [quadAssignmentCost_reindex]
      exact minQuadAssignmentCost_le q _

/-- Diagonal embedding of the Linear Assignment Problem into Lawler's QAP: concentrating the
four-index tensor along $i = k$ recovers `ProbabilityTheory.matchingCost`. -/
theorem quadAssignmentCost_ite_eq_matchingCost [DecidableEq n] (c : n → n → ℝ)
    (σ : Equiv.Perm n) :
    quadAssignmentCost (fun i k j _ ↦ if i = k then c i j else 0) σ =
      ProbabilityTheory.matchingCost c σ := by
  simp [quadAssignmentCost_eq_sum, ProbabilityTheory.matchingCost_apply]

/-- Diagonal embedding of optimal values: `minQuadAssignmentCost` of the diagonal four-index tensor
$q(i, k, j, l) = \mathbf{1}_{i = k} c(i, j)$ coincides with
`ProbabilityTheory.minAssignmentCost`. -/
theorem minQuadAssignmentCost_ite_eq_minAssignmentCost [DecidableEq n] (c : n → n → ℝ) :
    minQuadAssignmentCost (fun i k j _ ↦ if i = k then c i j else 0) =
      ProbabilityTheory.minAssignmentCost c := by
  simp_rw [minQuadAssignmentCost_eq_sInf, ProbabilityTheory.minAssignmentCost_apply,
    funext (quadAssignmentCost_ite_eq_matchingCost c)]

/-- Codomain-diagonal embedding of the Linear Assignment Problem into Lawler's QAP: concentrating
the four-index tensor along $j = l$ recovers `ProbabilityTheory.matchingCost`. -/
theorem quadAssignmentCost_ite_right_eq_matchingCost [DecidableEq n] (c : n → n → ℝ)
    (σ : Equiv.Perm n) :
    quadAssignmentCost (fun i _ j l ↦ if j = l then c i j else 0) σ =
      ProbabilityTheory.matchingCost c σ := by
  simp [quadAssignmentCost_eq_sum, ProbabilityTheory.matchingCost_apply]

/-- Codomain-diagonal embedding of optimal values: `minQuadAssignmentCost` of the codomain-diagonal
four-index tensor $q(i, k, j, l) = \mathbf{1}_{j = l} c(i, j)$ coincides with
`ProbabilityTheory.minAssignmentCost`. -/
theorem minQuadAssignmentCost_ite_right_eq_minAssignmentCost [DecidableEq n] (c : n → n → ℝ) :
    minQuadAssignmentCost (fun i _ j l ↦ if j = l then c i j else 0) =
      ProbabilityTheory.minAssignmentCost c := by
  simp_rw [minQuadAssignmentCost_eq_sInf, ProbabilityTheory.minAssignmentCost_apply,
    funext (quadAssignmentCost_ite_right_eq_matchingCost c)]

/-- Optimality predicate for Lawler's QAP: $\sigma \in \mathfrak{S}_n$ minimizes
`quadAssignmentCost` for $q$ if its cost is at most that of every $\tau \in \mathfrak{S}_n$. -/
def IsQuadAssignmentMin (q : n → n → n → n → ℝ) (σ : Equiv.Perm n) : Prop :=
  ∀ τ : Equiv.Perm n, quadAssignmentCost q σ ≤ quadAssignmentCost q τ

/-- Definitional equality for `IsQuadAssignmentMin`. -/
lemma isQuadAssignmentMin_def (q : n → n → n → n → ℝ) (σ : Equiv.Perm n) :
    IsQuadAssignmentMin q σ = ∀ τ : Equiv.Perm n, quadAssignmentCost q σ ≤ quadAssignmentCost q τ :=
  rfl

/-- Definitional unfolding equivalence for `IsQuadAssignmentMin`. -/
@[simp, grind =]
lemma isQuadAssignmentMin_iff (q : n → n → n → n → ℝ) (σ : Equiv.Perm n) :
    IsQuadAssignmentMin q σ ↔
      ∀ τ : Equiv.Perm n, quadAssignmentCost q σ ≤ quadAssignmentCost q τ :=
  Iff.rfl

/-- A permutation satisfies `IsQuadAssignmentMin` if and only if its quadratic cost equals
`minQuadAssignmentCost`. -/
theorem isQuadAssignmentMin_iff_cost_eq_min (q : n → n → n → n → ℝ) (σ : Equiv.Perm n) :
    IsQuadAssignmentMin q σ ↔ quadAssignmentCost q σ = minQuadAssignmentCost q :=
  ⟨fun h ↦ le_antisymm (le_minQuadAssignmentCost h) (minQuadAssignmentCost_le q σ),
    fun h τ ↦ h.le.trans (minQuadAssignmentCost_le q τ)⟩

/-- The chosen permutation `optQuadAssignmentPerm` satisfies `IsQuadAssignmentMin`. -/
lemma isQuadAssignmentMin_optQuadAssignmentPerm (q : n → n → n → n → ℝ) :
    IsQuadAssignmentMin q (optQuadAssignmentPerm q) :=
  (isQuadAssignmentMin_iff_cost_eq_min q _).mpr (quadAssignmentCost_optQuadAssignmentPerm q)

/-- Every Quadratic Assignment Problem instance on a finite index type admits an optimal
permutation satisfying `IsQuadAssignmentMin`. -/
theorem exists_isQuadAssignmentMin (q : n → n → n → n → ℝ) :
    ∃ σ : Equiv.Perm n, IsQuadAssignmentMin q σ :=
  ⟨optQuadAssignmentPerm q, isQuadAssignmentMin_optQuadAssignmentPerm q⟩

/-- Reindexing invariance of `IsQuadAssignmentMin` along an equivalence $e : m \simeq n$. -/
lemma isQuadAssignmentMin_reindex_iff (e : m ≃ n) (q : n → n → n → n → ℝ) (σ : Equiv.Perm m) :
    IsQuadAssignmentMin (fun i k j l ↦ q (e i) (e k) (e j) (e l)) σ ↔
      IsQuadAssignmentMin q (e.symm.trans (σ.trans e)) := by
  rw [isQuadAssignmentMin_iff_cost_eq_min, isQuadAssignmentMin_iff_cost_eq_min,
    quadAssignmentCost_reindex, minQuadAssignmentCost_reindex]

/-- Diagonal optimality bridge: $\sigma$ satisfies `IsQuadAssignmentMin` for the diagonal tensor
$q(i, k, j, l) = \mathbf{1}_{i = k} c(i, j)$ if and only if `ProbabilityTheory.matchingCost c σ`
attains `ProbabilityTheory.minAssignmentCost c`. -/
theorem isQuadAssignmentMin_ite_iff [DecidableEq n] (c : n → n → ℝ) (σ : Equiv.Perm n) :
    IsQuadAssignmentMin (fun i k j _ ↦ if i = k then c i j else 0) σ ↔
      ProbabilityTheory.matchingCost c σ = ProbabilityTheory.minAssignmentCost c := by
  rw [isQuadAssignmentMin_iff_cost_eq_min, quadAssignmentCost_ite_eq_matchingCost,
    minQuadAssignmentCost_ite_eq_minAssignmentCost]

/-- If a permutation functional $f : \mathfrak{S}_n \to \mathbb{R}$ differs from
`quadAssignmentCost` by an additive constant $C$, its infimum over $\mathfrak{S}_n$ equals
$C$ plus `minQuadAssignmentCost`. -/
lemma sInf_range_eq_add_minQuadAssignmentCost_of_eq_add {f : Equiv.Perm n → ℝ}
    {q : n → n → n → n → ℝ} {C : ℝ}
    (hf : ∀ σ : Equiv.Perm n, f σ = C + quadAssignmentCost q σ) :
    sInf (Set.range f) = C + minQuadAssignmentCost q := by
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := exists_quadAssignmentCost_eq_minQuadAssignmentCost q
    rw [← hσ, ← hf σ]
    exact csInf_le (Set.finite_range f).bddBelow ⟨σ, rfl⟩
  · refine le_csInf (Set.range_nonempty f) ?_
    rintro _ ⟨σ, rfl⟩
    rw [hf σ]
    linarith [minQuadAssignmentCost_le q σ]

/-- Adding a constant $r$ to every entry of a four-index tensor shifts `minQuadAssignmentCost` by
$|n|^2 \cdot r$. -/
lemma minQuadAssignmentCost_add_const (q : n → n → n → n → ℝ) (r : ℝ) :
    minQuadAssignmentCost (fun i k j l ↦ r + q i k j l) =
      (Fintype.card n : ℝ) ^ 2 * r + minQuadAssignmentCost q := by
  refine sInf_range_eq_add_minQuadAssignmentCost_of_eq_add fun σ ↦ ?_
  rw [← quadAssignmentCost_const r σ, ← quadAssignmentCost_add]
  rfl

/-- Adding a constant $r$ to every entry of $q$ leaves `IsQuadAssignmentMin` invariant. -/
lemma isQuadAssignmentMin_add_const_iff (q : n → n → n → n → ℝ) (r : ℝ) (σ : Equiv.Perm n) :
    IsQuadAssignmentMin (fun i k j l ↦ r + q i k j l) σ ↔ IsQuadAssignmentMin q σ := by
  rw [isQuadAssignmentMin_iff_cost_eq_min, isQuadAssignmentMin_iff_cost_eq_min,
    minQuadAssignmentCost_add_const]
  have hcost : quadAssignmentCost (fun i k j l ↦ r + q i k j l) σ =
      (Fintype.card n : ℝ) ^ 2 * r + quadAssignmentCost q σ := by
    rw [← quadAssignmentCost_const r σ, ← quadAssignmentCost_add]
    rfl
  rw [hcost, add_right_inj]

end LawlerQAP

/-! ### Koopmans–Beckmann two-matrix QAP and trace representations -/

section KoopmansBeckmannQAP

open Finset
open scoped Matrix

variable {n : Type*} [Fintype n]

/-- The Koopmans–Beckmann Quadratic Assignment Problem objective
$\sum_{i \in n} \sum_{k \in n} A_{i, k} B_{\sigma(i), \sigma(k)}$ for flow/weight matrix $A$ and
distance/interaction matrix $B$ at permutation $\sigma \in \mathfrak{S}_n$. -/
def koopmansBeckmannCost (A B : Matrix n n ℝ) (σ : Equiv.Perm n) : ℝ :=
  ∑ i : n, ∑ k : n, A i k * B (σ i) (σ k)

/-- Function-level definition of `koopmansBeckmannCost`. -/
lemma koopmansBeckmannCost_def (A B : Matrix n n ℝ) :
    koopmansBeckmannCost A B = fun σ ↦ ∑ i : n, ∑ k : n, A i k * B (σ i) (σ k) :=
  rfl

/-- Explicit double-sum formula for `koopmansBeckmannCost`. -/
@[grind =]
lemma koopmansBeckmannCost_eq_sum (A B : Matrix n n ℝ) (σ : Equiv.Perm n) :
    koopmansBeckmannCost A B σ = ∑ i : n, ∑ k : n, A i k * B (σ i) (σ k) :=
  rfl

/-- `koopmansBeckmannCost` is the rank-one factored specialization of `quadAssignmentCost` with
$q(i, k, j, l) = A_{i, k} B_{j, l}$. -/
theorem koopmansBeckmannCost_eq_quadAssignmentCost (A B : Matrix n n ℝ) (σ : Equiv.Perm n) :
    koopmansBeckmannCost A B σ = quadAssignmentCost (fun i k j l ↦ A i k * B j l) σ :=
  rfl

/-- The infimum of `koopmansBeckmannCost` over $\mathfrak{S}_n$ coincides with
`minQuadAssignmentCost` for $q(i, k, j, l) = A_{i, k} B_{j, l}$. -/
theorem sInf_range_koopmansBeckmannCost_eq_minQuadAssignmentCost (A B : Matrix n n ℝ) :
    sInf (Set.range (koopmansBeckmannCost A B)) =
      minQuadAssignmentCost (fun i k j l ↦ A i k * B j l) :=
  rfl

/-- Evaluating `koopmansBeckmannCost` with zero left matrix gives $0$. -/
@[simp, grind =]
lemma koopmansBeckmannCost_zero_left (B : Matrix n n ℝ) (σ : Equiv.Perm n) :
    koopmansBeckmannCost 0 B σ = 0 := by
  simp [koopmansBeckmannCost_eq_sum]

/-- Evaluating `koopmansBeckmannCost` with zero right matrix gives $0$. -/
@[simp, grind =]
lemma koopmansBeckmannCost_zero_right (A : Matrix n n ℝ) (σ : Equiv.Perm n) :
    koopmansBeckmannCost A 0 σ = 0 := by
  simp [koopmansBeckmannCost_eq_sum]

/-- `koopmansBeckmannCost` is additive in the left matrix $A$. -/
lemma koopmansBeckmannCost_add_left (A₁ A₂ B : Matrix n n ℝ) (σ : Equiv.Perm n) :
    koopmansBeckmannCost (A₁ + A₂) B σ =
      koopmansBeckmannCost A₁ B σ + koopmansBeckmannCost A₂ B σ := by
  simp [koopmansBeckmannCost_eq_sum, add_mul, sum_add_distrib]

/-- `koopmansBeckmannCost` is additive in the right matrix $B$. -/
lemma koopmansBeckmannCost_add_right (A B₁ B₂ : Matrix n n ℝ) (σ : Equiv.Perm n) :
    koopmansBeckmannCost A (B₁ + B₂) σ =
      koopmansBeckmannCost A B₁ σ + koopmansBeckmannCost A B₂ σ := by
  simp [koopmansBeckmannCost_eq_sum, mul_add, sum_add_distrib]

/-- Scalar multiplication in the left matrix factors out of `koopmansBeckmannCost`. -/
@[simp, grind =]
lemma koopmansBeckmannCost_smul_left (c : ℝ) (A B : Matrix n n ℝ) (σ : Equiv.Perm n) :
    koopmansBeckmannCost (c • A) B σ = c * koopmansBeckmannCost A B σ := by
  simp [koopmansBeckmannCost_eq_sum, mul_assoc, mul_sum]

/-- Scalar multiplication in the right matrix factors out of `koopmansBeckmannCost`. -/
@[simp, grind =]
lemma koopmansBeckmannCost_smul_right (c : ℝ) (A B : Matrix n n ℝ) (σ : Equiv.Perm n) :
    koopmansBeckmannCost A (c • B) σ = c * koopmansBeckmannCost A B σ := by
  simp only [koopmansBeckmannCost_eq_sum, Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- Inverting the permutation interchanges the two matrices in `koopmansBeckmannCost`. -/
lemma koopmansBeckmannCost_inv (A B : Matrix n n ℝ) (σ : Equiv.Perm n) :
    koopmansBeckmannCost A B σ⁻¹ = koopmansBeckmannCost B A σ := by
  rw [koopmansBeckmannCost_eq_sum, koopmansBeckmannCost_eq_sum,
    ← Equiv.sum_comp σ (fun i ↦ ∑ k : n, A i k * B (σ⁻¹ i) (σ⁻¹ k))]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← Equiv.sum_comp σ (fun k ↦ A (σ i) k * B (σ⁻¹ (σ i)) (σ⁻¹ k))]
  refine sum_congr rfl fun k _ ↦ ?_
  simp [mul_comm]

/-- Simultaneous transposition of $A$ and $B$ leaves `koopmansBeckmannCost` invariant. -/
lemma koopmansBeckmannCost_transpose (A B : Matrix n n ℝ) (σ : Equiv.Perm n) :
    koopmansBeckmannCost Aᵀ Bᵀ σ = koopmansBeckmannCost A B σ := by
  simp only [koopmansBeckmannCost_eq_sum, Matrix.transpose_apply]
  exact sum_comm

/-- For entrywise nonnegative matrices $A$ and $B$, `koopmansBeckmannCost` is nonnegative. -/
lemma koopmansBeckmannCost_nonneg {A B : Matrix n n ℝ}
    (hA : ∀ i k, 0 ≤ A i k) (hB : ∀ j l, 0 ≤ B j l) (σ : Equiv.Perm n) :
    0 ≤ koopmansBeckmannCost A B σ := by
  rw [koopmansBeckmannCost_eq_quadAssignmentCost]
  exact quadAssignmentCost_nonneg (fun i k j l ↦ mul_nonneg (hA i k) (hB j l)) σ

/-- Conjugating a matrix $B$ by the permutation matrix
$P_\sigma = \sigma.\mathrm{permMatrix}\;\mathbb{R}$ permutes both row and column indices according
to $\sigma$: $(P_\sigma B P_\sigma^\top)_{i, k} = B_{\sigma(i), \sigma(k)}$. -/
theorem permMatrix_mul_mul_transpose_permMatrix_apply [DecidableEq n] (B : Matrix n n ℝ)
    (σ : Equiv.Perm n) (i k : n) :
    (σ.permMatrix ℝ * B * (σ.permMatrix ℝ)ᵀ) i k = B (σ i) (σ k) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  simp

/-- `koopmansBeckmannCost` equals the Frobenius pairing
$\sum_{i, k} A_{i, k} (P_\sigma B P_\sigma^\top)_{i, k}$. -/
theorem koopmansBeckmannCost_eq_sum_permMatrix_conj [DecidableEq n] (A B : Matrix n n ℝ)
    (σ : Equiv.Perm n) :
    koopmansBeckmannCost A B σ =
      ∑ i : n, ∑ k : n, A i k * (σ.permMatrix ℝ * B * (σ.permMatrix ℝ)ᵀ) i k := by
  rw [koopmansBeckmannCost_eq_sum]
  simp_rw [permMatrix_mul_mul_transpose_permMatrix_apply]

/-- Trace representation of `koopmansBeckmannCost` via the permutation matrix
$P_\sigma = \sigma.\mathrm{permMatrix}\;\mathbb{R}$:
$\sum_{i, k} A_{i, k} B_{\sigma(i), \sigma(k)} = \mathrm{tr}(A^\top P_\sigma B P_\sigma^\top)$. -/
theorem koopmansBeckmannCost_eq_trace_transpose_mul [DecidableEq n] (A B : Matrix n n ℝ)
    (σ : Equiv.Perm n) :
    koopmansBeckmannCost A B σ = (Aᵀ * σ.permMatrix ℝ * B * (σ.permMatrix ℝ)ᵀ).trace := by
  rw [koopmansBeckmannCost_eq_sum_permMatrix_conj]
  have htrace : ∀ M : Matrix n n ℝ, (∑ i : n, ∑ k : n, A i k * M i k) = (Aᵀ * M).trace := by
    intro M
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact sum_comm
  rw [htrace]
  simp only [Matrix.mul_assoc]

/-- Companion trace representation of `koopmansBeckmannCost` via the permutation matrix $P_\sigma$:
$\sum_{i, k} A_{i, k} B_{\sigma(i), \sigma(k)} = \mathrm{tr}(A P_\sigma B^\top P_\sigma^\top)$. -/
theorem koopmansBeckmannCost_eq_trace_mul_transpose [DecidableEq n] (A B : Matrix n n ℝ)
    (σ : Equiv.Perm n) :
    koopmansBeckmannCost A B σ = (A * σ.permMatrix ℝ * Bᵀ * (σ.permMatrix ℝ)ᵀ).trace := by
  rw [koopmansBeckmannCost_eq_trace_transpose_mul, ← Matrix.trace_transpose]
  have hmul : (Aᵀ * σ.permMatrix ℝ * B * (σ.permMatrix ℝ)ᵀ)ᵀ =
      (σ.permMatrix ℝ * Bᵀ * (σ.permMatrix ℝ)ᵀ) * A := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hmul, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

end KoopmansBeckmannQAP

/-! ### Two-point optimality and non-optimality witnesses -/

section TwoPointWitnesses

/-- Off-diagonal linear cost array on `Fin 2` penalizing fixed points: $c(i, j) = 1$ if $i = j$
and $0$ otherwise. -/
private def twoPointSwapLinearCost (i j : Fin 2) : ℝ :=
  if i = j then 1 else 0

/-- Diagonal four-index cost tensor on `Fin 2` associated with `twoPointSwapLinearCost`. -/
private def twoPointSwapTensor : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ :=
  fun i k j _ ↦ if i = k then twoPointSwapLinearCost i j else 0

private lemma isQuadAssignmentMin_twoPointSwapTensor_swap :
    IsQuadAssignmentMin twoPointSwapTensor (Equiv.swap 0 1) := by
  change IsQuadAssignmentMin (fun i k j _ ↦ if i = k then twoPointSwapLinearCost i j else 0)
    (Equiv.swap 0 1)
  rw [isQuadAssignmentMin_ite_iff, ProbabilityTheory.matchingCost_apply, Fin.sum_univ_two,
    ProbabilityTheory.minAssignmentCost_fin_two]
  have h0 : (Equiv.swap (0 : Fin 2) 1) 0 = 1 := by decide
  have h1 : (Equiv.swap (0 : Fin 2) 1) 1 = 0 := by decide
  rw [h0, h1]
  simp [twoPointSwapLinearCost]

private lemma not_isQuadAssignmentMin_twoPointSwapTensor_one :
    ¬ IsQuadAssignmentMin twoPointSwapTensor 1 := by
  change ¬ IsQuadAssignmentMin (fun i k j _ ↦ if i = k then twoPointSwapLinearCost i j else 0) 1
  rw [isQuadAssignmentMin_ite_iff, ProbabilityTheory.matchingCost_apply, Fin.sum_univ_two,
    ProbabilityTheory.minAssignmentCost_fin_two]
  simp [twoPointSwapLinearCost]

/-- Positive non-vacuity witness on a nontrivial finite type for `IsQuadAssignmentMin` with a
non-identity permutation. -/
theorem exists_nontrivial_isQuadAssignmentMin :
    ∃ (k : Type) (_ : Nontrivial k) (_ : Fintype k) (q : k → k → k → k → ℝ)
      (σ : Equiv.Perm k) (_ : σ ≠ 1), IsQuadAssignmentMin q σ := by
  refine ⟨Fin 2, inferInstance, inferInstance, twoPointSwapTensor, Equiv.swap 0 1, ?_,
    isQuadAssignmentMin_twoPointSwapTensor_swap⟩
  decide

/-- Negative non-tautology witness on a nontrivial finite type for `IsQuadAssignmentMin`. -/
theorem exists_nontrivial_not_isQuadAssignmentMin :
    ∃ (k : Type) (_ : Nontrivial k) (_ : Fintype k) (q : k → k → k → k → ℝ)
      (σ : Equiv.Perm k), ¬ IsQuadAssignmentMin q σ :=
  ⟨Fin 2, inferInstance, inferInstance, twoPointSwapTensor, 1,
    not_isQuadAssignmentMin_twoPointSwapTensor_one⟩

end TwoPointWitnesses

end QuadraticAssignment
