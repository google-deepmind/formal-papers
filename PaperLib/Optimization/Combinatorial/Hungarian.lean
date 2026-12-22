module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rectangular Bipartite Assignment and Hungarian Strong Duality

This module develops rectangular maximum-weight bipartite matching, full assignment matrices,
potential-pair weak duality and complementary slackness, and the Hungarian / König–Egerváry strong
duality theorem for rectangular real weight matrices `w : ι → κ → ℝ`:

1. **Bipartite matchings, full assignments, and dual feasibility**:
   `IsBipartiteMatching`, `IsFullAssignment`, `assignmentMatrix`, and `IsDualAssignmentFeasible`,
   together with `_def` and `@[simp, grind =]` characterizations, dot-notation accessors,
   `isFullAssignment_assignmentMatrix`, `isBipartiteMatching_assignmentMatrix`,
   `sum_assignmentMatrix_mul`, and the bijection `existsUnique_embedding_of_isFullAssignment`.
2. **Weak duality and complementary slackness**:
   `bipartite_assignment_weak_duality`, `bipartite_assignment_complementary_slackness_iff`,
   `isFullAssignment_weak_duality`, `isFullAssignment_complementary_slackness_iff`,
   `bipartite_matching_weak_duality`, and `bipartite_matching_complementary_slackness_iff`.
3. **Hungarian / König–Egerváry strong duality and global optimality**:
   `exists_optimal_bipartite_assignment` (via `Fintype.equivFin` reduction to `Fin K → Fin N → ℝ`
   with `K ≤ N`, induction on the matched row count `m ≤ K`, alternating-tree reachability in the
   equality subgraph, augmenting-path flipping, and primal-dual `δ`-updates),
   `exists_optimal_bipartite_assignment_of_nonneg`, `exists_isMaxOn_assignment_weight`,
   `exists_isMaxOn_fullAssignment_weight`, `exists_isMaxOn_matching_weight_of_nonneg`, and
   `exists_isMinOn_dual_assignment`.
4. **Concrete `Fin 2 × Fin 3` witnesses and rectangular sharpness**:
   explicit `Fin 2 × Fin 3` primal-dual optimality and suboptimality witnesses
   (`hungarianWitnessWeights`, `hungarianWitnessEmbedding`, `hungarianWitnessRowPot`,
   `hungarianWitnessColPot`), together with general and `Fin 3 × Fin 2` sharpness theorems when
   `Fintype.card κ < Fintype.card ι`.

## Main declarations

- `Optimization.IsBipartiteMatching`, `Optimization.isBipartiteMatching_def`,
  `Optimization.isBipartiteMatching_iff`, `Optimization.IsFullAssignment`,
  `Optimization.isFullAssignment_def`, `Optimization.isFullAssignment_iff`,
  `Optimization.assignmentMatrix`, `Optimization.assignmentMatrix_def`,
  `Optimization.assignmentMatrix_apply`, `Optimization.isFullAssignment_assignmentMatrix`,
  `Optimization.isBipartiteMatching_assignmentMatrix`, `Optimization.sum_assignmentMatrix_mul`,
  `Optimization.existsUnique_embedding_of_isFullAssignment`,
  `Optimization.IsDualAssignmentFeasible`, `Optimization.isDualAssignmentFeasible_def`,
  `Optimization.isDualAssignmentFeasible_iff`.
- `Optimization.bipartite_assignment_weak_duality`,
  `Optimization.bipartite_assignment_complementary_slackness_iff`,
  `Optimization.isFullAssignment_weak_duality`,
  `Optimization.isFullAssignment_complementary_slackness_iff`,
  `Optimization.bipartite_matching_weak_duality`,
  `Optimization.bipartite_matching_complementary_slackness_iff`.
- `Optimization.exists_optimal_bipartite_assignment`,
  `Optimization.exists_optimal_bipartite_assignment_of_nonneg`,
  `Optimization.exists_isMaxOn_assignment_weight`,
  `Optimization.exists_isMaxOn_fullAssignment_weight`,
  `Optimization.exists_isMaxOn_matching_weight_of_nonneg`,
  `Optimization.exists_isMinOn_dual_assignment`.
- `Optimization.hungarianWitnessWeights`, `Optimization.hungarianWitnessEmbedding`,
  `Optimization.hungarianWitnessRowPot`, `Optimization.hungarianWitnessColPot`,
  `Optimization.exists_optimal_bipartite_assignment_fin2_fin3`,
  `Optimization.exists_isBipartiteMatching_not_isFullAssignment_fin2_fin3`,
  `Optimization.exists_not_isDualAssignmentFeasible_fin2_fin3`,
  `Optimization.isEmpty_embedding_of_card_lt`, `Optimization.not_isFullAssignment_of_card_lt`,
  `Optimization.unboundedBelow_dual_assignment_of_card_lt`.

## References

* Cheol Jeong, Chang-Jae Chun, Won-Yong Shin, Il-Min Kim, *Transport Capacity Optimization for
  Resource Allocation in Tera-IoT Networks*, arXiv:2201.12548 (2022) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace Optimization

/-! ### Bipartite matchings, full assignments, and dual feasibility -/

section Definitions

section MatrixPredicates
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A real matrix `ρ : ι → κ → ℝ` is a *bipartite matching* if every entry lies in `{0, 1}`,
every column sum is at most `1`, and every row sum is at most `1`. -/
def IsBipartiteMatching (ρ : ι → κ → ℝ) : Prop :=
  (∀ i j, ρ i j = 0 ∨ ρ i j = 1) ∧ (∀ j, ∑ i, ρ i j ≤ 1) ∧ (∀ i, ∑ j, ρ i j ≤ 1)

lemma isBipartiteMatching_def (ρ : ι → κ → ℝ) :
    IsBipartiteMatching ρ =
      ((∀ i j, ρ i j = 0 ∨ ρ i j = 1) ∧ (∀ j, ∑ i, ρ i j ≤ 1) ∧ (∀ i, ∑ j, ρ i j ≤ 1)) := rfl

@[simp, grind =] lemma isBipartiteMatching_iff {ρ : ι → κ → ℝ} :
    IsBipartiteMatching ρ ↔
      (∀ i j, ρ i j = 0 ∨ ρ i j = 1) ∧ (∀ j, ∑ i, ρ i j ≤ 1) ∧ (∀ i, ∑ j, ρ i j ≤ 1) := .rfl

/-- Every entry of a bipartite matching is `0` or `1`. -/
theorem IsBipartiteMatching.zero_or_one {ρ : ι → κ → ℝ} (hρ : IsBipartiteMatching ρ)
    (i : ι) (j : κ) : ρ i j = 0 ∨ ρ i j = 1 := hρ.1 i j

/-- Every entry of a bipartite matching is nonnegative. -/
theorem IsBipartiteMatching.nonneg {ρ : ι → κ → ℝ} (hρ : IsBipartiteMatching ρ)
    (i : ι) (j : κ) : 0 ≤ ρ i j :=
  (hρ.1 i j).elim (fun h ↦ by rw [h]) (fun h ↦ by rw [h]; exact zero_le_one)

/-- Every entry of a bipartite matching is at most `1`. -/
theorem IsBipartiteMatching.le_one {ρ : ι → κ → ℝ} (hρ : IsBipartiteMatching ρ)
    (i : ι) (j : κ) : ρ i j ≤ 1 :=
  (hρ.1 i j).elim (fun h ↦ by rw [h]; exact zero_le_one) (fun h ↦ by rw [h])

/-- Every column sum of a bipartite matching is at most `1`. -/
theorem IsBipartiteMatching.sum_col_le_one {ρ : ι → κ → ℝ} (hρ : IsBipartiteMatching ρ)
    (j : κ) : ∑ i, ρ i j ≤ 1 := hρ.2.1 j

/-- Every row sum of a bipartite matching is at most `1`. -/
theorem IsBipartiteMatching.sum_row_le_one {ρ : ι → κ → ℝ} (hρ : IsBipartiteMatching ρ)
    (i : ι) : ∑ j, ρ i j ≤ 1 := hρ.2.2 i

/-- A real matrix `ρ : ι → κ → ℝ` is a *full assignment* if every entry lies in `{0, 1}`,
every column sum is at most `1`, and every row sum equals `1`. -/
def IsFullAssignment (ρ : ι → κ → ℝ) : Prop :=
  (∀ i j, ρ i j = 0 ∨ ρ i j = 1) ∧ (∀ j, ∑ i, ρ i j ≤ 1) ∧ (∀ i, ∑ j, ρ i j = 1)

lemma isFullAssignment_def (ρ : ι → κ → ℝ) :
    IsFullAssignment ρ =
      ((∀ i j, ρ i j = 0 ∨ ρ i j = 1) ∧ (∀ j, ∑ i, ρ i j ≤ 1) ∧ (∀ i, ∑ j, ρ i j = 1)) := rfl

@[simp, grind =] lemma isFullAssignment_iff {ρ : ι → κ → ℝ} :
    IsFullAssignment ρ ↔
      (∀ i j, ρ i j = 0 ∨ ρ i j = 1) ∧ (∀ j, ∑ i, ρ i j ≤ 1) ∧ (∀ i, ∑ j, ρ i j = 1) := .rfl

/-- Every full assignment is a bipartite matching. -/
theorem IsFullAssignment.isBipartiteMatching {ρ : ι → κ → ℝ} (hρ : IsFullAssignment ρ) :
    IsBipartiteMatching ρ :=
  ⟨hρ.1, hρ.2.1, fun i ↦ (hρ.2.2 i).le⟩

/-- Every entry of a full assignment is `0` or `1`. -/
theorem IsFullAssignment.zero_or_one {ρ : ι → κ → ℝ} (hρ : IsFullAssignment ρ)
    (i : ι) (j : κ) : ρ i j = 0 ∨ ρ i j = 1 := hρ.1 i j

/-- Every entry of a full assignment is nonnegative. -/
theorem IsFullAssignment.nonneg {ρ : ι → κ → ℝ} (hρ : IsFullAssignment ρ)
    (i : ι) (j : κ) : 0 ≤ ρ i j := hρ.isBipartiteMatching.nonneg i j

/-- Every column sum of a full assignment is at most `1`. -/
theorem IsFullAssignment.sum_col_le_one {ρ : ι → κ → ℝ} (hρ : IsFullAssignment ρ)
    (j : κ) : ∑ i, ρ i j ≤ 1 := hρ.2.1 j

/-- Every row sum of a full assignment equals `1`. -/
theorem IsFullAssignment.sum_row_eq_one {ρ : ι → κ → ℝ} (hρ : IsFullAssignment ρ)
    (i : ι) : ∑ j, ρ i j = 1 := hρ.2.2 i

/-- Existence of a full assignment implies `Fintype.card ι ≤ Fintype.card κ`. -/
theorem IsFullAssignment.card_le_card {ρ : ι → κ → ℝ} (hρ : IsFullAssignment ρ) :
    Fintype.card ι ≤ Fintype.card κ := by
  rw [← Nat.cast_le (α := ℝ)]
  calc
    (Fintype.card ι : ℝ) = ∑ _i : ι, (1 : ℝ) := by simp
    _ = ∑ i, ∑ j, ρ i j := Finset.sum_congr rfl fun i _ ↦ (hρ.2.2 i).symm
    _ = ∑ j, ∑ i, ρ i j := Finset.sum_comm
    _ ≤ ∑ _j : κ, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hρ.2.1 j
    _ = Fintype.card κ := by simp

end MatrixPredicates

section AssignmentMatrix
variable {ι κ : Type*}

/-- The `{0, 1}`-valued assignment matrix `assignmentMatrix σ` associated with an injective
assignment `σ : ι ↪ κ`, taking value `1` at `(i, σ i)` and `0` elsewhere. -/
def assignmentMatrix [DecidableEq κ] (σ : ι ↪ κ) : ι → κ → ℝ :=
  fun i j ↦ if σ i = j then 1 else 0

lemma assignmentMatrix_def [DecidableEq κ] (σ : ι ↪ κ) :
    assignmentMatrix σ = fun i j ↦ if σ i = j then 1 else 0 := rfl

@[simp, grind =] lemma assignmentMatrix_apply [DecidableEq κ] (σ : ι ↪ κ) (i : ι) (j : κ) :
    assignmentMatrix σ i j = if σ i = j then 1 else 0 := rfl

lemma assignmentMatrix_self [DecidableEq κ] (σ : ι ↪ κ) (i : ι) :
    assignmentMatrix σ i (σ i) = 1 := by simp

lemma assignmentMatrix_of_ne [DecidableEq κ] (σ : ι ↪ κ) {i : ι} {j : κ} (h : σ i ≠ j) :
    assignmentMatrix σ i j = 0 := by simp [h]

/-- For every injective map `σ : ι ↪ κ`, `assignmentMatrix σ` is a full assignment. -/
theorem isFullAssignment_assignmentMatrix [Fintype ι] [Fintype κ] [DecidableEq κ] (σ : ι ↪ κ) :
    IsFullAssignment (assignmentMatrix σ) := by
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
  · rw [assignmentMatrix_apply]; split_ifs <;> simp
  · by_cases hex : ∃ i₀ : ι, σ i₀ = j
    · obtain ⟨i₀, hi₀⟩ := hex
      have hsum : ∑ i : ι, assignmentMatrix σ i j = 1 := by
        rw [Finset.sum_eq_single i₀]
        · simp [hi₀]
        · intro i _ hii₀
          exact assignmentMatrix_of_ne σ fun hij ↦ hii₀ (σ.injective (hij.trans hi₀.symm))
        · intro hi₀mem; exact False.elim (hi₀mem (Finset.mem_univ i₀))
      rw [hsum]
    · push Not at hex
      have hsum : ∑ i : ι, assignmentMatrix σ i j = 0 :=
        Finset.sum_eq_zero fun i _ ↦ assignmentMatrix_of_ne σ (hex i)
      rw [hsum]; exact zero_le_one
  · simp

/-- For every injective map `σ : ι ↪ κ`, `assignmentMatrix σ` is a bipartite matching. -/
theorem isBipartiteMatching_assignmentMatrix [Fintype ι] [Fintype κ] [DecidableEq κ]
    (σ : ι ↪ κ) : IsBipartiteMatching (assignmentMatrix σ) :=
  (isFullAssignment_assignmentMatrix σ).isBipartiteMatching

/-- The Frobenius inner product of `assignmentMatrix σ` with `w` equals `∑ i, w i (σ i)`. -/
theorem sum_assignmentMatrix_mul [Fintype ι] [Fintype κ] [DecidableEq κ]
    (σ : ι ↪ κ) (w : ι → κ → ℝ) :
    ∑ i, ∑ j, assignmentMatrix σ i j * w i j = ∑ i, w i (σ i) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (σ i)]
  · simp
  · intro j _ hij
    rw [assignmentMatrix_of_ne σ hij.symm, zero_mul]
  · intro himem; exact False.elim (himem (Finset.mem_univ (σ i)))

/-- Every full assignment matrix `ρ : ι → κ → ℝ` arises from a unique embedding `σ : ι ↪ κ`. -/
theorem existsUnique_embedding_of_isFullAssignment [Fintype ι] [Fintype κ] [DecidableEq κ]
    {ρ : ι → κ → ℝ} (hρ : IsFullAssignment ρ) :
    ∃! σ : ι ↪ κ, assignmentMatrix σ = ρ := by
  classical
  have hnonneg : ∀ i j, 0 ≤ ρ i j := hρ.nonneg
  have hex : ∀ i : ι, ∃ j : κ, ρ i j = 1 := by
    intro i
    by_contra hno
    push Not at hno
    have hzero : ∀ j : κ, ρ i j = 0 := fun j ↦
      (hρ.1 i j).elim id fun h1 ↦ False.elim (hno j h1)
    have hsum : ∑ j : κ, ρ i j = 0 := Finset.sum_eq_zero fun j _ ↦ hzero j
    rw [hρ.2.2 i] at hsum
    exact one_ne_zero hsum
  have hrow_uniq : ∀ i : ι, ∀ {j₁ j₂ : κ}, ρ i j₁ = 1 → ρ i j₂ = 1 → j₁ = j₂ := by
    intro i j₁ j₂ hj₁ hj₂
    by_contra hne
    have hle : ∑ j ∈ ({j₁, j₂} : Finset κ), ρ i j ≤ ∑ j : κ, ρ i j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ hnonneg i j
    rw [Finset.sum_pair hne, hj₁, hj₂, hρ.2.2 i] at hle
    norm_num at hle
  have hcol_uniq : ∀ j : κ, ∀ {i₁ i₂ : ι}, ρ i₁ j = 1 → ρ i₂ j = 1 → i₁ = i₂ := by
    intro j i₁ i₂ hi₁ hi₂
    by_contra hne
    have hle : ∑ i ∈ ({i₁, i₂} : Finset ι), ρ i j ≤ ∑ i : ι, ρ i j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ hnonneg i j
    rw [Finset.sum_pair hne, hi₁, hi₂] at hle
    linarith [hρ.2.1 j]
  let f : ι → κ := fun i ↦ Classical.choose (hex i)
  have hf : ∀ i, ρ i (f i) = 1 := fun i ↦ Classical.choose_spec (hex i)
  have hinj : Function.Injective f := fun i₁ i₂ h ↦ hcol_uniq (f i₁) (hf i₁) (h ▸ hf i₂)
  let σ : ι ↪ κ := ⟨f, hinj⟩
  refine ⟨σ, ?_, fun τ hτ ↦ ?_⟩
  · funext i j
    by_cases hij : σ i = j
    · subst hij; rw [assignmentMatrix_self]; exact (hf i).symm
    · simp only [assignmentMatrix_apply, hij, ↓reduceIte]
      rcases hρ.1 i j with h0 | h1
      · exact h0.symm
      · exact False.elim (hij (hrow_uniq i (hf i) h1))
  · refine DFunLike.ext τ σ fun i ↦ hrow_uniq i ?_ (hf i)
    rw [← hτ, assignmentMatrix_self]

/-- Characterization of `IsFullAssignment` as the image of `assignmentMatrix`. -/
theorem isFullAssignment_iff_exists_assignmentMatrix [Fintype ι] [Fintype κ] [DecidableEq κ]
    {ρ : ι → κ → ℝ} :
    IsFullAssignment ρ ↔ ∃ σ : ι ↪ κ, assignmentMatrix σ = ρ :=
  ⟨fun hρ ↦ let ⟨σ, hσ, _⟩ := existsUnique_embedding_of_isFullAssignment hρ; ⟨σ, hσ⟩,
   fun ⟨σ, hσ⟩ ↦ hσ ▸ isFullAssignment_assignmentMatrix σ⟩

end AssignmentMatrix

section DualFeasibility
variable {ι κ : Type*}

/-- A potential pair `(u, v)` with `u : ι → ℝ` and `v : κ → ℝ` is *dual assignment feasible*
for weight matrix `w : ι → κ → ℝ` if `0 ≤ v j` for all `j` and `w i j ≤ u i + v j` for all
`i, j`. -/
def IsDualAssignmentFeasible (w : ι → κ → ℝ) (u : ι → ℝ) (v : κ → ℝ) : Prop :=
  (∀ j, 0 ≤ v j) ∧ ∀ i j, w i j ≤ u i + v j

lemma isDualAssignmentFeasible_def (w : ι → κ → ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    IsDualAssignmentFeasible w u v = ((∀ j, 0 ≤ v j) ∧ ∀ i j, w i j ≤ u i + v j) := rfl

@[simp, grind =] lemma isDualAssignmentFeasible_iff {w : ι → κ → ℝ} {u : ι → ℝ} {v : κ → ℝ} :
    IsDualAssignmentFeasible w u v ↔ (∀ j, 0 ≤ v j) ∧ ∀ i j, w i j ≤ u i + v j := .rfl

/-- Column potentials in a dual feasible pair are nonnegative. -/
theorem IsDualAssignmentFeasible.nonneg_right {w : ι → κ → ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (huv : IsDualAssignmentFeasible w u v) (j : κ) : 0 ≤ v j := huv.1 j

/-- Dual feasibility edge inequality `w i j ≤ u i + v j`. -/
theorem IsDualAssignmentFeasible.le_add {w : ι → κ → ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (huv : IsDualAssignmentFeasible w u v) (i : ι) (j : κ) : w i j ≤ u i + v j := huv.2 i j

end DualFeasibility

end Definitions

/-! ### Weak duality and complementary slackness -/

section WeakDuality
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Weak duality for rectangular bipartite assignments**: for any embedding `σ : ι ↪ κ` and any
dual feasible potential pair `(u, v)`, the assignment weight `∑ i, w i (σ i)` is at most
`∑ i, u i + ∑ j, v j`. -/
theorem bipartite_assignment_weak_duality {w : ι → κ → ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (huv : IsDualAssignmentFeasible w u v) (σ : ι ↪ κ) :
    ∑ i, w i (σ i) ≤ ∑ i, u i + ∑ j, v j := by
  classical
  have h1 : ∑ i, w i (σ i) ≤ ∑ i, (u i + v (σ i)) :=
    Finset.sum_le_sum fun i _ ↦ huv.2 i (σ i)
  have h2 : ∑ i, v (σ i) ≤ ∑ j, v j := by
    rw [← Finset.sum_image (f := v) (g := σ) fun x _ y _ h ↦ σ.injective h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ huv.1 j
  rw [Finset.sum_add_distrib] at h1
  linarith

/-- **Complementary slackness for rectangular bipartite assignments**: under dual feasibility,
primal-dual equality `∑ i, w i (σ i) = ∑ i, u i + ∑ j, v j` holds if and only if every assigned
edge `(i, σ i)` is tight (`w i (σ i) = u i + v (σ i)`) and every unassigned column `j` has
vanishing potential (`v j = 0`). -/
theorem bipartite_assignment_complementary_slackness_iff {w : ι → κ → ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (huv : IsDualAssignmentFeasible w u v) (σ : ι ↪ κ) :
    ∑ i, w i (σ i) = ∑ i, u i + ∑ j, v j ↔
      (∀ i, w i (σ i) = u i + v (σ i)) ∧ ∀ j, j ∉ Set.range σ → v j = 0 := by
  classical
  have h1 : ∑ i, w i (σ i) ≤ ∑ i, (u i + v (σ i)) :=
    Finset.sum_le_sum fun i _ ↦ huv.2 i (σ i)
  have himg : ∑ i, v (σ i) = ∑ j ∈ Finset.univ.image σ, v j :=
    (Finset.sum_image fun x _ y _ h ↦ σ.injective h).symm
  have hsdiff : ∑ j ∈ Finset.univ.image σ, v j +
      ∑ j ∈ Finset.univ \ Finset.univ.image σ, v j = ∑ j, v j := by
    rw [add_comm]
    exact Finset.sum_sdiff (Finset.subset_univ _)
  have hrem_nonneg : 0 ≤ ∑ j ∈ Finset.univ \ Finset.univ.image σ, v j :=
    Finset.sum_nonneg fun j _ ↦ huv.1 j
  rw [Finset.sum_add_distrib] at h1
  refine ⟨fun heq ↦ ⟨?_, fun j hj ↦ ?_⟩, fun ⟨htight, hzero⟩ ↦ ?_⟩
  · have hsum_eq : ∑ i, w i (σ i) = ∑ i, (u i + v (σ i)) := by
      rw [Finset.sum_add_distrib]; linarith
    exact fun i ↦ (Finset.sum_eq_sum_iff_of_le (fun i' _ ↦ huv.2 i' (σ i'))).mp
      hsum_eq i (Finset.mem_univ i)
  · have hrem_zero : ∑ j' ∈ Finset.univ \ Finset.univ.image σ, v j' = 0 := by linarith
    have hjmem : j ∈ Finset.univ \ Finset.univ.image σ :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun h ↦
        let ⟨i, _, hi⟩ := Finset.mem_image.mp h
        hj ⟨i, hi⟩⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ huv.1 j').mp hrem_zero j hjmem
  · have hrem_zero : ∑ j ∈ Finset.univ \ Finset.univ.image σ, v j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hzero j fun ⟨i, hi⟩ ↦
        (Finset.mem_sdiff.mp hj).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
    have hsum_eq : ∑ i, w i (σ i) = ∑ i, u i + ∑ i, v (σ i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ htight i
    linarith

private lemma sum_mul_add_eq (u : ι → ℝ) (v : κ → ℝ) (ρ : ι → κ → ℝ) :
    ∑ i, ∑ j, ρ i j * (u i + v j) =
      (∑ i, (∑ j, ρ i j) * u i) + ∑ j, (∑ i, ρ i j) * v j := by
  have h1 : ∀ i, ∑ j, ρ i j * (u i + v j) = (∑ j, ρ i j) * u i + ∑ j, ρ i j * v j := by
    intro i
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  simp_rw [h1, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ ρ i j * v j)]
  simp_rw [Finset.sum_mul]

/-- **Weak duality for full assignment matrices**: for any full assignment `ρ` and any dual
feasible potential pair `(u, v)` (with arbitrary signed `u`), `∑ i, ∑ j, ρ i j * w i j ≤
∑ i, u i + ∑ j, v j`. -/
theorem isFullAssignment_weak_duality {w : ι → κ → ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (huv : IsDualAssignmentFeasible w u v) {ρ : ι → κ → ℝ} (hρ : IsFullAssignment ρ) :
    ∑ i, ∑ j, ρ i j * w i j ≤ ∑ i, u i + ∑ j, v j := by
  have h1 : ∑ i, ∑ j, ρ i j * w i j ≤ ∑ i, ∑ j, ρ i j * (u i + v j) :=
    Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (huv.2 i j) (hρ.nonneg i j)
  rw [sum_mul_add_eq] at h1
  have hrow : ∑ i, (∑ j, ρ i j) * u i = ∑ i, u i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hρ.2.2 i, one_mul]
  have hcol : ∑ j, (∑ i, ρ i j) * v j ≤ ∑ j, v j :=
    Finset.sum_le_sum fun j _ ↦ by
      simpa using mul_le_mul_of_nonneg_right (hρ.2.1 j) (huv.1 j)
  linarith

/-- **Complementary slackness for full assignment matrices**: under dual feasibility, equality
`∑ i, ∑ j, ρ i j * w i j = ∑ i, u i + ∑ j, v j` holds iff `ρ i j = 1 → w i j = u i + v j` for all
`i, j` and `(∀ i, ρ i j = 0) → v j = 0` for all `j`. -/
theorem isFullAssignment_complementary_slackness_iff {w : ι → κ → ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (huv : IsDualAssignmentFeasible w u v) {ρ : ι → κ → ℝ} (hρ : IsFullAssignment ρ) :
    ∑ i, ∑ j, ρ i j * w i j = ∑ i, u i + ∑ j, v j ↔
      (∀ i j, ρ i j = 1 → w i j = u i + v j) ∧ ∀ j, (∀ i, ρ i j = 0) → v j = 0 := by
  classical
  obtain ⟨σ, rfl⟩ := isFullAssignment_iff_exists_assignmentMatrix.mp hρ
  rw [sum_assignmentMatrix_mul, bipartite_assignment_complementary_slackness_iff huv σ]
  refine and_congr ⟨fun h i j hij ↦ ?_, fun h i ↦ h i (σ i) (assignmentMatrix_self σ i)⟩
    ⟨fun h j hj ↦ h j fun ⟨i, hi⟩ ↦ ?_, fun h j hj ↦ h j fun i ↦ ?_⟩
  · by_cases heq : σ i = j
    · subst heq; exact h i
    · rw [assignmentMatrix_of_ne σ heq] at hij; norm_num at hij
  · have h1 := hj i; subst hi; simp at h1
  · exact assignmentMatrix_of_ne σ fun hi ↦ hj ⟨i, hi⟩

/-- **Weak duality for rectangular bipartite matchings**: for any bipartite matching `ρ` and any
dual feasible potential pair `(u, v)` with `∀ i, 0 ≤ u i`, `∑ i, ∑ j, ρ i j * w i j ≤
∑ i, u i + ∑ j, v j`. -/
theorem bipartite_matching_weak_duality {w : ι → κ → ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (huv : IsDualAssignmentFeasible w u v) (hu : ∀ i, 0 ≤ u i)
    {ρ : ι → κ → ℝ} (hρ : IsBipartiteMatching ρ) :
    ∑ i, ∑ j, ρ i j * w i j ≤ ∑ i, u i + ∑ j, v j := by
  have h1 : ∑ i, ∑ j, ρ i j * w i j ≤ ∑ i, ∑ j, ρ i j * (u i + v j) :=
    Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (huv.2 i j) (hρ.nonneg i j)
  rw [sum_mul_add_eq] at h1
  have hrow : ∑ i, (∑ j, ρ i j) * u i ≤ ∑ i, u i :=
    Finset.sum_le_sum fun i _ ↦ by
      simpa using mul_le_mul_of_nonneg_right (hρ.2.2 i) (hu i)
  have hcol : ∑ j, (∑ i, ρ i j) * v j ≤ ∑ j, v j :=
    Finset.sum_le_sum fun j _ ↦ by
      simpa using mul_le_mul_of_nonneg_right (hρ.2.1 j) (huv.1 j)
  linarith

/-- **Complementary slackness for rectangular bipartite matchings**: under dual feasibility and
`∀ i, 0 ≤ u i`, equality `∑ i, ∑ j, ρ i j * w i j = ∑ i, u i + ∑ j, v j` holds iff every matched
edge has zero slack, every unmatched row has `u i = 0`, and every unmatched column has `v j = 0`. -/
theorem bipartite_matching_complementary_slackness_iff {w : ι → κ → ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (huv : IsDualAssignmentFeasible w u v) (hu : ∀ i, 0 ≤ u i)
    {ρ : ι → κ → ℝ} (hρ : IsBipartiteMatching ρ) :
    ∑ i, ∑ j, ρ i j * w i j = ∑ i, u i + ∑ j, v j ↔
      (∀ i j, ρ i j = 1 → w i j = u i + v j) ∧
      (∀ i, (∀ j, ρ i j = 0) → u i = 0) ∧
      (∀ j, (∀ i, ρ i j = 0) → v j = 0) := by
  have hedge_le : ∀ i, ∑ j, ρ i j * w i j ≤ ∑ j, ρ i j * (u i + v j) := fun i ↦
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (huv.2 i j) (hρ.nonneg i j)
  have hsum_edge_le : ∑ i, ∑ j, ρ i j * w i j ≤ ∑ i, ∑ j, ρ i j * (u i + v j) :=
    Finset.sum_le_sum fun i _ ↦ hedge_le i
  have hrow_le : ∑ i, (∑ j, ρ i j) * u i ≤ ∑ i, u i :=
    Finset.sum_le_sum fun i _ ↦ by simpa using mul_le_mul_of_nonneg_right (hρ.2.2 i) (hu i)
  have hcol_le : ∑ j, (∑ i, ρ i j) * v j ≤ ∑ j, v j :=
    Finset.sum_le_sum fun j _ ↦ by simpa using mul_le_mul_of_nonneg_right (hρ.2.1 j) (huv.1 j)
  have hsplit := sum_mul_add_eq u v ρ
  refine ⟨fun heq ↦ ⟨fun i j hij ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_⟩, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  · have heq1 : ∑ i', ∑ j', ρ i' j' * w i' j' = ∑ i', ∑ j', ρ i' j' * (u i' + v j') := by
      linarith
    have hrow_eq : ∑ j', ρ i j' * w i j' = ∑ j', ρ i j' * (u i + v j') :=
      (Finset.sum_eq_sum_iff_of_le fun i' _ ↦ hedge_le i').mp heq1 i (Finset.mem_univ i)
    have hterm_eq : ρ i j * w i j = ρ i j * (u i + v j) :=
      (Finset.sum_eq_sum_iff_of_le fun j' _ ↦
        mul_le_mul_of_nonneg_left (huv.2 i j') (hρ.nonneg i j')).mp hrow_eq j (Finset.mem_univ j)
    rw [hij, one_mul, one_mul] at hterm_eq
    exact hterm_eq
  · have hrow_eq : ∑ i', (∑ j, ρ i' j) * u i' = ∑ i', u i' := by linarith
    have hi_eq : (∑ j, ρ i j) * u i = u i :=
      (Finset.sum_eq_sum_iff_of_le fun i' _ ↦ by
        simpa using mul_le_mul_of_nonneg_right (hρ.2.2 i') (hu i')).mp
        hrow_eq i (Finset.mem_univ i)
    have hzero : ∑ j, ρ i j = 0 := Finset.sum_eq_zero fun j _ ↦ hi j
    rw [hzero, zero_mul] at hi_eq
    exact hi_eq.symm
  · have hcol_eq : ∑ j', (∑ i, ρ i j') * v j' = ∑ j', v j' := by linarith
    have hj_eq : (∑ i, ρ i j) * v j = v j :=
      (Finset.sum_eq_sum_iff_of_le fun j' _ ↦ by
        simpa using mul_le_mul_of_nonneg_right (hρ.2.1 j') (huv.1 j')).mp
        hcol_eq j (Finset.mem_univ j)
    have hzero : ∑ i, ρ i j = 0 := Finset.sum_eq_zero fun i _ ↦ hj i
    rw [hzero, zero_mul] at hj_eq
    exact hj_eq.symm
  · have heq1 : ∑ i, ∑ j, ρ i j * w i j = ∑ i, ∑ j, ρ i j * (u i + v j) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rcases hρ.1 i j with h0 | h1'
      · rw [h0, zero_mul, zero_mul]
      · rw [h1', one_mul, one_mul, h1 i j h1']
    have hrow_eq : ∑ i, (∑ j, ρ i j) * u i = ∑ i, u i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hex : ∃ j, ρ i j = 1
      · obtain ⟨j₀, hj₀⟩ := hex
        have hle1 : ∑ j, ρ i j ≤ 1 := hρ.2.2 i
        have hge1 : 1 ≤ ∑ j, ρ i j := by
          simpa [hj₀] using Finset.single_le_sum (fun j _ ↦ hρ.nonneg i j) (Finset.mem_univ j₀)
        rw [le_antisymm hle1 hge1, one_mul]
      · push Not at hex
        have hzero : ∀ j, ρ i j = 0 := fun j ↦ (hρ.1 i j).elim id fun h1' ↦ False.elim (hex j h1')
        rw [h2 i hzero, mul_zero]
    have hcol_eq : ∑ j, (∑ i, ρ i j) * v j = ∑ j, v j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hex : ∃ i, ρ i j = 1
      · obtain ⟨i₀, hi₀⟩ := hex
        have hle1 : ∑ i, ρ i j ≤ 1 := hρ.2.1 j
        have hge1 : 1 ≤ ∑ i, ρ i j := by
          simpa [hi₀] using Finset.single_le_sum (fun i _ ↦ hρ.nonneg i j) (Finset.mem_univ i₀)
        rw [le_antisymm hle1 hge1, one_mul]
      · push Not at hex
        have hzero : ∀ i, ρ i j = 0 := fun i ↦ (hρ.1 i j).elim id fun h1' ↦ False.elim (hex i h1')
        rw [h3 j hzero, mul_zero]
    linarith

end WeakDuality

/-! ### Hungarian / König–Egerváry strong duality and global optimality -/

section HungarianConstruction

private def chainLookup {α β : Type*} [DecidableEq α] (a : α) : List (α × β) → Option β
  | [] => none
  | (x, y) :: rest => if a = x then some y else chainLookup a rest

private lemma chainLookup_mem {α β : Type*} [DecidableEq α] {a : α} {b : β} :
    ∀ {L : List (α × β)}, chainLookup a L = some b → (a, b) ∈ L
  | [], h => by simp [chainLookup] at h
  | (x, y) :: rest, h => by
    by_cases hax : a = x
    · subst hax
      simp only [chainLookup, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · simp only [chainLookup, hax, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (chainLookup_mem h)

private lemma chainLookup_none {α β : Type*} [DecidableEq α] {a : α} :
    ∀ {L : List (α × β)}, chainLookup a L = none → a ∉ L.map Prod.fst
  | [], _ => by simp
  | (x, y) :: rest, h => by
    by_cases hax : a = x
    · subst hax; simp [chainLookup] at h
    · simp only [chainLookup, hax, ↓reduceIte] at h
      simp [hax, chainLookup_none h]

private lemma chainLookup_eq_some {α β : Type*} [DecidableEq α] {a : α} {b : β} :
    ∀ {L : List (α × β)}, (L.map Prod.fst).Nodup → (a, b) ∈ L → chainLookup a L = some b
  | [], _, h => by cases h
  | (x, y) :: rest, hnodup, hmem => by
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with hxy | hrest
    · cases hxy; simp [chainLookup]
    · have hax : a ≠ x := fun h ↦
        hnodup.1 (h ▸ List.mem_map.mpr ⟨(a, b), hrest, rfl⟩)
      simp only [chainLookup, hax, ↓reduceIte]
      exact chainLookup_eq_some hnodup.2 hrest

private lemma list_nodup_fst_snd_inj {α β : Type*} :
    ∀ {L : List (α × β)}, (L.map Prod.fst).Nodup → (L.map Prod.snd).Nodup →
      ∀ {a₁ a₂ : α} {b : β}, (a₁, b) ∈ L → (a₂, b) ∈ L → a₁ = a₂
  | [], _, _, _, _, _, h, _ => by cases h
  | (x, y) :: rest, h1, h2, a₁, a₂, b, ha₁, ha₂ => by
    simp only [List.map_cons, List.nodup_cons] at h1 h2
    rcases List.mem_cons.mp ha₁ with h1eq | h1rest <;>
      rcases List.mem_cons.mp ha₂ with h2eq | h2rest
    · rw [(Prod.mk.inj h1eq).1, (Prod.mk.inj h2eq).1]
    · rcases Prod.mk.inj h1eq with ⟨rfl, rfl⟩
      exact False.elim (h2.1 (List.mem_map.mpr ⟨(a₂, b), h2rest, rfl⟩))
    · rcases Prod.mk.inj h2eq with ⟨rfl, rfl⟩
      exact False.elim (h2.1 (List.mem_map.mpr ⟨(a₁, b), h1rest, rfl⟩))
    · exact list_nodup_fst_snd_inj h1.2 h2.2 h1rest h2rest

private def IsPartialHungarianState {K N m : ℕ} (hm : m ≤ K) (w : Fin K → Fin N → ℝ)
    (matchCol : Fin m ↪ Fin N) (u : Fin K → ℝ) (v : Fin N → ℝ) : Prop :=
  IsDualAssignmentFeasible w u v ∧
  (∀ i : Fin m, w (i.castLE hm) (matchCol i) = u (i.castLE hm) + v (matchCol i)) ∧
  (∀ j : Fin N, j ∉ Set.range matchCol → v j = 0)

private def RowStep {K N m : ℕ} (hm : m < K) (w : Fin K → Fin N → ℝ)
    (matchCol : Fin m ↪ Fin N) (u : Fin K → ℝ) (v : Fin N → ℝ) (i₁ i₂ : Fin K) : Prop :=
  ∃ i' : Fin m, i₂ = i'.castLE hm.le ∧ w i₁ (matchCol i') = u i₁ + v (matchCol i')

private def ReachRow {K N m : ℕ} (hm : m < K) (w : Fin K → Fin N → ℝ)
    (matchCol : Fin m ↪ Fin N) (u : Fin K → ℝ) (v : Fin N → ℝ) (i : Fin K) : Prop :=
  Relation.ReflTransGen (RowStep hm w matchCol u v) ⟨m, hm⟩ i

private def ReachCol {K N m : ℕ} (hm : m < K) (w : Fin K → Fin N → ℝ)
    (matchCol : Fin m ↪ Fin N) (u : Fin K → ℝ) (v : Fin N → ℝ) (j : Fin N) : Prop :=
  ∃ i : Fin K, ReachRow hm w matchCol u v i ∧ w i j = u i + v j

private inductive AugChain {K N m : ℕ} (hm : m < K) (w : Fin K → Fin N → ℝ)
    (u : Fin K → ℝ) (v : Fin N → ℝ) (matchCol : Fin m ↪ Fin N) (jFree : Fin N) :
    Fin K → List (Fin K × Fin N) → Prop
  | single (x : Fin K) (htight : w x jFree = u x + v jFree) :
      AugChain hm w u v matchCol jFree x [(x, jFree)]
  | cons (x : Fin K) (i' : Fin m) (L : List (Fin K × Fin N))
      (htight : w x (matchCol i') = u x + v (matchCol i'))
      (hrest : AugChain hm w u v matchCol jFree (i'.castLE hm.le) L) :
      AugChain hm w u v matchCol jFree x ((x, matchCol i') :: L)

private lemma exists_augChain_of_reachRow {K N m : ℕ} {hm : m < K} {w : Fin K → Fin N → ℝ}
    {u : Fin K → ℝ} {v : Fin N → ℝ} {matchCol : Fin m ↪ Fin N} {jFree : Fin N}
    {x y : Fin K} (h : Relation.ReflTransGen (RowStep hm w matchCol u v) x y) :
    w y jFree = u y + v jFree → ∃ L, AugChain hm w u v matchCol jFree x L := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun hlast ↦ ⟨[(y, jFree)], AugChain.single y hlast⟩
  | @head a b hab _ ih =>
    intro hlast
    obtain ⟨i', rfl, htight⟩ := hab
    obtain ⟨L, hL⟩ := ih hlast
    exact ⟨(a, matchCol i') :: L, AugChain.cons a i' L htight hL⟩

private lemma augChain_head_fst {K N m : ℕ} {hm : m < K} {w : Fin K → Fin N → ℝ}
    {u : Fin K → ℝ} {v : Fin N → ℝ} {matchCol : Fin m ↪ Fin N} {jFree : Fin N}
    {x : Fin K} {L : List (Fin K × Fin N)} (hL : AugChain hm w u v matchCol jFree x L) :
    ∃ y rest, L = (x, y) :: rest := by
  cases hL with
  | single _ _ => exact ⟨jFree, [], rfl⟩
  | cons _ i' L' _ _ => exact ⟨matchCol i', L', rfl⟩

private lemma augChain_suffix_of_mem_fst {K N m : ℕ} {hm : m < K} {w : Fin K → Fin N → ℝ}
    {u : Fin K → ℝ} {v : Fin N → ℝ} {matchCol : Fin m ↪ Fin N} {jFree : Fin N}
    {x : Fin K} {L : List (Fin K × Fin N)} (hL : AugChain hm w u v matchCol jFree x L) :
    ∀ {a : Fin K}, a ∈ L.map Prod.fst →
      ∃ L' : List (Fin K × Fin N),
        AugChain hm w u v matchCol jFree a L' ∧
        L'.length ≤ L.length ∧ L'.map Prod.fst ⊆ L.map Prod.fst := by
  induction hL with
  | single x htight =>
    intro a ha
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at ha
    subst ha
    exact ⟨[(a, jFree)], AugChain.single a htight, le_rfl, List.Subset.refl _⟩
  | cons x i' L_tail htight hrest ih =>
    intro a ha
    simp only [List.map_cons, List.mem_cons] at ha
    rcases ha with rfl | htail
    · exact ⟨(a, matchCol i') :: L_tail, AugChain.cons a i' L_tail htight hrest,
        le_rfl, List.Subset.refl _⟩
    · obtain ⟨L', hL', hlen, hsub⟩ := ih htail
      exact ⟨L', hL', Nat.le_succ_of_le hlen, List.subset_cons_of_subset _ hsub⟩

private lemma exists_nodup_augChain {K N m : ℕ} {hm : m < K} {w : Fin K → Fin N → ℝ}
    {u : Fin K → ℝ} {v : Fin N → ℝ} {matchCol : Fin m ↪ Fin N} {jFree : Fin N}
    {x : Fin K} {L : List (Fin K × Fin N)} (hL : AugChain hm w u v matchCol jFree x L) :
    ∃ L' : List (Fin K × Fin N),
      AugChain hm w u v matchCol jFree x L' ∧ (L'.map Prod.fst).Nodup := by
  suffices h : ∀ n : ℕ, ∀ {x : Fin K} {L : List (Fin K × Fin N)},
      L.length = n → AugChain hm w u v matchCol jFree x L →
        ∃ L' : List (Fin K × Fin N),
          AugChain hm w u v matchCol jFree x L' ∧
          (L'.map Prod.fst).Nodup ∧ L'.map Prod.fst ⊆ L.map Prod.fst by
    obtain ⟨L', hL', hnodup, _⟩ := h L.length rfl hL
    exact ⟨L', hL', hnodup⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x L hn hL
    cases hL with
    | single x htight =>
      exact ⟨[(x, jFree)], AugChain.single x htight, by simp, List.Subset.refl _⟩
    | cons x i' L_tail htight hrest =>
      by_cases hx : x ∈ L_tail.map Prod.fst
      · obtain ⟨L', hL', hlen, hsub⟩ := augChain_suffix_of_mem_fst hrest hx
        have hlt : L'.length < n := by rw [← hn]; exact Nat.lt_succ_of_le hlen
        obtain ⟨L'', hL'', hnodup, hsub'⟩ := ih L'.length hlt rfl hL'
        exact ⟨L'', hL'', hnodup,
          List.Subset.trans hsub'
            (List.Subset.trans hsub (List.subset_cons_of_subset _ (List.Subset.refl _)))⟩
      · have hlt : L_tail.length < n := by rw [← hn]; simp
        obtain ⟨L'', hL'', hnodup, hsub⟩ := ih L_tail.length hlt rfl hrest
        have hx'' : x ∉ L''.map Prod.fst := fun hmem ↦ hx (hsub hmem)
        exact ⟨(x, matchCol i') :: L'', AugChain.cons x i' L'' htight hL'',
          by simp [hx'', hnodup], List.cons_subset_cons _ hsub⟩

private lemma augChain_tight {K N m : ℕ} {hm : m < K} {w : Fin K → Fin N → ℝ}
    {u : Fin K → ℝ} {v : Fin N → ℝ} {matchCol : Fin m ↪ Fin N} {jFree : Fin N}
    {x : Fin K} {L : List (Fin K × Fin N)} (hL : AugChain hm w u v matchCol jFree x L) :
    ∀ p ∈ L, w p.1 p.2 = u p.1 + v p.2 := by
  induction hL with
  | single _ htight =>
    intro p hp; simp only [List.mem_singleton] at hp; rw [hp]; exact htight
  | cons _ _ _ htight _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | htail
    · exact htight
    · exact ih p htail

private lemma augChain_fst_val_le {K N m : ℕ} {hm : m < K} {w : Fin K → Fin N → ℝ}
    {u : Fin K → ℝ} {v : Fin N → ℝ} {matchCol : Fin m ↪ Fin N} {jFree : Fin N}
    {x : Fin K} {L : List (Fin K × Fin N)} (hL : AugChain hm w u v matchCol jFree x L) :
    x.val ≤ m → ∀ p ∈ L, p.1.val ≤ m := by
  induction hL with
  | single _ _ =>
    intro hx p hp; simp only [List.mem_singleton] at hp; rw [hp]; exact hx
  | cons _ i' _ _ _ ih =>
    intro hx p hp
    rcases List.mem_cons.mp hp with rfl | htail
    · exact hx
    · exact ih (Nat.le_of_lt i'.isLt) p htail

private lemma augChain_snd_spec {K N m : ℕ} {hm : m < K} {w : Fin K → Fin N → ℝ}
    {u : Fin K → ℝ} {v : Fin N → ℝ} {matchCol : Fin m ↪ Fin N} {jFree : Fin N}
    {x : Fin K} {L : List (Fin K × Fin N)} (hL : AugChain hm w u v matchCol jFree x L) :
    ∀ p ∈ L, p.2 = jFree ∨
      ∃ i' : Fin m, p.2 = matchCol i' ∧ i'.castLE hm.le ∈ L.tail.map Prod.fst := by
  induction hL with
  | single _ _ =>
    intro p hp; simp only [List.mem_singleton] at hp; rw [hp]; exact Or.inl rfl
  | cons _ i' L_tail _ hrest ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | htail
    · obtain ⟨y, rest, rfl⟩ := augChain_head_fst hrest
      exact Or.inr ⟨i', rfl, by simp⟩
    · rcases ih p htail with hfree | ⟨i'', hi'', hmem⟩
      · exact Or.inl hfree
      · obtain ⟨y, rest, hLeq⟩ := augChain_head_fst hrest
        rw [hLeq] at hmem ⊢
        exact Or.inr ⟨i'', hi'', List.mem_cons_of_mem _ hmem⟩

private lemma augChain_nodup_snd {K N m : ℕ} {hm : m < K} {w : Fin K → Fin N → ℝ}
    {u : Fin K → ℝ} {v : Fin N → ℝ} {matchCol : Fin m ↪ Fin N} {jFree : Fin N}
    (hjFree : jFree ∉ Set.range matchCol)
    {x : Fin K} {L : List (Fin K × Fin N)} (hL : AugChain hm w u v matchCol jFree x L) :
    (L.map Prod.fst).Nodup → (L.map Prod.snd).Nodup := by
  induction hL with
  | single _ _ => intro _; simp
  | cons _ i' L_tail _ hrest ih =>
    intro hnodup
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, ih hnodup.2⟩
    obtain ⟨p, hpL, hp2⟩ := List.mem_map.mp hmem
    rcases augChain_snd_spec hrest p hpL with hfree | ⟨i'', hi'', hmem_tail⟩
    · exact hjFree ⟨i', hp2.symm.trans hfree⟩
    · have hii : i' = i'' := matchCol.injective (hp2.symm.trans hi'')
      subst hii
      obtain ⟨y₀, rest, rfl⟩ := augChain_head_fst hrest
      have hnd := hnodup.2
      simp only [List.map_cons, List.nodup_cons] at hnd
      exact hnd.1 hmem_tail

private lemma augChain_matched_col_mem {K N m : ℕ} {hm : m < K} {w : Fin K → Fin N → ℝ}
    {u : Fin K → ℝ} {v : Fin N → ℝ} {matchCol : Fin m ↪ Fin N} {jFree : Fin N}
    {x : Fin K} {L : List (Fin K × Fin N)} (hL : AugChain hm w u v matchCol jFree x L) :
    ∀ a ∈ L.tail.map Prod.fst,
      ∃ i' : Fin m, a = i'.castLE hm.le ∧ matchCol i' ∈ L.map Prod.snd := by
  induction hL with
  | single _ _ => intro _ ha; simp at ha
  | cons _ i' L_tail _ hrest ih =>
    intro a ha
    obtain ⟨y, rest, rfl⟩ := augChain_head_fst hrest
    simp only [List.tail_cons, List.map_cons, List.mem_cons] at ha
    rcases ha with rfl | hrest_mem
    · exact ⟨i', rfl, List.mem_cons_self⟩
    · obtain ⟨i_res, hi_res, hcol_mem⟩ := ih a (by simpa using hrest_mem)
      exact ⟨i_res, hi_res, List.mem_cons_of_mem _ hcol_mem⟩

private lemma hungarian_augment {K N m : ℕ} (hm : m < K) (hm1 : m + 1 ≤ K)
    {w : Fin K → Fin N → ℝ} {matchCol : Fin m ↪ Fin N} {u : Fin K → ℝ} {v : Fin N → ℝ}
    (hstate : IsPartialHungarianState hm.le w matchCol u v)
    {jFree : Fin N} (hjReach : ReachCol hm w matchCol u v jFree)
    (hjFree : jFree ∉ Set.range matchCol) :
    ∃ matchCol' : Fin (m + 1) ↪ Fin N, IsPartialHungarianState hm1 w matchCol' u v := by
  obtain ⟨iLast, hiReach, hlast⟩ := hjReach
  obtain ⟨L0, hL0⟩ := exists_augChain_of_reachRow hiReach hlast
  obtain ⟨L, hL, hnodup1⟩ := exists_nodup_augChain hL0
  have hnodup2 := augChain_nodup_snd hjFree hL hnodup1
  let matchFun : Fin (m + 1) → Fin N := fun i ↦
    match chainLookup (i.castLE hm1) L with
    | some j => j
    | none => if hlt : i.val < m then matchCol ⟨i.val, hlt⟩ else jFree
  have hspec : ∀ i : Fin (m + 1),
      (i.castLE hm1, matchFun i) ∈ L ∨
      ∃ hlt : i.val < m, (i.castLE hm1) ∉ L.map Prod.fst ∧
        matchFun i = matchCol ⟨i.val, hlt⟩ := by
    intro i
    dsimp [matchFun]
    cases hlook : chainLookup (i.castLE hm1) L with
    | some j => exact Or.inl (chainLookup_mem hlook)
    | none =>
      have hnotmem := chainLookup_none hlook
      by_cases hlt : i.val < m
      · exact Or.inr ⟨hlt, hnotmem, dite_eq_left hlt⟩
      · exfalso
        have him : i.val = m := by omega
        have hcast : i.castLE hm1 = ⟨m, hm⟩ := Fin.ext him
        obtain ⟨y, rest, hLeq⟩ := augChain_head_fst hL
        exact hnotmem (hcast ▸ hLeq ▸ List.mem_map.mpr ⟨(⟨m, hm⟩, y), List.mem_cons_self, rfl⟩)
  have hinj : Function.Injective matchFun := by
    intro i₁ i₂ heq
    rcases hspec i₁ with h1 | ⟨hlt1, hnot1, heq1⟩ <;>
      rcases hspec i₂ with h2 | ⟨hlt2, hnot2, heq2⟩
    · exact Fin.ext (Fin.mk.inj (list_nodup_fst_snd_inj hnodup1 hnodup2 h1 (heq ▸ h2)))
    · rw [heq, heq2] at h1
      rcases augChain_snd_spec hL _ h1 with hfree | ⟨i'', hi'', hmem⟩
      · exact False.elim (hjFree ⟨⟨i₂.val, hlt2⟩, hfree⟩)
      · have hii : (⟨i₂.val, hlt2⟩ : Fin m) = i'' := matchCol.injective hi''
        have hcast : i₂.castLE hm1 = i''.castLE hm.le :=
          Fin.ext (by simpa using (Fin.mk.inj hii))
        obtain ⟨y, rest, hLeq⟩ := augChain_head_fst hL
        rw [hLeq, List.tail_cons] at hmem
        exact False.elim (hnot2 (hcast ▸ hLeq ▸ List.mem_map.mpr
          (by obtain ⟨p, hp, hp1⟩ := List.mem_map.mp hmem
              exact ⟨p, List.mem_cons_of_mem _ hp, hp1⟩)))
    · rw [← heq, heq1] at h2
      rcases augChain_snd_spec hL _ h2 with hfree | ⟨i'', hi'', hmem⟩
      · exact False.elim (hjFree ⟨⟨i₁.val, hlt1⟩, hfree⟩)
      · have hii : (⟨i₁.val, hlt1⟩ : Fin m) = i'' := matchCol.injective hi''
        have hcast : i₁.castLE hm1 = i''.castLE hm.le :=
          Fin.ext (by simpa using (Fin.mk.inj hii))
        obtain ⟨y, rest, hLeq⟩ := augChain_head_fst hL
        rw [hLeq, List.tail_cons] at hmem
        exact False.elim (hnot1 (hcast ▸ hLeq ▸ List.mem_map.mpr
          (by obtain ⟨p, hp, hp1⟩ := List.mem_map.mp hmem
              exact ⟨p, List.mem_cons_of_mem _ hp, hp1⟩)))
    · rw [heq1, heq2] at heq
      exact Fin.ext (Fin.mk.inj (matchCol.injective heq))
  let matchCol' : Fin (m + 1) ↪ Fin N := ⟨matchFun, hinj⟩
  refine ⟨matchCol', hstate.1, fun i ↦ ?_, fun j hj ↦ hstate.2.2 j fun ⟨i', hi'⟩ ↦ ?_⟩
  · rcases hspec i with hinL | ⟨hlt, _, heqi⟩
    · exact augChain_tight hL _ hinL
    · change w (i.castLE hm1) (matchFun i) = u (i.castLE hm1) + v (matchFun i)
      rw [heqi]
      exact hstate.2.1 ⟨i.val, hlt⟩
  · by_cases hmem : i'.castLE hm.le ∈ L.map Prod.fst
    · have hne_r : i'.castLE hm.le ≠ ⟨m, hm⟩ := fun h ↦
        Nat.ne_of_lt i'.isLt (Fin.mk.inj h)
      obtain ⟨y, rest, hLeq⟩ := augChain_head_fst hL
      have htail : i'.castLE hm.le ∈ L.tail.map Prod.fst := by
        rw [hLeq] at hmem ⊢
        simpa [hne_r] using hmem
      obtain ⟨i'', hi'', hcol_mem⟩ := augChain_matched_col_mem hL _ htail
      have hii : i' = i'' := Fin.ext (Fin.mk.inj hi'')
      rw [← hii, hi'] at hcol_mem
      obtain ⟨p, hpL, rfl⟩ := List.mem_map.mp hcol_mem
      have hp_le : p.1.val ≤ m := augChain_fst_val_le hL le_rfl p hpL
      let i₀ : Fin (m + 1) := ⟨p.1.val, Nat.lt_succ_of_le hp_le⟩
      have hi₀_cast : i₀.castLE hm1 = p.1 := Fin.ext rfl
      have hlook : chainLookup (i₀.castLE hm1) L = some p.2 :=
        chainLookup_eq_some hnodup1 (hi₀_cast ▸ hpL)
      refine hj ⟨i₀, ?_⟩
      change matchFun i₀ = p.2
      dsimp [matchFun]
      rw [hlook]
    · let i₀ : Fin (m + 1) := i'.castSucc
      have hcast_eq : i₀.castLE hm1 = i'.castLE hm.le := Fin.ext rfl
      have hnotmem : i₀.castLE hm1 ∉ L.map Prod.fst := hcast_eq ▸ hmem
      have hlook : chainLookup (i₀.castLE hm1) L = none := by
        by_contra hsome
        cases hval : chainLookup (i₀.castLE hm1) L with
        | none => exact hsome hval
        | some y => exact hnotmem (List.mem_map.mpr ⟨(_, y), chainLookup_mem hval, rfl⟩)
      have hlt : i₀.val < m := i'.isLt
      refine hj ⟨i₀, ?_⟩
      change matchFun i₀ = j
      dsimp [matchFun]
      rw [hlook, dite_eq_left hlt]
      exact hi'

private lemma reachRow_mono_of_dual_step {K N m : ℕ} {hm : m < K} {w : Fin K → Fin N → ℝ}
    {matchCol : Fin m ↪ Fin N} {u u' : Fin K → ℝ} {v v' : Fin N → ℝ}
    (huv : ∀ i j, ReachRow hm w matchCol u v i → ReachCol hm w matchCol u v j →
      u' i + v' j = u i + v j)
    {i : Fin K} (hi : ReachRow hm w matchCol u v i) :
    ReachRow hm w matchCol u' v' i := by
  induction hi with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hb hbc ih =>
    obtain ⟨i', rfl, htight⟩ := hbc
    have hcol : ReachCol hm w matchCol u v (matchCol i') := ⟨b, hb, htight⟩
    have htight' : w b (matchCol i') = u' b + v' (matchCol i') := by
      rw [huv b (matchCol i') hb hcol, htight]
    exact Relation.ReflTransGen.tail ih ⟨i', rfl, htight'⟩

private lemma hungarian_step {K N m : ℕ} (hKN : K ≤ N) (hm : m < K) (hm1 : m + 1 ≤ K)
    (w : Fin K → Fin N → ℝ) (matchCol : Fin m ↪ Fin N) :
    ∀ (d : ℕ) (u : Fin K → ℝ) (v : Fin N → ℝ) (T : Finset (Fin N)),
      (∀ j, j ∈ T ↔ ReachCol hm w matchCol u v j) →
      IsPartialHungarianState hm.le w matchCol u v →
      N - T.card ≤ d →
      ∃ (matchCol' : Fin (m + 1) ↪ Fin N) (u' : Fin K → ℝ) (v' : Fin N → ℝ),
        IsPartialHungarianState hm1 w matchCol' u' v' := by
  classical
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro u v T hT hstate hd
    by_cases haug : ∃ jFree : Fin N,
        ReachCol hm w matchCol u v jFree ∧ jFree ∉ Set.range matchCol
    · obtain ⟨jFree, hjReach, hjFree⟩ := haug
      obtain ⟨matchCol', hstate'⟩ := hungarian_augment hm hm1 hstate hjReach hjFree
      exact ⟨matchCol', u, v, hstate'⟩
    · push Not at haug
      let S : Finset (Fin K) := Finset.univ.filter (ReachRow hm w matchCol u v)
      have hrS : (⟨m, hm⟩ : Fin K) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
      have hT_sub : T ⊆ Finset.univ.image matchCol := by
        intro j hj
        obtain ⟨i', hi'⟩ := haug j ((hT j).mp hj)
        exact Finset.mem_image.mpr ⟨i', Finset.mem_univ i', hi'⟩
      have hT_card : T.card < N := by
        have h1 : T.card ≤ (Finset.univ.image matchCol).card := Finset.card_le_card hT_sub
        have h2 : (Finset.univ.image matchCol).card ≤ (Finset.univ : Finset (Fin m)).card :=
          Finset.card_image_le
        have h3 : (Finset.univ : Finset (Fin m)).card = m := Fintype.card_fin m
        omega
      have hcompl_ne : (Finset.univ \ T).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
        have hle : (Finset.univ : Finset (Fin N)).card ≤ T.card := Finset.card_le_card hempty
        rw [Finset.card_univ, Fintype.card_fin] at hle
        omega
      obtain ⟨j₀, hj₀⟩ := hcompl_ne
      let P : Finset (Fin K × Fin N) := S ×ˢ (Finset.univ \ T)
      have hPne : P.Nonempty := ⟨(⟨m, hm⟩, j₀), Finset.mem_product.mpr ⟨hrS, hj₀⟩⟩
      let δ : ℝ := P.inf' hPne fun p ↦ u p.1 + v p.2 - w p.1 p.2
      obtain ⟨⟨iStar, jStar⟩, hmemStar, hδ_eq⟩ :=
        Finset.exists_mem_eq_inf' hPne fun p ↦ u p.1 + v p.2 - w p.1 p.2
      have hiStar : ReachRow hm w matchCol u v iStar :=
        (Finset.mem_filter.mp (Finset.mem_product.mp hmemStar).1).2
      have hjStarT : jStar ∉ T := (Finset.mem_sdiff.mp (Finset.mem_product.mp hmemStar).2).2
      have hjStar : ¬ ReachCol hm w matchCol u v jStar := fun h ↦ hjStarT ((hT jStar).mpr h)
      have hδ_pos : 0 < δ := by
        have hle : w iStar jStar ≤ u iStar + v jStar := hstate.1.2 iStar jStar
        have hne : w iStar jStar ≠ u iStar + v jStar :=
          fun h ↦ hjStar ⟨iStar, hiStar, h⟩
        have hlt : w iStar jStar < u iStar + v jStar := lt_of_le_of_ne hle hne
        linarith
      have hδ_le : ∀ i ∈ S, ∀ j ∉ T, δ ≤ u i + v j - w i j := by
        intro i hi j hj
        have hijP : (i, j) ∈ P :=
          Finset.mem_product.mpr ⟨hi, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
        exact Finset.inf'_le (fun p : Fin K × Fin N ↦ u p.1 + v p.2 - w p.1 p.2) hijP
      let u' : Fin K → ℝ := fun i ↦ if i ∈ S then u i - δ else u i
      let v' : Fin N → ℝ := fun j ↦ if j ∈ T then v j + δ else v j
      have hiff_matched : ∀ i' : Fin m, i'.castLE hm.le ∈ S ↔ matchCol i' ∈ T := by
        intro i'
        rw [hT (matchCol i')]
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun hi' ↦ ⟨i'.castLE hm.le, hi', hstate.2.1 i'⟩, fun ⟨i₁, hi₁, htight⟩ ↦ ?_⟩
        exact Relation.ReflTransGen.tail hi₁ ⟨i', rfl, htight⟩
      have hstate' : IsPartialHungarianState hm.le w matchCol u' v' := by
        refine ⟨⟨fun j ↦ ?_, fun i j ↦ ?_⟩, fun i' ↦ ?_, fun j hj ↦ ?_⟩
        · dsimp [v']
          split_ifs
          · linarith [hstate.1.1 j]
          · exact hstate.1.1 j
        · dsimp [u', v']
          by_cases hi : i ∈ S <;> by_cases hj : j ∈ T
          · simp only [hi, ↓reduceIte, hj]
            linarith [hstate.1.2 i j]
          · simp only [hi, ↓reduceIte, hj]
            linarith [hδ_le i hi j hj]
          · simp only [hi, ↓reduceIte, hj]
            linarith [hstate.1.2 i j]
          · simp only [hi, ↓reduceIte, hj]
            exact hstate.1.2 i j
        · dsimp [u', v']
          have hiff := hiff_matched i'
          by_cases hi : i'.castLE hm.le ∈ S
          · have hj : matchCol i' ∈ T := hiff.mp hi
            simp only [hi, ↓reduceIte, hj]
            linarith [hstate.2.1 i']
          · have hj : matchCol i' ∉ T := fun h ↦ hi (hiff.mpr h)
            simp only [hi, ↓reduceIte, hj]
            exact hstate.2.1 i'
        · have hjT : j ∉ T := fun h ↦ hj (haug j ((hT j).mp h))
          simp only [v', hjT, ↓reduceIte]
          exact hstate.2.2 j hj
      have huv_eq : ∀ i j, ReachRow hm w matchCol u v i → ReachCol hm w matchCol u v j →
          u' i + v' j = u i + v j := by
        intro i j hi hj
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        have hjT : j ∈ T := (hT j).mpr hj
        simp only [u', v', hiS, ↓reduceIte, hjT]
        ring
      have hrow_mono : ∀ i, ReachRow hm w matchCol u v i → ReachRow hm w matchCol u' v' i :=
        fun i hi ↦ reachRow_mono_of_dual_step huv_eq hi
      let T' : Finset (Fin N) := Finset.univ.filter (ReachCol hm w matchCol u' v')
      have hT_sub_T' : T ⊆ T' := by
        intro j hj
        obtain ⟨i, hi, htight⟩ := (hT j).mp hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hrow_mono i hi, ?_⟩
        rw [huv_eq i j hi ((hT j).mp hj), htight]
      have hjStar_T' : jStar ∈ T' := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, iStar, hrow_mono iStar hiStar, ?_⟩
        have hiStarS : iStar ∈ S := (Finset.mem_product.mp hmemStar).1
        simp only [u', v', hiStarS, ↓reduceIte, hjStarT]
        linarith
      have hcard_lt : T.card < T'.card :=
        Finset.card_lt_card
          ((Finset.ssubset_iff_of_subset hT_sub_T').mpr ⟨jStar, hjStar_T', hjStarT⟩)
      have hT'_le : T'.card ≤ N := by
        simpa [Fintype.card_fin] using Finset.card_le_univ T'
      have hd_lt : N - T'.card < d := by omega
      exact ih (N - T'.card) hd_lt u' v' T' (fun j ↦ by simp [T']) hstate' le_rfl

private theorem hungarian_fin_aux (K N : ℕ) (hKN : K ≤ N) (w : Fin K → Fin N → ℝ) :
    ∀ m : ℕ, (hm : m ≤ K) →
      ∃ (matchCol : Fin m ↪ Fin N) (u : Fin K → ℝ) (v : Fin N → ℝ),
        IsPartialHungarianState hm w matchCol u v := by
  classical
  intro m
  induction m with
  | zero =>
    intro hm
    let matchCol0 : Fin 0 ↪ Fin N := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
    by_cases hN : N = 0
    · subst hN
      have hK0 : K = 0 := Nat.eq_zero_of_le_zero hKN
      subst hK0
      exact ⟨matchCol0, Fin.elim0, Fin.elim0,
        ⟨fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i⟩, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
    · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
      have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
        ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩
      let u0 : Fin K → ℝ := fun i ↦ Finset.univ.sup' hne fun j ↦ w i j
      let v0 : Fin N → ℝ := fun _ ↦ 0
      refine ⟨matchCol0, u0, v0, ⟨fun _ ↦ le_rfl, fun i j ↦ ?_⟩,
        fun i ↦ Fin.elim0 i, fun _ _ ↦ rfl⟩
      rw [add_zero]
      exact Finset.le_sup' (fun j' ↦ w i j') (Finset.mem_univ j)
  | succ m ih =>
    intro hm1
    have hm_lt : m < K := hm1
    obtain ⟨matchCol, u, v, hstate⟩ := ih hm_lt.le
    exact hungarian_step hKN hm_lt hm1 w matchCol N u v
      (Finset.univ.filter (ReachCol hm_lt w matchCol u v)) (fun j ↦ by simp)
      hstate (Nat.sub_le N _)

private theorem hungarian_fin (K N : ℕ) (hKN : K ≤ N) (w : Fin K → Fin N → ℝ) :
    ∃ (σ : Fin K ↪ Fin N) (u : Fin K → ℝ) (v : Fin N → ℝ),
      IsDualAssignmentFeasible w u v ∧ ∑ i, w i (σ i) = ∑ i, u i + ∑ j, v j := by
  obtain ⟨σ, u, v, huv, htight, hunmatched⟩ := hungarian_fin_aux K N hKN w K le_rfl
  refine ⟨σ, u, v, huv,
    (bipartite_assignment_complementary_slackness_iff huv σ).mpr ⟨fun i ↦ ?_, hunmatched⟩⟩
  simpa using htight i

end HungarianConstruction

section StrongDuality
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Hungarian / König–Egerváry Strong Duality**: whenever `Fintype.card ι ≤ Fintype.card κ`,
for every real weight matrix `w : ι → κ → ℝ`, there exist an injective assignment `σ : ι ↪ κ`
and dual feasible potentials `(u, v)` attaining strong duality `∑ i, w i (σ i) =
∑ i, u i + ∑ j, v j`. -/
theorem exists_optimal_bipartite_assignment (w : ι → κ → ℝ)
    (hle : Fintype.card ι ≤ Fintype.card κ) :
    ∃ (σ : ι ↪ κ) (u : ι → ℝ) (v : κ → ℝ),
      IsDualAssignmentFeasible w u v ∧ ∑ i, w i (σ i) = ∑ i, u i + ∑ j, v j := by
  let K := Fintype.card ι
  let N := Fintype.card κ
  let eι : ι ≃ Fin K := Fintype.equivFin ι
  let eκ : κ ≃ Fin N := Fintype.equivFin κ
  let w' : Fin K → Fin N → ℝ := fun i j ↦ w (eι.symm i) (eκ.symm j)
  obtain ⟨σ', u', v', huv', heq'⟩ := hungarian_fin K N hle w'
  let σ : ι ↪ κ := eι.toEmbedding.trans (σ'.trans eκ.symm.toEmbedding)
  let u : ι → ℝ := u' ∘ eι
  let v : κ → ℝ := v' ∘ eκ
  refine ⟨σ, u, v, ⟨fun j ↦ huv'.1 (eκ j), fun i j ↦ ?_⟩, ?_⟩
  · have hw : w i j = w' (eι i) (eκ j) := by simp [w']
    rw [hw]
    exact huv'.2 (eι i) (eκ j)
  · have hsum_w : ∑ i, w i (σ i) = ∑ i, w' i (σ' i) := by
      refine Fintype.sum_equiv eι (fun i ↦ w i (σ i)) (fun i ↦ w' i (σ' i)) fun i ↦ ?_
      simp [w', σ]
    have hsum_u : ∑ i, u i = ∑ i, u' i := Fintype.sum_equiv eι u u' fun _ ↦ rfl
    have hsum_v : ∑ j, v j = ∑ j, v' j := Fintype.sum_equiv eκ v v' fun _ ↦ rfl
    rw [hsum_w, hsum_u, hsum_v, heq']

/-- **Nonnegative-potential strong duality**: when `w : ι → κ → ℝ` has nonnegative entries
and `Fintype.card ι ≤ Fintype.card κ`, strong duality holds with nonnegative row potentials
`∀ i, 0 ≤ u i` as well as `∀ j, 0 ≤ v j`. -/
theorem exists_optimal_bipartite_assignment_of_nonneg {w : ι → κ → ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (hle : Fintype.card ι ≤ Fintype.card κ) :
    ∃ (σ : ι ↪ κ) (u : ι → ℝ) (v : κ → ℝ),
      IsDualAssignmentFeasible w u v ∧ (∀ i, 0 ≤ u i) ∧
        ∑ i, w i (σ i) = ∑ i, u i + ∑ j, v j := by
  classical
  obtain ⟨σ, u, v, huv, heq⟩ := exists_optimal_bipartite_assignment w hle
  by_cases hzero : ∃ j₀ : κ, v j₀ = 0
  · obtain ⟨j₀, hj₀⟩ := hzero
    refine ⟨σ, u, v, huv, fun i ↦ ?_, heq⟩
    have hle_ij := huv.2 i j₀
    rw [hj₀, add_zero] at hle_ij
    exact (hw i j₀).trans hle_ij
  · push Not at hzero
    by_cases hempty : IsEmpty ι
    · exact ⟨σ, u, v, huv, fun i ↦ False.elim (hempty.false i), heq⟩
    · rw [not_isEmpty_iff] at hempty
      let i₀ : ι := Classical.arbitrary ι
      have hκ_ne : (Finset.univ : Finset κ).Nonempty := ⟨σ i₀, Finset.mem_univ (σ i₀)⟩
      obtain ⟨j₀, -, hj₀_min⟩ := Finset.exists_min_image Finset.univ v hκ_ne
      let c : ℝ := v j₀
      have hcs := (bipartite_assignment_complementary_slackness_iff huv σ).mp heq
      have hsurj : Function.Surjective σ := by
        intro j
        by_contra hj_range
        exact hzero j (hcs.2 j hj_range)
      let e : ι ≃ κ := Equiv.ofBijective σ ⟨σ.injective, hsurj⟩
      have hcard_eq : Fintype.card ι = Fintype.card κ := Fintype.card_congr e
      let u' : ι → ℝ := fun i ↦ u i + c
      let v' : κ → ℝ := fun j ↦ v j - c
      have huv' : IsDualAssignmentFeasible w u' v' := by
        refine ⟨fun j ↦ sub_nonneg.mpr (hj₀_min j (Finset.mem_univ j)), fun i j ↦ ?_⟩
        dsimp [u', v']
        linarith [huv.2 i j]
      have hu' : ∀ i, 0 ≤ u' i := by
        intro i
        have hle_ij := huv'.2 i j₀
        have hv'0 : v' j₀ = 0 := sub_self (v j₀)
        rw [hv'0, add_zero] at hle_ij
        exact (hw i j₀).trans hle_ij
      have heq' : ∑ i, w i (σ i) = ∑ i, u' i + ∑ j, v' j := by
        have hsum_u : ∑ i, u' i = ∑ i, u i + (Fintype.card ι : ℝ) * c := by
          simp [u', Finset.sum_add_distrib]
        have hsum_v : ∑ j, v' j = ∑ j, v j - (Fintype.card κ : ℝ) * c := by
          simp [v', Finset.sum_sub_distrib]
        rw [hsum_u, hsum_v, hcard_eq]
        linarith
      exact ⟨σ, u', v', huv', hu', heq'⟩

/-- **Existence of a maximum-weight rectangular assignment**: whenever `Fintype.card ι ≤
Fintype.card κ`, there exists `σ : ι ↪ κ` maximizing `∑ i, w i (τ i)` over all `τ : ι ↪ κ`. -/
theorem exists_isMaxOn_assignment_weight (w : ι → κ → ℝ)
    (hle : Fintype.card ι ≤ Fintype.card κ) :
    ∃ σ : ι ↪ κ, ∀ τ : ι ↪ κ, ∑ i, w i (τ i) ≤ ∑ i, w i (σ i) := by
  obtain ⟨σ, u, v, huv, heq⟩ := exists_optimal_bipartite_assignment w hle
  exact ⟨σ, fun τ ↦ (bipartite_assignment_weak_duality huv τ).trans heq.symm.le⟩

/-- **Existence of a maximum-weight full assignment matrix**: whenever `Fintype.card ι ≤
Fintype.card κ`, there exists `σ : ι ↪ κ` such that `assignmentMatrix σ` is a full assignment
maximizing `∑ i, ∑ j, ρ i j * w i j` over all full assignments `ρ`. -/
theorem exists_isMaxOn_fullAssignment_weight [DecidableEq κ] (w : ι → κ → ℝ)
    (hle : Fintype.card ι ≤ Fintype.card κ) :
    ∃ σ : ι ↪ κ, IsFullAssignment (assignmentMatrix σ) ∧
      ∀ ρ, IsFullAssignment ρ →
        ∑ i, ∑ j, ρ i j * w i j ≤ ∑ i, ∑ j, assignmentMatrix σ i j * w i j := by
  obtain ⟨σ, u, v, huv, heq⟩ := exists_optimal_bipartite_assignment w hle
  refine ⟨σ, isFullAssignment_assignmentMatrix σ, fun ρ hρ ↦ ?_⟩
  rw [sum_assignmentMatrix_mul, heq]
  exact isFullAssignment_weak_duality huv hρ

/-- **Existence of a maximum-weight bipartite matching for nonnegative weights**: whenever
`Fintype.card ι ≤ Fintype.card κ` and `0 ≤ w i j` for all `i, j`, there exists `σ : ι ↪ κ`
such that `assignmentMatrix σ` is a bipartite matching maximizing `∑ i, ∑ j, ρ i j * w i j`
over all bipartite matchings `ρ`. -/
theorem exists_isMaxOn_matching_weight_of_nonneg [DecidableEq κ] {w : ι → κ → ℝ}
    (hle : Fintype.card ι ≤ Fintype.card κ) (hw : ∀ i j, 0 ≤ w i j) :
    ∃ σ : ι ↪ κ, IsBipartiteMatching (assignmentMatrix σ) ∧
      ∀ ρ, IsBipartiteMatching ρ →
        ∑ i, ∑ j, ρ i j * w i j ≤ ∑ i, ∑ j, assignmentMatrix σ i j * w i j := by
  obtain ⟨σ, u, v, huv, hu, heq⟩ := exists_optimal_bipartite_assignment_of_nonneg hw hle
  refine ⟨σ, isBipartiteMatching_assignmentMatrix σ, fun ρ hρ ↦ ?_⟩
  rw [sum_assignmentMatrix_mul, heq]
  exact bipartite_matching_weak_duality huv hu hρ

/-- **Existence of an optimal dual potential pair**: whenever `Fintype.card ι ≤ Fintype.card κ`,
there exists a dual feasible pair `(u, v)` minimizing `∑ i, u i + ∑ j, v j` over all dual
feasible pairs. -/
theorem exists_isMinOn_dual_assignment (w : ι → κ → ℝ)
    (hle : Fintype.card ι ≤ Fintype.card κ) :
    ∃ (u : ι → ℝ) (v : κ → ℝ), IsDualAssignmentFeasible w u v ∧
      ∀ u' v', IsDualAssignmentFeasible w u' v' →
        ∑ i, u i + ∑ j, v j ≤ ∑ i, u' i + ∑ j, v' j := by
  obtain ⟨σ, u, v, huv, heq⟩ := exists_optimal_bipartite_assignment w hle
  exact ⟨u, v, huv, fun u' v' huv' ↦ heq ▸ bipartite_assignment_weak_duality huv' σ⟩

end StrongDuality

/-! ### Concrete `Fin 2 × Fin 3` witnesses and rectangular sharpness -/

section WitnessesAndSharpness

/-- Concrete `2 × 3` weight matrix `[[8, 9, 1], [6, 10, 1]]` where greedy row-by-row matching
achieves `9 + 6 = 15` whereas the optimal assignment achieves `8 + 10 = 18`. -/
def hungarianWitnessWeights (i : Fin 2) (j : Fin 3) : ℝ :=
  if i = 0 then (if j = 0 then 8 else if j = 1 then 9 else 1)
  else (if j = 0 then 6 else if j = 1 then 10 else 1)

/-- Optimal `Fin 2 ↪ Fin 3` assignment `0 ↦ 0, 1 ↦ 1` for `hungarianWitnessWeights`. -/
def hungarianWitnessEmbedding : Fin 2 ↪ Fin 3 :=
  ⟨fun i ↦ if i = 0 then 0 else 1, fun i₁ i₂ h ↦ by
    fin_cases i₁ <;> fin_cases i₂ <;> simp_all⟩

@[simp, grind =] lemma hungarianWitnessEmbedding_apply (i : Fin 2) :
    hungarianWitnessEmbedding i = if i = 0 then 0 else 1 := rfl

/-- Optimal row potentials `(8, 9)` for `hungarianWitnessWeights`. -/
def hungarianWitnessRowPot (i : Fin 2) : ℝ := if i = 0 then 8 else 9

/-- Optimal column potentials `(0, 1, 0)` for `hungarianWitnessWeights`. -/
def hungarianWitnessColPot (j : Fin 3) : ℝ := if j = 1 then 1 else 0

/-- Positive `Fin 2 × Fin 3` witness verifying dual feasibility and strong duality equality
`8 + 10 = (8 + 9) + (0 + 1 + 0) = 18` for `hungarianWitnessWeights`. -/
theorem exists_optimal_bipartite_assignment_fin2_fin3 :
    IsDualAssignmentFeasible hungarianWitnessWeights
      hungarianWitnessRowPot hungarianWitnessColPot ∧
    ∑ i, hungarianWitnessWeights i (hungarianWitnessEmbedding i) =
      ∑ i, hungarianWitnessRowPot i + ∑ j, hungarianWitnessColPot j := by
  refine ⟨⟨fun j ↦ ?_, fun i j ↦ ?_⟩, ?_⟩
  · fin_cases j <;> norm_num [hungarianWitnessColPot]
  · fin_cases i <;> fin_cases j <;>
      norm_num [hungarianWitnessWeights, hungarianWitnessRowPot, hungarianWitnessColPot]
  · norm_num [Fin.sum_univ_two, hungarianWitnessWeights,
      hungarianWitnessRowPot, hungarianWitnessColPot]

/-- Separation witness on `Fin 2 × Fin 3`: the zero matrix is a bipartite matching that fails
`IsFullAssignment`. -/
theorem exists_isBipartiteMatching_not_isFullAssignment_fin2_fin3 :
    ∃ ρ : Fin 2 → Fin 3 → ℝ, IsBipartiteMatching ρ ∧ ¬ IsFullAssignment ρ := by
  refine ⟨fun _ _ ↦ 0, ⟨fun _ _ ↦ Or.inl rfl, fun _ ↦ by simp, fun _ ↦ by simp⟩, fun h ↦ ?_⟩
  have hrow := IsFullAssignment.sum_row_eq_one h 0
  simp at hrow

/-- Negative `Fin 2 × Fin 3` witness for `IsDualAssignmentFeasible`: zero potentials violate
`hungarianWitnessWeights 0 0 = 8 ≤ 0 + 0`. -/
theorem exists_not_isDualAssignmentFeasible_fin2_fin3 :
    ∃ (u : Fin 2 → ℝ) (v : Fin 3 → ℝ),
      ¬ IsDualAssignmentFeasible hungarianWitnessWeights u v := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun h ↦ ?_⟩
  have h00 := h.le_add 0 0
  norm_num [hungarianWitnessWeights] at h00

/-- Sharpness when `Fintype.card κ < Fintype.card ι`: no injective assignment `ι ↪ κ` exists. -/
theorem isEmpty_embedding_of_card_lt {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hlt : Fintype.card κ < Fintype.card ι) : IsEmpty (ι ↪ κ) :=
  ⟨fun σ ↦ Nat.not_le.mpr hlt (Fintype.card_le_of_injective σ σ.injective)⟩

/-- Sharpness when `Fintype.card κ < Fintype.card ι`: no full assignment `ρ : ι → κ → ℝ`
exists. -/
theorem not_isFullAssignment_of_card_lt {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hlt : Fintype.card κ < Fintype.card ι) (ρ : ι → κ → ℝ) : ¬ IsFullAssignment ρ :=
  fun hρ ↦ Nat.not_le.mpr hlt (IsFullAssignment.card_le_card hρ)

/-- Sharpness when `Fintype.card κ < Fintype.card ι`: for any weight matrix `w : ι → κ → ℝ`,
the dual assignment objective `∑ i, u i + ∑ j, v j` is unbounded below over dual feasible pairs
`(u, v)`. -/
theorem unboundedBelow_dual_assignment_of_card_lt {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hlt : Fintype.card κ < Fintype.card ι) (w : ι → κ → ℝ) (M : ℝ) :
    ∃ (u : ι → ℝ) (v : κ → ℝ),
      IsDualAssignmentFeasible w u v ∧ ∑ i, u i + ∑ j, v j < M := by
  classical
  let u₀ : ι → ℝ := fun i ↦
    if hκ : (Finset.univ : Finset κ).Nonempty then
      max 0 (Finset.univ.sup' hκ fun j ↦ w i j)
    else 0
  let base : ℝ := ∑ i, u₀ i
  let diff : ℝ := (Fintype.card ι : ℝ) - (Fintype.card κ : ℝ)
  have hdiff_pos : 0 < diff := sub_pos.mpr (Nat.cast_lt.mpr hlt)
  let t : ℝ := max 0 ((base - M + 1) / diff)
  have ht_nonneg : 0 ≤ t := le_max_left 0 _
  let u : ι → ℝ := fun i ↦ u₀ i - t
  let v : κ → ℝ := fun _ ↦ t
  refine ⟨u, v, ⟨fun _ ↦ ht_nonneg, fun i j ↦ ?_⟩, ?_⟩
  · have hκ : (Finset.univ : Finset κ).Nonempty := ⟨j, Finset.mem_univ j⟩
    have hle : w i j ≤ u₀ i := by
      simp only [u₀, hκ, ↓reduceDIte]
      exact (Finset.le_sup' (fun j' ↦ w i j') (Finset.mem_univ j)).trans (le_max_right 0 _)
    dsimp [u, v]
    linarith
  · have hsum : ∑ i, u i + ∑ j, v j = base - diff * t := by
      simp only [u, v, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        base, diff]
      ring
    have hmul : base - M + 1 ≤ diff * t := by
      rw [← div_le_iff₀' hdiff_pos]
      exact le_max_right 0 _
    linarith

/-- Concrete `Fin 3 × Fin 2` sharpness witness: `IsEmpty (Fin 3 ↪ Fin 2)` and no full
assignment exists on `Fin 3 → Fin 2 → ℝ`. -/
theorem fin3_fin2_no_full_assignment :
    IsEmpty (Fin 3 ↪ Fin 2) ∧ ∀ ρ : Fin 3 → Fin 2 → ℝ, ¬ IsFullAssignment ρ :=
  ⟨isEmpty_embedding_of_card_lt (by decide),
   not_isFullAssignment_of_card_lt (by decide)⟩

end WitnessesAndSharpness

end Optimization
