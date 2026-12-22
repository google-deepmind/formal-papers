module

public import PaperLib.Optimization.BranchFlow.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Logic.Relation

/-!
# Radial Tree Distribution Networks and Path-Intersection Matrices

Rooted radial distribution networks modeled on a finite non-slack bus type `B` with slack bus
`none : Option B`, non-slack buses `some i : Option B`, parent map `parent : B → Option B`, and
well-foundedness `∀ j : B, Acc (fun i k ↦ parent k = some i) j`:

- Ancestor and descendant `Finset` hierarchies (`Optimization.treeAncestors`,
  `Optimization.treeDescendants`), subtree partition into a node and its children's subtrees
  (`Optimization.treeDescendants_eq_insert_biUnion`), and partial-order properties (§1).
- Symmetric path-intersection and linearized branch-flow (`LinDistFlow`) resistance/reactance
  matrices (`Optimization.pathIntersectionMatrix`, `Optimization.linDistFlowMatrix`) and their
  ancestor-descendant matrix-vector product formula (`Optimization.linDistFlowMatrix_mulVec_apply`)
  (§2).
- Directed tree endpoints (`Optimization.treeFrom`, `Optimization.treeTo`), exact non-slack nodal
  flow conservation (`Optimization.tree_nonSlack_balance_iff`), lossless Ohm voltage telescoping
  (`Optimization.tree_ohm_zero_loss_iff`), and closed-form `LinDistFlow` characterization
  (`Optimization.isLinDistFlowFeasible_tree_iff`) (§3).
- Quadratic energy identity (`Optimization.dotProduct_linDistFlowMatrix_mulVec`), positive
  semidefiniteness under nonnegative branch weights (`Optimization.posSemidef_linDistFlowMatrix`),
  and positive definiteness under strictly positive branch weights
  (`Optimization.posDef_linDistFlowMatrix`) (§4).

## Main declarations

- `Optimization.treeAncestors`, `Optimization.treeAncestors_def`,
  `Optimization.self_mem_treeAncestors`, `Optimization.treeAncestors_eq_of_parent_none`,
  `Optimization.treeAncestors_eq_of_parent_some`, `Optimization.parent_mem_treeAncestors`,
  `Optimization.treeAncestors_subset_iff_mem`, `Optimization.treeAncestors_trans`,
  `Optimization.treeAncestors_antisymm`, `Optimization.treeAncestors_ne_of_parent_some`.
- `Optimization.treeDescendants`, `Optimization.treeDescendants_def`,
  `Optimization.mem_treeDescendants_iff`, `Optimization.mem_treeDescendants_iff_subset`,
  `Optimization.self_mem_treeDescendants`, `Optimization.mem_treeDescendants_of_parent_some`,
  `Optimization.treeDescendants_eq_insert_biUnion`.
- `Optimization.pathIntersectionMatrix`, `Optimization.pathIntersectionMatrix_def`,
  `Optimization.pathIntersectionMatrix_apply`, `Optimization.isSymm_pathIntersectionMatrix`,
  `Optimization.linDistFlowMatrix`, `Optimization.linDistFlowMatrix_def`,
  `Optimization.linDistFlowMatrix_apply`, `Optimization.isSymm_linDistFlowMatrix`,
  `Optimization.linDistFlowMatrix_mulVec_apply`.
- `Optimization.treeFrom`, `Optimization.treeFrom_def`, `Optimization.treeFrom_apply`,
  `Optimization.treeTo`, `Optimization.treeTo_def`, `Optimization.treeTo_apply`,
  `Optimization.tree_nonSlack_balance_iff`, `Optimization.tree_ohm_zero_loss_iff`,
  `Optimization.isLinDistFlowFeasible_tree_iff`.
- `Optimization.dotProduct_linDistFlowMatrix_mulVec`,
  `Optimization.posSemidef_linDistFlowMatrix`, `Optimization.posDef_linDistFlowMatrix`.

## References

* Ahmed S. Alahmed, Guido Cavraro, Andrey Bernstein, Lang Tong, *Network-Aware and
  Welfare-Maximizing Dynamic Pricing for Energy Sharing*, arXiv:2404.02458 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Matrix

namespace Optimization

/-! ### 1. Rooted Radial Tree Ancestors and Descendants -/

section TreeOrder

private lemma ne_of_parent_some {B : Type*} {parent : B → Option B}
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j) {i p : B}
    (hi : parent i = some p) : i ≠ p := by
  rintro rfl
  exact (hacc i).rec (fun x _ ih hxx ↦ ih x hxx hxx) hi

variable {B : Type*} [DecidableEq B]

/-- Finite set of ancestor buses on the unique rooted path from bus `i` to the root in a
well-founded parent tree `parent : B → Option B`, including `i` itself. -/
@[expose]
def treeAncestors (parent : B → Option B)
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j) (i : B) : Finset B :=
  WellFounded.fix ⟨hacc⟩
    (fun v rec ↦ match h : parent v with | none => {v} | some u => insert v (rec u h)) i

theorem treeAncestors_def (parent : B → Option B)
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j) :
    treeAncestors parent hacc = WellFounded.fix ⟨hacc⟩
      (fun v rec ↦ match h : parent v with | none => {v} | some u => insert v (rec u h)) :=
  rfl

/-- Root-adjacent ancestor equation: if `parent i = none`, then `treeAncestors` at `i` is `{i}`.
-/
theorem treeAncestors_eq_of_parent_none {parent : B → Option B}
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j) {i : B} (hi : parent i = none) :
    treeAncestors parent hacc i = {i} := by
  rw [treeAncestors_def, WellFounded.fix_eq]
  split <;> simp_all

/-- Recursive ancestor equation: if `parent i = some p`, then `treeAncestors` at `i` equals
`insert i (treeAncestors parent hacc p)`. -/
theorem treeAncestors_eq_of_parent_some {parent : B → Option B}
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j) {i p : B}
    (hi : parent i = some p) :
    treeAncestors parent hacc i = insert i (treeAncestors parent hacc p) := by
  rw [treeAncestors_def, WellFounded.fix_eq]
  split
  · simp_all
  · rename_i p' hp'; cases Option.some.inj (hp'.symm.trans hi); rfl

/-- Every bus belongs to its own ancestor set. -/
theorem self_mem_treeAncestors (parent : B → Option B)
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j) (i : B) :
    i ∈ treeAncestors parent hacc i := by
  cases hi : parent i with
  | none => rw [treeAncestors_eq_of_parent_none hacc hi]; exact Finset.mem_singleton_self i
  | some p => rw [treeAncestors_eq_of_parent_some hacc hi]; exact Finset.mem_insert_self i _

/-- If `parent i = some p`, then `p` belongs to `treeAncestors parent hacc i`. -/
theorem parent_mem_treeAncestors {parent : B → Option B}
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j) {i p : B}
    (hi : parent i = some p) :
    p ∈ treeAncestors parent hacc i := by
  rw [treeAncestors_eq_of_parent_some hacc hi]
  exact Finset.mem_insert_of_mem (self_mem_treeAncestors parent hacc p)

/-- Ancestor inclusion equivalence: `treeAncestors i ⊆ treeAncestors j` if and only if
`i ∈ treeAncestors j`. -/
theorem treeAncestors_subset_iff_mem (parent : B → Option B)
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j) (i j : B) :
    treeAncestors parent hacc i ⊆ treeAncestors parent hacc j ↔
      i ∈ treeAncestors parent hacc j := by
  refine ⟨fun hsub ↦ hsub (self_mem_treeAncestors parent hacc i), fun hij ↦ ?_⟩
  induction j using (⟨hacc⟩ : WellFounded _).induction with
  | h j ih =>
    cases hj : parent j with
    | none =>
      rw [treeAncestors_eq_of_parent_none hacc hj, Finset.mem_singleton] at hij
      subst hij; exact Finset.Subset.rfl
    | some p =>
      rw [treeAncestors_eq_of_parent_some hacc hj, Finset.mem_insert] at hij
      rcases hij with rfl | hip
      · exact Finset.Subset.rfl
      · exact (ih p hj hip).trans (by
          rw [treeAncestors_eq_of_parent_some hacc hj]; exact Finset.subset_insert j _)

/-- Transitivity of the rooted tree ancestor relation. -/
theorem treeAncestors_trans {parent : B → Option B}
    {hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j} {i j k : B}
    (hij : i ∈ treeAncestors parent hacc j) (hjk : j ∈ treeAncestors parent hacc k) :
    i ∈ treeAncestors parent hacc k :=
  ((treeAncestors_subset_iff_mem parent hacc j k).mpr hjk) hij

private lemma transGen_step_right {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.TransGen r a b) : r a b ∨ ∃ c, Relation.TransGen r a c ∧ r c b := by
  induction h with
  | single hab => exact Or.inl hab
  | tail hac hcb _ => exact Or.inr ⟨_, hac, hcb⟩

private lemma mem_treeAncestors_iff_eq_or_transGen {parent : B → Option B}
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j) (i j : B) :
    i ∈ treeAncestors parent hacc j ↔
      i = j ∨ Relation.TransGen (fun a b ↦ parent b = some a) i j := by
  induction j using (⟨hacc⟩ : WellFounded _).induction with
  | h j ih =>
    cases hj : parent j with
    | none =>
      rw [treeAncestors_eq_of_parent_none hacc hj, Finset.mem_singleton]
      refine ⟨Or.inl, fun h ↦ h.elim id fun htc ↦ ?_⟩
      rcases transGen_step_right htc with h1 | ⟨_, _, hkj⟩
      · simp [hj] at h1
      · simp [hj] at hkj
    | some p =>
      rw [treeAncestors_eq_of_parent_some hacc hj, Finset.mem_insert, ih p hj]
      refine ⟨?_, ?_⟩
      · rintro (rfl | rfl | htc)
        · exact Or.inl rfl
        · exact Or.inr (Relation.TransGen.single hj)
        · exact Or.inr (Relation.TransGen.tail htc hj)
      · rintro (rfl | htc)
        · exact Or.inl rfl
        · rcases transGen_step_right htc with h1 | ⟨k, hktc, hkj⟩
          · have hip : i = p := Option.some.inj (h1.symm.trans hj)
            exact Or.inr (Or.inl hip)
          · have hkp : k = p := Option.some.inj (hkj.symm.trans hj)
            subst hkp
            exact Or.inr (Or.inr hktc)

/-- Antisymmetry of the rooted tree ancestor relation: mutual ancestors coincide. -/
theorem treeAncestors_antisymm {parent : B → Option B}
    {hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j} {i j : B}
    (hij : i ∈ treeAncestors parent hacc j) (hji : j ∈ treeAncestors parent hacc i) : i = j := by
  by_contra hne
  have h1 : Relation.TransGen (fun a b ↦ parent b = some a) i j :=
    ((mem_treeAncestors_iff_eq_or_transGen hacc i j).mp hij).resolve_left hne
  have h2 : Relation.TransGen (fun a b ↦ parent b = some a) j i :=
    ((mem_treeAncestors_iff_eq_or_transGen hacc j i).mp hji).resolve_left (Ne.symm hne)
  exact ((⟨hacc⟩ : WellFounded _).transGen.apply i).rec (fun x _ ih hxx ↦ ih x hxx hxx)
    (h1.trans h2)

/-- Distinctness of child and parent ancestor sets: if `parent i = some p`, then
`treeAncestors parent hacc i ≠ treeAncestors parent hacc p`. -/
theorem treeAncestors_ne_of_parent_some {parent : B → Option B}
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j) {i p : B}
    (hi : parent i = some p) :
    treeAncestors parent hacc i ≠ treeAncestors parent hacc p := by
  intro heq
  have himem : i ∈ treeAncestors parent hacc p := by
    rw [← heq]; exact self_mem_treeAncestors parent hacc i
  exact ne_of_parent_some hacc hi
    (treeAncestors_antisymm himem (parent_mem_treeAncestors hacc hi))

private lemma notMem_treeAncestors_of_parent_some {parent : B → Option B}
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j) {i p : B}
    (hi : parent i = some p) : i ∉ treeAncestors parent hacc p := by
  intro hmem
  have heq : treeAncestors parent hacc i = treeAncestors parent hacc p := by
    rw [treeAncestors_eq_of_parent_some hacc hi, Finset.insert_eq_of_mem hmem]
  exact treeAncestors_ne_of_parent_some hacc hi heq

private lemma treeAncestors_comparable {parent : B → Option B}
    {hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j} {i j u : B}
    (hiu : i ∈ treeAncestors parent hacc u) (hju : j ∈ treeAncestors parent hacc u) :
    i ∈ treeAncestors parent hacc j ∨ j ∈ treeAncestors parent hacc i := by
  induction u using (⟨hacc⟩ : WellFounded _).induction with
  | h u ih =>
    by_cases hiu_eq : i = u
    · subst hiu_eq; exact Or.inr hju
    · by_cases hju_eq : j = u
      · subst hju_eq; exact Or.inl hiu
      · cases hu : parent u with
        | none =>
          rw [treeAncestors_eq_of_parent_none hacc hu, Finset.mem_singleton] at hiu
          exact absurd hiu hiu_eq
        | some p =>
          rw [treeAncestors_eq_of_parent_some hacc hu, Finset.mem_insert] at hiu hju
          exact ih p hu (hiu.resolve_left hiu_eq) (hju.resolve_left hju_eq)

end TreeOrder

section Descendants

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- Subtree of descendant buses of `j` (including `j` itself), consisting of all `i : B` whose
ancestor path contains `j`. -/
@[expose]
def treeDescendants (parent : B → Option B)
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j) (j : B) : Finset B :=
  Finset.univ.filter fun i ↦ j ∈ treeAncestors parent hacc i

theorem treeDescendants_def (parent : B → Option B)
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j) :
    treeDescendants parent hacc =
      fun j ↦ Finset.univ.filter fun i ↦ j ∈ treeAncestors parent hacc i :=
  rfl

@[simp, grind =]
theorem mem_treeDescendants_iff (parent : B → Option B)
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j) (i j : B) :
    i ∈ treeDescendants parent hacc j ↔ j ∈ treeAncestors parent hacc i := by
  simp [treeDescendants]

/-- Descendant membership equivalence in terms of ancestor set inclusion. -/
theorem mem_treeDescendants_iff_subset (parent : B → Option B)
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j) (i j : B) :
    i ∈ treeDescendants parent hacc j ↔
      treeAncestors parent hacc j ⊆ treeAncestors parent hacc i := by
  rw [mem_treeDescendants_iff, treeAncestors_subset_iff_mem]

/-- Every bus belongs to its own descendant subtree. -/
theorem self_mem_treeDescendants (parent : B → Option B)
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j) (j : B) :
    j ∈ treeDescendants parent hacc j :=
  (mem_treeDescendants_iff parent hacc j j).mpr (self_mem_treeAncestors parent hacc j)

/-- Every child `i` with `parent i = some p` belongs to `treeDescendants parent hacc p`. -/
theorem mem_treeDescendants_of_parent_some {parent : B → Option B}
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j) {i p : B}
    (hi : parent i = some p) :
    i ∈ treeDescendants parent hacc p :=
  (mem_treeDescendants_iff parent hacc i p).mpr (parent_mem_treeAncestors hacc hi)

private lemma notMem_biUnion_treeDescendants (parent : B → Option B)
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j) (m : B) :
    m ∉ Finset.biUnion (Finset.univ.filter fun j ↦ parent j = some m)
      (treeDescendants parent hacc) := by
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_treeDescendants_iff]
  rintro ⟨j, hj, hjm⟩
  have hmj : m ∈ treeAncestors parent hacc j := parent_mem_treeAncestors hacc hj
  have heq : j = m := treeAncestors_antisymm hjm hmj
  subst heq
  exact ne_of_parent_some hacc hj rfl

private lemma pairwiseDisjoint_treeDescendants_children (parent : B → Option B)
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j) (m : B) :
    Set.PairwiseDisjoint (↑(Finset.univ.filter fun j ↦ parent j = some m) : Set B)
      (treeDescendants parent hacc) := by
  intro j₁ hj₁ j₂ hj₂ hne
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
  refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
  rw [mem_treeDescendants_iff] at hu₁ hu₂
  rcases treeAncestors_comparable hu₁ hu₂ with h12 | h21
  · rw [treeAncestors_eq_of_parent_some hacc hj₂, Finset.mem_insert] at h12
    have h1m : j₁ ∈ treeAncestors parent hacc m := h12.resolve_left hne
    have hm1 : m ∈ treeAncestors parent hacc j₁ := parent_mem_treeAncestors hacc hj₁
    have heq : j₁ = m := treeAncestors_antisymm h1m hm1
    subst heq; exact ne_of_parent_some hacc hj₁ rfl
  · rw [treeAncestors_eq_of_parent_some hacc hj₁, Finset.mem_insert] at h21
    have h2m : j₂ ∈ treeAncestors parent hacc m := h21.resolve_left (Ne.symm hne)
    have hm2 : m ∈ treeAncestors parent hacc j₂ := parent_mem_treeAncestors hacc hj₂
    have heq : j₂ = m := treeAncestors_antisymm h2m hm2
    subst heq; exact ne_of_parent_some hacc hj₂ rfl

/-- Disjoint subtree decomposition: `treeDescendants parent hacc m` is the disjoint union of
`{m}` and the descendant subtrees of all immediate children `j` with `parent j = some m`. -/
theorem treeDescendants_eq_insert_biUnion (parent : B → Option B)
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j) (m : B) :
    treeDescendants parent hacc m =
      insert m (Finset.biUnion (Finset.univ.filter fun j ↦ parent j = some m)
        (treeDescendants parent hacc)) := by
  ext u
  simp only [mem_treeDescendants_iff, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and]
  refine ⟨fun hmu ↦ ?_, ?_⟩
  · induction u using (⟨hacc⟩ : WellFounded _).induction with
    | h u ih =>
      by_cases hum : u = m
      · exact Or.inl hum
      · cases hu : parent u with
        | none =>
          rw [treeAncestors_eq_of_parent_none hacc hu, Finset.mem_singleton] at hmu
          exact absurd hmu.symm hum
        | some p =>
          rw [treeAncestors_eq_of_parent_some hacc hu, Finset.mem_insert] at hmu
          have hmp : m ∈ treeAncestors parent hacc p := hmu.resolve_left (Ne.symm hum)
          rcases ih p hu hmp with hpm | ⟨j, hj, hjp⟩
          · subst hpm
            exact Or.inr ⟨u, hu, self_mem_treeAncestors parent hacc u⟩
          · exact Or.inr ⟨j, hj, treeAncestors_trans hjp (parent_mem_treeAncestors hacc hu)⟩
  · rintro (hum | ⟨j, hj, hju⟩)
    · subst hum; exact self_mem_treeAncestors parent hacc u
    · exact treeAncestors_trans (parent_mem_treeAncestors hacc hj) hju

end Descendants

/-! ### 2. Path-Intersection and LinDistFlow Matrices -/

section PathIntersection

section MatrixDefs

variable {B : Type*} [DecidableEq B]

/-- Weighted path-intersection matrix whose `(i, j)` entry sums `w k` over common ancestors
`k ∈ treeAncestors parent hacc i ∩ treeAncestors parent hacc j`. -/
@[expose]
def pathIntersectionMatrix (parent : B → Option B)
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j) (w : B → ℝ) :
    Matrix B B ℝ :=
  Matrix.of fun i j ↦ ∑ k ∈ treeAncestors parent hacc i ∩ treeAncestors parent hacc j, w k

theorem pathIntersectionMatrix_def (parent : B → Option B)
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j) (w : B → ℝ) :
    pathIntersectionMatrix parent hacc w = Matrix.of fun i j ↦
      ∑ k ∈ treeAncestors parent hacc i ∩ treeAncestors parent hacc j, w k :=
  rfl

@[simp, grind =]
theorem pathIntersectionMatrix_apply (parent : B → Option B)
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j) (w : B → ℝ) (i j : B) :
    pathIntersectionMatrix parent hacc w i j =
      ∑ k ∈ treeAncestors parent hacc i ∩ treeAncestors parent hacc j, w k :=
  rfl

/-- Symmetry of the weighted path-intersection matrix `pathIntersectionMatrix`. -/
theorem isSymm_pathIntersectionMatrix (parent : B → Option B)
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j) (w : B → ℝ) :
    (pathIntersectionMatrix parent hacc w).IsSymm := by
  ext i j
  simp only [transpose_apply, pathIntersectionMatrix_apply, Finset.inter_comm]

/-- Lossless `LinDistFlow` voltage-sensitivity matrix `(2 : ℝ) • pathIntersectionMatrix`, mapping
nodal power withdrawals to squared voltage drops. -/
@[expose]
def linDistFlowMatrix (parent : B → Option B)
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j) (w : B → ℝ) :
    Matrix B B ℝ :=
  (2 : ℝ) • pathIntersectionMatrix parent hacc w

theorem linDistFlowMatrix_def (parent : B → Option B)
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j) (w : B → ℝ) :
    linDistFlowMatrix parent hacc w = (2 : ℝ) • pathIntersectionMatrix parent hacc w :=
  rfl

@[simp, grind =]
theorem linDistFlowMatrix_apply (parent : B → Option B)
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j) (w : B → ℝ) (i j : B) :
    linDistFlowMatrix parent hacc w i j =
      2 * ∑ k ∈ treeAncestors parent hacc i ∩ treeAncestors parent hacc j, w k :=
  rfl

/-- Symmetry of the `LinDistFlow` matrix `linDistFlowMatrix`. -/
theorem isSymm_linDistFlowMatrix (parent : B → Option B)
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j) (w : B → ℝ) :
    (linDistFlowMatrix parent hacc w).IsSymm := by
  ext i j
  simp only [transpose_apply, linDistFlowMatrix_apply, Finset.inter_comm]

end MatrixDefs

section MatrixMulVec

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- Ancestor-descendant summation formula for `linDistFlowMatrix parent hacc w *ᵥ z`: entry `i`
equals `2 * ∑ k ∈ treeAncestors parent hacc i, w k * ∑ j ∈ treeDescendants parent hacc k, z j`.
-/
theorem linDistFlowMatrix_mulVec_apply (parent : B → Option B)
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j) (w z : B → ℝ) (i : B) :
    (linDistFlowMatrix parent hacc w *ᵥ z) i =
      2 * ∑ k ∈ treeAncestors parent hacc i, w k * ∑ j ∈ treeDescendants parent hacc k, z j := by
  rw [mulVec, dotProduct]
  have hterm : ∀ j : B,
      linDistFlowMatrix parent hacc w i j * z j =
      2 * ∑ k ∈ treeAncestors parent hacc i,
        if k ∈ treeAncestors parent hacc j then w k * z j else 0 := fun j ↦ by
    rw [linDistFlowMatrix_apply, mul_assoc, Finset.sum_mul]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext k; simp [Finset.mem_inter, Finset.mem_filter]) fun k _ ↦ rfl
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  refine congrArg (2 * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [Finset.mul_sum, ← Finset.sum_filter]
  refine Finset.sum_congr (by ext j; simp) fun j _ ↦ rfl

end MatrixMulVec

end PathIntersection

/-! ### 3. Tree Network Incidence, Ohm Telescoping, and LinDistFlow Equivalence -/

section TreeDistFlow

section Endpoints

variable {B : Type*}

/-- Sending-end bus map of a rooted radial tree network (`parent : B → Option B`), orienting branch
`i : B` from `parent i` to `some i`. -/
@[expose]
def treeFrom (parent : B → Option B) : B → Option B := parent

theorem treeFrom_def (parent : B → Option B) : treeFrom parent = parent := rfl

@[simp, grind =]
theorem treeFrom_apply (parent : B → Option B) (i : B) : treeFrom parent i = parent i := rfl

/-- Receiving-end bus map `some : B → Option B` of a rooted radial tree network. -/
@[expose]
def treeTo : B → Option B := some

theorem treeTo_def : (treeTo : B → Option B) = some := rfl

@[simp, grind =]
theorem treeTo_apply (i : B) : (treeTo : B → Option B) i = some i := rfl

end Endpoints

section OhmTelescoping

variable {B : Type*} [DecidableEq B]

/-- Exact lossless Ohm voltage telescoping on a rooted radial tree: `v none = v₀` and
`IsDistFlowOhm (treeFrom parent) treeTo r x P Q v 0` hold if and only if `v none = v₀` and
`v (some i) = v₀ - 2 * ∑ k ∈ treeAncestors parent hacc i, (r k * P k + x k * Q k)` for all `i`. -/
theorem tree_ohm_zero_loss_iff (parent : B → Option B)
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j)
    (v₀ : ℝ) (r x P Q : B → ℝ) (v : Option B → ℝ) :
    (v none = v₀ ∧ IsDistFlowOhm (treeFrom parent) treeTo r x P Q v 0) ↔
      v none = v₀ ∧ ∀ i : B,
        v (some i) = v₀ - 2 * ∑ k ∈ treeAncestors parent hacc i, (r k * P k + x k * Q k) := by
  refine ⟨fun ⟨hv₀, hohm⟩ ↦ ⟨hv₀, fun i ↦ ?_⟩, fun ⟨hv₀, hv⟩ ↦ ⟨hv₀, fun e ↦ ?_⟩⟩
  · induction i using (⟨hacc⟩ : WellFounded _).induction with
    | h i ih =>
      have hi := hohm i
      simp only [treeFrom_apply, treeTo_apply, Pi.zero_apply, mul_zero, add_zero] at hi
      cases hp : parent i with
      | none =>
        rw [hp, hv₀] at hi
        rw [treeAncestors_eq_of_parent_none hacc hp, Finset.sum_singleton]
        exact hi
      | some p =>
        rw [hp, ih p hp] at hi
        rw [treeAncestors_eq_of_parent_some hacc hp,
          Finset.sum_insert (notMem_treeAncestors_of_parent_some hacc hp)]
        linarith
  · simp only [treeFrom_apply, treeTo_apply, Pi.zero_apply, mul_zero, add_zero]
    cases he : parent e with
    | none =>
      rw [hv₀, hv e, treeAncestors_eq_of_parent_none hacc he, Finset.sum_singleton]
    | some p =>
      rw [hv p, hv e, treeAncestors_eq_of_parent_some hacc he,
        Finset.sum_insert (notMem_treeAncestors_of_parent_some hacc he)]
      linarith

end OhmTelescoping

section BalanceAndFeasibility

variable {B : Type*} [Fintype B] [DecidableEq B]

private lemma incidence_tree_some_apply (parent : B → Option B) (P : B → ℝ) (j : B) :
    (ElectricalNetwork.directedIncidenceMatrix (treeFrom parent) treeTo *ᵥ P) (some j) =
      P j - ∑ k ∈ Finset.univ.filter (fun k ↦ parent k = some j), P k := by
  rw [mulVec, dotProduct]
  simp only [ElectricalNetwork.directedIncidenceMatrix_apply, treeFrom_apply, treeTo_apply,
    Option.some.injEq, sub_mul, boole_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_ite_eq]
    simp
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : parent k = some j
    · simp [h]
    · have h' : some j ≠ parent k := Ne.symm h
      simp [h, h']

/-- Exact lossless non-slack nodal conservation on a rooted radial tree:
`(A *ᵥ P) (some j) = Z j` for all non-slack buses `j : B` if and only if each branch flow `P k`
equals the subtree sum `∑ i ∈ treeDescendants parent hacc k, Z i`. -/
theorem tree_nonSlack_balance_iff (parent : B → Option B)
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j) (P Z : B → ℝ) :
    (∀ j : B,
      (ElectricalNetwork.directedIncidenceMatrix (treeFrom parent) treeTo *ᵥ P) (some j) = Z j) ↔
      ∀ k : B, P k = ∑ i ∈ treeDescendants parent hacc k, Z i := by
  simp_rw [incidence_tree_some_apply]
  refine ⟨fun hbal k ↦ ?_, fun hP j ↦ ?_⟩
  · let m : B → ℕ := fun u ↦ Fintype.card B - (treeAncestors parent hacc u).card
    induction k using (measure m).wf.induction with
    | h k ih =>
      have hk := hbal k
      have hsub : ∀ c ∈ Finset.univ.filter (fun c ↦ parent c = some k),
          P c = ∑ i ∈ treeDescendants parent hacc c, Z i := fun c hc ↦ by
        have hpc : parent c = some k := (Finset.mem_filter.mp hc).2
        have hlt : m c < m k := by
          have hcard_c : (treeAncestors parent hacc c).card =
              (treeAncestors parent hacc k).card + 1 := by
            rw [treeAncestors_eq_of_parent_some hacc hpc,
              Finset.card_insert_of_notMem (notMem_treeAncestors_of_parent_some hacc hpc)]
          have hle : (treeAncestors parent hacc c).card ≤ Fintype.card B := Finset.card_le_univ _
          change Fintype.card B - (treeAncestors parent hacc c).card <
            Fintype.card B - (treeAncestors parent hacc k).card
          omega
        exact ih c hlt
      rw [Finset.sum_congr rfl hsub,
        ← Finset.sum_biUnion (pairwiseDisjoint_treeDescendants_children parent hacc k)] at hk
      have hdesc := treeDescendants_eq_insert_biUnion parent hacc k
      rw [hdesc, Finset.sum_insert (notMem_biUnion_treeDescendants parent hacc k)]
      linarith
  · have hdesc := treeDescendants_eq_insert_biUnion parent hacc j
    have hPj := hP j
    rw [hdesc, Finset.sum_insert (notMem_biUnion_treeDescendants parent hacc j),
      Finset.sum_biUnion (pairwiseDisjoint_treeDescendants_children parent hacc j)] at hPj
    have hsub : (∑ x ∈ Finset.univ.filter (fun k ↦ parent k = some j),
        ∑ i ∈ treeDescendants parent hacc x, Z i) =
        ∑ k ∈ Finset.univ.filter (fun k ↦ parent k = some j), P k :=
      Finset.sum_congr rfl fun k _ ↦ (hP k).symm
    linarith

/-- **Closed-form uniqueness and feasibility characterization of `IsLinDistFlowFeasible` on
rooted radial tree distribution networks**: branch flows are subtree load sums and non-slack
squared voltages equal `v₀ - linDistFlowMatrix r *ᵥ (-pInj) - linDistFlowMatrix x *ᵥ (-qInj)`. -/
theorem isLinDistFlowFeasible_tree_iff (parent : B → Option B)
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j)
    (v₀ : ℝ) (r x sMax : B → ℝ) (vMin vMax pInj qInj : Option B → ℝ)
    (P Q : B → ℝ) (v : Option B → ℝ) :
    IsLinDistFlowFeasible (treeFrom parent) treeTo none v₀ r x sMax vMin vMax pInj qInj P Q v ↔
      (∀ k : B, P k = ∑ j ∈ treeDescendants parent hacc k, -pInj (some j)) ∧
        (∀ k : B, Q k = ∑ j ∈ treeDescendants parent hacc k, -qInj (some j)) ∧
        v none = v₀ ∧
        (∀ i : B, v (some i) =
          v₀ - (linDistFlowMatrix parent hacc r *ᵥ (fun j ↦ -pInj (some j))) i -
            (linDistFlowMatrix parent hacc x *ᵥ (fun j ↦ -qInj (some j))) i) ∧
        (∀ u : Option B, 0 ≤ v u) ∧ IsVoltageBounded vMin vMax v ∧
        IsBranchThermalBounded sMax P Q := by
  rw [isLinDistFlowFeasible_iff]
  have hopt : ∀ (f : Option B → ℝ) (g : Option B → ℝ),
      (∀ u : Option B, u ≠ none → f u = g u) ↔ ∀ j : B, f (some j) = g (some j) :=
    fun f g ↦ ⟨fun h j ↦ h (some j) (Option.some_ne_none j),
      fun h u hu ↦ by cases u with | none => exact absurd rfl hu | some j => exact h j⟩
  rw [hopt _ (fun u ↦ -pInj u), hopt _ (fun u ↦ -qInj u),
    tree_nonSlack_balance_iff parent hacc P (fun j ↦ -pInj (some j)),
    tree_nonSlack_balance_iff parent hacc Q (fun j ↦ -qInj (some j))]
  refine ⟨fun ⟨hv₀, hP, hQ, hohm, hv_nonneg, hvb, hth⟩ ↦ ?_,
    fun ⟨hP, hQ, hv₀, hv, hv_nonneg, hvb, hth⟩ ↦ ?_⟩
  · obtain ⟨_, hv_ohm⟩ := (tree_ohm_zero_loss_iff parent hacc v₀ r x P Q v).mp ⟨hv₀, hohm⟩
    refine ⟨hP, hQ, hv₀, fun i ↦ ?_, hv_nonneg, hvb, hth⟩
    rw [hv_ohm i, linDistFlowMatrix_mulVec_apply, linDistFlowMatrix_mulVec_apply]
    simp_rw [hP, hQ]
    rw [Finset.sum_add_distrib]
    ring
  · refine ⟨hv₀, hP, hQ, ?_, hv_nonneg, hvb, hth⟩
    refine ((tree_ohm_zero_loss_iff parent hacc v₀ r x P Q v).mpr ⟨hv₀, fun i ↦ ?_⟩).2
    rw [hv i, linDistFlowMatrix_mulVec_apply, linDistFlowMatrix_mulVec_apply]
    simp_rw [hP, hQ]
    rw [Finset.sum_add_distrib]
    ring

end BalanceAndFeasibility

end TreeDistFlow

/-! ### 4. Quadratic Energy Identity and Positive Definiteness -/

section Positivity

section QuadraticForm

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- Quadratic form identity for `linDistFlowMatrix`:
`z ⬝ᵥ (linDistFlowMatrix parent hacc w *ᵥ z)` equals
`2 * ∑ k : B, w k * (∑ i ∈ treeDescendants parent hacc k, z i) ^ 2`. -/
theorem dotProduct_linDistFlowMatrix_mulVec (parent : B → Option B)
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j) (w z : B → ℝ) :
    z ⬝ᵥ (linDistFlowMatrix parent hacc w *ᵥ z) =
      2 * ∑ k : B, w k * (∑ i ∈ treeDescendants parent hacc k, z i) ^ 2 := by
  rw [dotProduct]
  have hterm : ∀ i : B,
      z i * (linDistFlowMatrix parent hacc w *ᵥ z) i =
      2 * ∑ k : B, if i ∈ treeDescendants parent hacc k then
        w k * z i * (∑ j ∈ treeDescendants parent hacc k, z j) else 0 := fun i ↦ by
    rw [linDistFlowMatrix_mulVec_apply, mul_left_comm, Finset.mul_sum, ← Finset.sum_filter]
    refine congrArg (2 * ·) (Finset.sum_congr (by ext k; simp) fun k _ ↦ by ring)
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  refine congrArg (2 * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_mul,
    ← Finset.mul_sum]
  ring

end QuadraticForm

section Definiteness

variable {B : Type*} [Finite B] [DecidableEq B]

/-- Positive semidefiniteness of `linDistFlowMatrix` whenever all branch weights `w k ≥ 0`. -/
theorem posSemidef_linDistFlowMatrix (parent : B → Option B)
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j) {w : B → ℝ}
    (hw : ∀ k : B, 0 ≤ w k) :
    (linDistFlowMatrix parent hacc w).PosSemidef := by
  have := Fintype.ofFinite B
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_linDistFlowMatrix parent hacc w)) fun z ↦ ?_
  rw [star_trivial, dotProduct_linDistFlowMatrix_mulVec]
  exact mul_nonneg zero_le_two (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (sq_nonneg _))

/-- Positive definiteness of `linDistFlowMatrix` whenever all branch weights `w k > 0`. -/
theorem posDef_linDistFlowMatrix (parent : B → Option B)
    (hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j) {w : B → ℝ}
    (hw : ∀ k : B, 0 < w k) :
    (linDistFlowMatrix parent hacc w).PosDef := by
  have := Fintype.ofFinite B
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_linDistFlowMatrix parent hacc w)) fun z hz ↦ ?_
  rw [star_trivial, dotProduct_linDistFlowMatrix_mulVec]
  have hsupp : (Finset.univ.filter fun i : B ↦ z i ≠ 0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hz (funext fun i ↦ by
      by_contra hzi
      have hi : i ∈ Finset.univ.filter fun i : B ↦ z i ≠ 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩
      rw [hemp] at hi
      exact Finset.notMem_empty i hi)
  obtain ⟨k, hk_mem, hk_max⟩ := Finset.exists_max_image
    (Finset.univ.filter fun i : B ↦ z i ≠ 0) (fun i ↦ (treeAncestors parent hacc i).card) hsupp
  have hzk : z k ≠ 0 := (Finset.mem_filter.mp hk_mem).2
  have hdesc_eq : ∑ i ∈ treeDescendants parent hacc k, z i = z k := by
    refine Finset.sum_eq_single k (fun i hi hik ↦ ?_)
      (fun hk_not ↦ False.elim (hk_not (self_mem_treeDescendants parent hacc k)))
    by_contra hzi
    have hi_mem : i ∈ Finset.univ.filter fun i : B ↦ z i ≠ 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩
    have hsub : treeAncestors parent hacc k ⊆ treeAncestors parent hacc i :=
      (mem_treeDescendants_iff_subset parent hacc i k).mp hi
    have heq_anc : treeAncestors parent hacc k = treeAncestors parent hacc i :=
      Finset.eq_of_subset_of_card_le hsub (hk_max i hi_mem)
    have hik_anc : i ∈ treeAncestors parent hacc k := by
      rw [heq_anc]; exact self_mem_treeAncestors parent hacc i
    exact hik (treeAncestors_antisymm hik_anc ((mem_treeDescendants_iff parent hacc i k).mp hi))
  refine mul_pos zero_lt_two (Finset.sum_pos'
    (fun m _ ↦ mul_nonneg (hw m).le (sq_nonneg _)) ⟨k, Finset.mem_univ k, ?_⟩)
  rw [hdesc_eq]
  exact mul_pos (hw k) (sq_pos_of_ne_zero hzk)

end Definiteness

end Positivity

end Optimization
