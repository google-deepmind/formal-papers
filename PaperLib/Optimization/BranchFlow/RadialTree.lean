/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Rooted-Tree Topologies, Incidence--Descendant Duality, and Sensitivity Matrices

Rooted-tree network algebra and graph-theoretic foundations for radial electrical distribution
networks with slack reference bus `0 : Fin (N + 1)` and non-reference buses `Fin N` (embedded via
`Fin.succ`):

1. **Rooted-tree topology and incidence--descendant duality (`Optimization.RadialTreeTopology`)**:
   topological parent map `parent : Fin N → Fin (N + 1)` satisfying `(parent n : ℕ) ≤ (n : ℕ)`,
   decidable ancestor order `IsAncestor`, subtree and direct-children sets `descendantSet` and
   `childrenSet`, recursive subtree sum decomposition, lower-triangular descendant matrix
   `D := descendantMatrix`, non-reference incidence submatrix `A := incidenceSubmatrix`, slack
   reference column `a₀ := referenceIncidenceCol`, full incidence matrix `fullIncidenceMatrix`,
   exact inverse identities `A * Dᵀ = -1`, `D * Aᵀ = -1`, `Dᵀ * A = -1`, `Aᵀ * D = -1`, and
   `A⁻¹ = -Dᵀ`, slack recovery `Dᵀ *ᵥ a₀ = 1`, and nodal voltage assembly `busVoltage`.
2. **Resistance, reactance, and quadratic loss voltage matrices (`resistanceMatrix`,
   `reactanceMatrix`, `lossVoltageMatrix`)**: exact definitions `R := Dᵀ * diag(r) * D`,
   `X := Dᵀ * diag(x) * D`, and
   `M := Dᵀ * diag(r) * (1 - 2 • D) * diag(r) + Dᵀ * diag(x) * (1 - 2 • D) * diag(x)`, symmetry
   of `R` and `X`, entrywise sign theorems `0 ≤ R i j`, `0 ≤ X i j`, `M i j ≤ 0`, and
   `0 ≤ ((D - 1) * diag(d)) i j`, and explicit matrix-vector product formulas.
3. **Graph-theoretic tree equivalence (`toSimpleGraph`, `isTree_toSimpleGraph`,
   `isAncestor_toSimpleGraph_iff`)**: canonical undirected graph structure on `Fin (N + 1)`,
   proof of `SimpleGraph.IsTree`, and exact equivalence between `RadialTreeTopology.IsAncestor`
   and `SimpleGraph.IsTree.IsAncestor 0`.

## Main declarations

- `Optimization.RadialTreeTopology`, `Optimization.RadialTreeTopology.IsAncestor`,
  `Optimization.RadialTreeTopology.instDecidableRelIsAncestor`,
  `Optimization.RadialTreeTopology.descendantSet`, `Optimization.RadialTreeTopology.childrenSet`.
- `Optimization.RadialTreeTopology.sum_strictDescendants_eq_sum_children`,
  `Optimization.RadialTreeTopology.sum_descendantSet_eq_add_children`.
- `Optimization.RadialTreeTopology.descendantMatrix`,
  `Optimization.RadialTreeTopology.incidenceSubmatrix`,
  `Optimization.RadialTreeTopology.referenceIncidenceCol`,
  `Optimization.RadialTreeTopology.fullIncidenceMatrix`,
  `Optimization.RadialTreeTopology.busVoltage`.
- `Optimization.RadialTreeTopology.incidenceSubmatrix_mul_descendantMatrix_transpose`,
  `Optimization.RadialTreeTopology.descendantMatrix_mul_incidenceSubmatrix_transpose`,
  `Optimization.RadialTreeTopology.descendantMatrix_transpose_mul_incidenceSubmatrix`,
  `Optimization.RadialTreeTopology.incidenceSubmatrix_transpose_mul_descendantMatrix`,
  `Optimization.RadialTreeTopology.inv_incidenceSubmatrix_eq_neg_descendantMatrix_transpose`,
  `Optimization.RadialTreeTopology.incidenceSubmatrix_mulVec_one_add_reference`,
  `Optimization.RadialTreeTopology.descendantMatrix_transpose_mulVec_reference`,
  `Optimization.RadialTreeTopology.busVoltage_parent_eq`.
- `Optimization.RadialTreeTopology.resistanceMatrix`,
  `Optimization.RadialTreeTopology.reactanceMatrix`,
  `Optimization.RadialTreeTopology.lossVoltageMatrix`,
  `Optimization.RadialTreeTopology.resistanceMatrix_nonneg`,
  `Optimization.RadialTreeTopology.reactanceMatrix_nonneg`,
  `Optimization.RadialTreeTopology.lossVoltageMatrix_nonpos`,
  `Optimization.RadialTreeTopology.lossVoltageMatrix_mulVec_apply`,
  `Optimization.RadialTreeTopology.descendantMatrix_sub_one_mul_diagonal_nonneg`.
- `Optimization.RadialTreeTopology.toSimpleGraph`,
  `Optimization.RadialTreeTopology.isTree_toSimpleGraph`,
  `Optimization.RadialTreeTopology.isAncestor_toSimpleGraph_iff`.

## References

* Kin Cheong Sou, Henrik Sandberg, *Resilient Scheduling of Control Software Updates in Radial
  Power Distribution Systems*, arXiv:2307.12277 (2023) (source licensed under CC BY 4.0).
-/

public section

open Matrix

namespace Optimization

/-! ### 1. Rooted-Tree Topology and Incidence--Descendant Duality -/

section Topology

/-- Topological representation of a rooted radial distribution network on `N` non-reference buses
(`0, ..., N - 1`, embedded as `n.succ : Fin (N + 1)`) and slack reference bus `0 : Fin (N + 1)`.
Line `n : Fin N` is oriented from parent bus `parent n` to bus `n.succ`, ordered so that every
parent precedes its child (`(parent n : ℕ) ≤ (n : ℕ)`, equivalently `parent n < n.succ`). -/
@[ext]
structure RadialTreeTopology (N : ℕ) where
  /-- Parent bus in `Fin (N + 1)` of non-reference bus `n.succ`. -/
  parent : Fin N → Fin (N + 1)
  /-- Topological tree ordering condition: `(parent n : ℕ) ≤ (n : ℕ)`. -/
  parent_le : ∀ n : Fin N, (parent n : ℕ) ≤ (n : ℕ)

/-- `T.IsAncestor n m` means non-reference bus `n` lies on the directed path from the slack bus
`0` to non-reference bus `m` (equivalently `m` lies in the subtree rooted at `n`). -/
def RadialTreeTopology.IsAncestor {N : ℕ} (T : RadialTreeTopology N) (n m : Fin N) : Prop :=
  Relation.ReflTransGen (fun a b : Fin N ↦ T.parent b = a.succ) n m

/-- Definitional characterization of `RadialTreeTopology.IsAncestor`. -/
theorem RadialTreeTopology.isAncestor_def {N : ℕ} (T : RadialTreeTopology N) (n m : Fin N) :
    T.IsAncestor n m ↔ Relation.ReflTransGen (fun a b : Fin N ↦ T.parent b = a.succ) n m := by rfl

/-- Reflexivity of `RadialTreeTopology.IsAncestor`. -/
@[simp] theorem RadialTreeTopology.isAncestor_self {N : ℕ} (T : RadialTreeTopology N)
    (n : Fin N) : T.IsAncestor n n := by exact Relation.ReflTransGen.refl

/-- Transitivity of `RadialTreeTopology.IsAncestor`. -/
theorem RadialTreeTopology.isAncestor_trans {N : ℕ} (T : RadialTreeTopology N) {a b c : Fin N}
    (hab : T.IsAncestor a b) (hbc : T.IsAncestor b c) : T.IsAncestor a c := by exact hab.trans hbc

/-- Step characterization of `T.IsAncestor n m`: either `n = m` or `parent m = p.succ` for some
non-reference parent `p` with `T.IsAncestor n p`. -/
theorem RadialTreeTopology.isAncestor_iff {N : ℕ} (T : RadialTreeTopology N) (n m : Fin N) :
    T.IsAncestor n m ↔ n = m ∨ ∃ p : Fin N, T.parent m = p.succ ∧ T.IsAncestor n p := by
  rw [isAncestor_def, Relation.ReflTransGen.cases_tail_iff]
  simp only [eq_comm (a := m) (b := n), and_comm, ← isAncestor_def]

/-- Every ancestor `n` of `m` precedes `m` in topological order (`(n : ℕ) ≤ (m : ℕ)`). -/
theorem RadialTreeTopology.isAncestor_le {N : ℕ} (T : RadialTreeTopology N) {n m : Fin N}
    (h : T.IsAncestor n m) : (n : ℕ) ≤ (m : ℕ) := by
  rw [isAncestor_def] at h
  induction h with
  | refl => exact le_rfl
  | @tail b c _ hbc ih =>
      have hp := T.parent_le c
      have hcb : (T.parent c : ℕ) = (b : ℕ) + 1 := Fin.val_eq_of_eq hbc
      omega

/-- Antisymmetry of `RadialTreeTopology.IsAncestor`. -/
theorem RadialTreeTopology.isAncestor_antisymm {N : ℕ} (T : RadialTreeTopology N) {n m : Fin N}
    (h1 : T.IsAncestor n m) (h2 : T.IsAncestor m n) : n = m :=
  Fin.ext (le_antisymm (T.isAncestor_le h1) (T.isAncestor_le h2))

/-- Decidability of the ancestor relation `T.IsAncestor` by upward parent traversal. -/
instance RadialTreeTopology.instDecidableRelIsAncestor {N : ℕ} (T : RadialTreeTopology N) :
    DecidableRel T.IsAncestor := fun n m ↦
  let rec go : (fuel : ℕ) → (m : Fin N) → (m : ℕ) < fuel → Decidable (T.IsAncestor n m)
    | 0, _, hlt => absurd hlt (Nat.not_lt_zero _)
    | fuel + 1, m, hlt =>
        if hnm : n = m then
          isTrue (hnm ▸ T.isAncestor_self n)
        else
          match hpm : T.parent m with
          | ⟨0, _⟩ =>
              isFalse (by
                rw [T.isAncestor_iff]
                rintro (rfl | ⟨p, hp, -⟩)
                · exact hnm rfl
                · exact Fin.succ_ne_zero p (hp.symm.trans hpm))
          | ⟨p + 1, hpv⟩ =>
              have hp_lt : p < N := Nat.lt_of_succ_lt_succ hpv
              have hpm_val : (T.parent m : ℕ) = p + 1 := congrArg Fin.val hpm
              have hpfuel : p < fuel := by have := T.parent_le m; omega
              match go fuel ⟨p, hp_lt⟩ hpfuel with
              | isTrue hanc =>
                  isTrue ((T.isAncestor_iff n m).mpr (Or.inr ⟨⟨p, hp_lt⟩, hpm, hanc⟩))
              | isFalse hnanc =>
                  isFalse (by
                    rw [T.isAncestor_iff]
                    rintro (rfl | ⟨q, hq, hnq⟩)
                    · exact hnm rfl
                    · obtain rfl : q = ⟨p, hp_lt⟩ :=
                        Fin.succ_injective _ (hq.symm.trans hpm)
                      exact hnanc hnq)
  go ((m : ℕ) + 1) m (Nat.lt_succ_self _)

/-- Parent--ancestor characterization: `k` is an ancestor of the non-reference parent of `m` if
and only if `k ≠ m` and `k` is an ancestor of `m`. -/
theorem RadialTreeTopology.isAncestor_parent_iff {N : ℕ} (T : RadialTreeTopology N)
    (k m : Fin N) :
    (∃ p : Fin N, T.parent m = p.succ ∧ T.IsAncestor k p) ↔
      k ≠ m ∧ T.IsAncestor k m := by
  constructor
  · rintro ⟨p, hp, hkp⟩
    have hkm : T.IsAncestor k m := (T.isAncestor_iff k m).mpr (Or.inr ⟨p, hp, hkp⟩)
    have hkp_le := T.isAncestor_le hkp
    have hp_lt : (p : ℕ) < (m : ℕ) := by
      have := T.parent_le m
      have : (T.parent m : ℕ) = (p : ℕ) + 1 := Fin.val_eq_of_eq hp
      omega
    exact ⟨fun heq ↦ by subst heq; omega, hkm⟩
  · rintro ⟨hne, hkm⟩
    rcases (T.isAncestor_iff k m).mp hkm with rfl | hparent
    · exact False.elim (hne rfl)
    · exact hparent

/-- Finite set of all descendants of non-reference bus `n` (including `n` itself). -/
def RadialTreeTopology.descendantSet {N : ℕ} (T : RadialTreeTopology N) (n : Fin N) :
    Finset (Fin N) :=
  Finset.univ.filter (T.IsAncestor n)

/-- Definitional unfolding of `RadialTreeTopology.descendantSet`. -/
theorem RadialTreeTopology.descendantSet_def {N : ℕ} (T : RadialTreeTopology N) (n : Fin N) :
    T.descendantSet n = Finset.univ.filter (T.IsAncestor n) := by rfl

/-- Membership characterization for `RadialTreeTopology.descendantSet`. -/
@[simp, grind =]
theorem RadialTreeTopology.mem_descendantSet_iff {N : ℕ} (T : RadialTreeTopology N)
    {n m : Fin N} : m ∈ T.descendantSet n ↔ T.IsAncestor n m := by
  simp [descendantSet]

/-- Every non-reference bus belongs to its own `descendantSet`. -/
theorem RadialTreeTopology.self_mem_descendantSet {N : ℕ} (T : RadialTreeTopology N)
    (n : Fin N) : n ∈ T.descendantSet n := by
  simp

/-- Finite set of non-reference direct children of non-reference bus `n`. -/
def RadialTreeTopology.childrenSet {N : ℕ} (T : RadialTreeTopology N) (n : Fin N) :
    Finset (Fin N) :=
  Finset.univ.filter fun c ↦ T.parent c = n.succ

/-- Definitional unfolding of `RadialTreeTopology.childrenSet`. -/
theorem RadialTreeTopology.childrenSet_def {N : ℕ} (T : RadialTreeTopology N) (n : Fin N) :
    T.childrenSet n = Finset.univ.filter fun c ↦ T.parent c = n.succ := by rfl

/-- Membership characterization for `RadialTreeTopology.childrenSet`. -/
@[simp, grind =]
theorem RadialTreeTopology.mem_childrenSet_iff {N : ℕ} (T : RadialTreeTopology N)
    {n c : Fin N} : c ∈ T.childrenSet n ↔ T.parent c = n.succ := by
  simp [childrenSet]

private theorem existsUnique_child_of_strictDescendant {N : ℕ} (T : RadialTreeTopology N)
    {n m : Fin N} (hnm : T.IsAncestor n m) (hne : m ≠ n) :
    ∃! c : Fin N, T.parent c = n.succ ∧ T.IsAncestor c m := by
  suffices ∀ (k : ℕ) (m : Fin N), (m : ℕ) = k → T.IsAncestor n m → m ≠ n →
      ∃! c : Fin N, T.parent c = n.succ ∧ T.IsAncestor c m from this (m : ℕ) m rfl hnm hne
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro m hm hnm hne
      rcases (T.isAncestor_iff n m).mp hnm with rfl | ⟨p, hp, hnp⟩
      · exact False.elim (hne rfl)
      · by_cases hpn : p = n
        · subst p
          refine ⟨m, ⟨hp, T.isAncestor_self m⟩, fun c' ⟨hc'p, hc'm⟩ ↦ ?_⟩
          by_contra hne_c
          obtain ⟨q, hq, hc'q⟩ := (T.isAncestor_parent_iff c' m).mpr ⟨hne_c, hc'm⟩
          have hqn : q = n := Fin.succ_injective _ (hq.symm.trans hp)
          subst q
          have := T.isAncestor_le hc'q
          have : (T.parent c' : ℕ) = (n : ℕ) + 1 := Fin.val_eq_of_eq hc'p
          have := T.parent_le c'
          omega
        · have hpk : (p : ℕ) < k := by
            have := T.parent_le m
            have : (T.parent m : ℕ) = (p : ℕ) + 1 := Fin.val_eq_of_eq hp
            omega
          obtain ⟨c0, ⟨hc0p, hc0p'⟩, hc0_uniq⟩ := ih (p : ℕ) hpk p rfl hnp hpn
          refine ⟨c0, ⟨hc0p, (T.isAncestor_iff c0 m).mpr (Or.inr ⟨p, hp, hc0p'⟩)⟩,
            fun c' ⟨hc'p, hc'm⟩ ↦ ?_⟩
          have hne_cm : c' ≠ m :=
            fun heq ↦ hpn (Fin.succ_injective _ (by rw [← hp, ← heq, hc'p]))
          obtain ⟨q, hq, hc'q⟩ := (T.isAncestor_parent_iff c' m).mpr ⟨hne_cm, hc'm⟩
          obtain rfl : q = p := Fin.succ_injective _ (hq.symm.trans hp)
          exact hc0_uniq c' ⟨hc'p, hc'q⟩

/-- Summing any vector `f : Fin N → M` over all strict descendants of `n` equals summing over all
direct children `c` of `n` of the subtree sum `∑ m ∈ T.descendantSet c, f m`. -/
theorem RadialTreeTopology.sum_strictDescendants_eq_sum_children {N : ℕ}
    (T : RadialTreeTopology N) {M : Type*} [AddCommMonoid M] (n : Fin N) (f : Fin N → M) :
    ∑ m ∈ (T.descendantSet n).erase n, f m =
      ∑ c ∈ T.childrenSet n, ∑ m ∈ T.descendantSet c, f m := by
  have h1 : ∑ m ∈ (T.descendantSet n).erase n, f m =
      ∑ m : Fin N, if T.IsAncestor n m ∧ m ≠ n then f m else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext m; simp [and_comm]) fun _ _ ↦ rfl
  have h2 : ∑ c ∈ T.childrenSet n, ∑ m ∈ T.descendantSet c, f m =
      ∑ c : Fin N, ∑ m : Fin N,
        if T.parent c = n.succ ∧ T.IsAncestor c m then f m else 0 := by
    rw [childrenSet, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs with hc
    · rw [descendantSet, Finset.sum_filter]
      exact Finset.sum_congr rfl fun m _ ↦ by simp [hc]
    · exact (Finset.sum_eq_zero fun m _ ↦ by simp [hc]).symm
  rw [h1, h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm : T.IsAncestor n m ∧ m ≠ n
  · obtain ⟨c0, hc0, hc0_uniq⟩ := existsUnique_child_of_strictDescendant T hm.1 hm.2
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
    rw [Finset.sum_eq_single c0]
    · simp [hc0]
    · intro c _ hne
      have hnot : ¬(T.parent c = n.succ ∧ T.IsAncestor c m) := fun h ↦ hne (hc0_uniq c h)
      simp [hnot]
    · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    refine (Finset.sum_eq_zero fun c _ ↦ ?_).symm
    split_ifs with hc
    · exfalso
      have hnc : T.IsAncestor n c :=
        (T.isAncestor_iff n c).mpr (Or.inr ⟨n, hc.1, T.isAncestor_self n⟩)
      refine hm ⟨T.isAncestor_trans hnc hc.2, ?_⟩
      intro hmn
      subst hmn
      have := T.isAncestor_le hc.2
      have : (T.parent c : ℕ) = (m : ℕ) + 1 := Fin.val_eq_of_eq hc.1
      have := T.parent_le c
      omega
    · rfl

/-- Splitting a subtree sum at root `n`:
`∑ m ∈ T.descendantSet n, f m = f n + ∑ c ∈ T.childrenSet n, ∑ m ∈ T.descendantSet c, f m`. -/
theorem RadialTreeTopology.sum_descendantSet_eq_add_children {N : ℕ}
    (T : RadialTreeTopology N) {M : Type*} [AddCommMonoid M] (n : Fin N) (f : Fin N → M) :
    ∑ m ∈ T.descendantSet n, f m =
      f n + ∑ c ∈ T.childrenSet n, ∑ m ∈ T.descendantSet c, f m := by
  rw [← Finset.add_sum_erase _ f (T.self_mem_descendantSet n),
    T.sum_strictDescendants_eq_sum_children n f]

/-- `N × N` descendant matrix `D` with `D n m = 1` if `T.IsAncestor n m` and `0` otherwise. -/
def RadialTreeTopology.descendantMatrix {N : ℕ} (T : RadialTreeTopology N) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun n m ↦ if T.IsAncestor n m then 1 else 0

/-- Definitional unfolding of `RadialTreeTopology.descendantMatrix`. -/
theorem RadialTreeTopology.descendantMatrix_def {N : ℕ} (T : RadialTreeTopology N) :
    T.descendantMatrix = Matrix.of fun n m ↦ if T.IsAncestor n m then 1 else 0 := by rfl

/-- Entrywise evaluation of `RadialTreeTopology.descendantMatrix`. -/
@[simp, grind =]
theorem RadialTreeTopology.descendantMatrix_apply {N : ℕ} (T : RadialTreeTopology N)
    (n m : Fin N) :
    T.descendantMatrix n m = if T.IsAncestor n m then 1 else 0 := by rfl

/-- Unit diagonal of `RadialTreeTopology.descendantMatrix`. -/
theorem RadialTreeTopology.descendantMatrix_diag {N : ℕ} (T : RadialTreeTopology N) (n : Fin N) :
    T.descendantMatrix n n = 1 := by
  simp

/-- Entrywise nonnegativity of `RadialTreeTopology.descendantMatrix`. -/
theorem RadialTreeTopology.descendantMatrix_nonneg {N : ℕ} (T : RadialTreeTopology N)
    (n m : Fin N) : 0 ≤ T.descendantMatrix n m := by
  rw [descendantMatrix_apply]; split_ifs <;> norm_num

/-- Matrix-vector action of `RadialTreeTopology.descendantMatrix` as a subtree sum over
`T.descendantSet n`. -/
theorem RadialTreeTopology.descendantMatrix_mulVec_apply {N : ℕ} (T : RadialTreeTopology N)
    (x : Fin N → ℝ) (n : Fin N) :
    (T.descendantMatrix *ᵥ x) n = ∑ m ∈ T.descendantSet n, x m := by
  simp [mulVec, dotProduct, descendantMatrix_apply, descendantSet, Finset.sum_filter]

/-- `N × N` non-reference line-bus incidence submatrix `A` with `A m n = 1` if `parent m = n.succ`
(line `m` leaves bus `n.succ`), `-1` if `m = n` (line `m` enters bus `n.succ`), and `0`
otherwise. -/
def RadialTreeTopology.incidenceSubmatrix {N : ℕ} (T : RadialTreeTopology N) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun m n ↦
    (if T.parent m = n.succ then (1 : ℝ) else 0) - (if m = n then 1 else 0)

/-- Definitional unfolding of `RadialTreeTopology.incidenceSubmatrix`. -/
theorem RadialTreeTopology.incidenceSubmatrix_def {N : ℕ} (T : RadialTreeTopology N) :
    T.incidenceSubmatrix = Matrix.of fun m n ↦
      (if T.parent m = n.succ then (1 : ℝ) else 0) - (if m = n then 1 else 0) := by rfl

/-- Entrywise evaluation of `RadialTreeTopology.incidenceSubmatrix`. -/
@[simp, grind =]
theorem RadialTreeTopology.incidenceSubmatrix_apply {N : ℕ} (T : RadialTreeTopology N)
    (m n : Fin N) :
    T.incidenceSubmatrix m n =
      (if T.parent m = n.succ then (1 : ℝ) else 0) - (if m = n then 1 else 0) := by rfl

/-- Reference-bus column `a₀` of the full line-bus incidence matrix, with `a₀ m = 1` if line `m`
leaves slack bus `0` and `0` otherwise. -/
def RadialTreeTopology.referenceIncidenceCol {N : ℕ} (T : RadialTreeTopology N) : Fin N → ℝ :=
  fun m ↦ if T.parent m = 0 then 1 else 0

/-- Definitional unfolding of `RadialTreeTopology.referenceIncidenceCol`. -/
theorem RadialTreeTopology.referenceIncidenceCol_def {N : ℕ} (T : RadialTreeTopology N) :
    T.referenceIncidenceCol = fun m ↦ if T.parent m = 0 then 1 else 0 := by rfl

/-- Entrywise evaluation of `RadialTreeTopology.referenceIncidenceCol`. -/
@[simp, grind =]
theorem RadialTreeTopology.referenceIncidenceCol_apply {N : ℕ} (T : RadialTreeTopology N)
    (m : Fin N) : T.referenceIncidenceCol m = if T.parent m = 0 then 1 else 0 := by rfl

/-- Full `N × (N + 1)` line-bus incidence matrix `[a₀ | A]`. -/
def RadialTreeTopology.fullIncidenceMatrix {N : ℕ} (T : RadialTreeTopology N) :
    Matrix (Fin N) (Fin (N + 1)) ℝ :=
  Matrix.of fun m j ↦
    (if T.parent m = j then (1 : ℝ) else 0) - (if m.succ = j then 1 else 0)

/-- Definitional unfolding of `RadialTreeTopology.fullIncidenceMatrix`. -/
theorem RadialTreeTopology.fullIncidenceMatrix_def {N : ℕ} (T : RadialTreeTopology N) :
    T.fullIncidenceMatrix = Matrix.of fun m j ↦
      (if T.parent m = j then (1 : ℝ) else 0) - (if m.succ = j then 1 else 0) := by rfl

/-- Entrywise evaluation of `RadialTreeTopology.fullIncidenceMatrix`. -/
@[simp, grind =]
theorem RadialTreeTopology.fullIncidenceMatrix_apply {N : ℕ} (T : RadialTreeTopology N)
    (m : Fin N) (j : Fin (N + 1)) :
    T.fullIncidenceMatrix m j =
      (if T.parent m = j then (1 : ℝ) else 0) - (if m.succ = j then 1 else 0) := by rfl

/-- Fundamental incidence--descendant matrix duality: `A * Dᵀ = -1` (so `Dᵀ = -A⁻¹`). -/
@[simp]
theorem RadialTreeTopology.incidenceSubmatrix_mul_descendantMatrix_transpose {N : ℕ}
    (T : RadialTreeTopology N) :
    T.incidenceSubmatrix * T.descendantMatrixᵀ = (-1 : Matrix (Fin N) (Fin N) ℝ) := by
  ext m k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, incidenceSubmatrix_apply,
    descendantMatrix_apply, Matrix.neg_apply, Matrix.one_apply]
  have hsum :
      (∑ n : Fin N, ((if T.parent m = n.succ then (1 : ℝ) else 0) - (if m = n then 1 else 0)) *
        (if T.IsAncestor k n then 1 else 0)) =
      (∑ n : Fin N, if T.parent m = n.succ ∧ T.IsAncestor k n then (1 : ℝ) else 0) -
        (if T.IsAncestor k m then 1 else 0) := by
    have hpt : ∀ n : Fin N,
        ((if T.parent m = n.succ then (1 : ℝ) else 0) - (if m = n then 1 else 0)) *
          (if T.IsAncestor k n then 1 else 0) =
        (if T.parent m = n.succ ∧ T.IsAncestor k n then (1 : ℝ) else 0) -
          (if m = n then if T.IsAncestor k n then (1 : ℝ) else 0 else 0) := fun n ↦ by
      by_cases h1 : T.parent m = n.succ <;> by_cases h2 : m = n <;>
        by_cases h3 : T.IsAncestor k n <;> simp [h1, h2, h3]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hsum]
  have hp_sum :
      (∑ n : Fin N, if T.parent m = n.succ ∧ T.IsAncestor k n then (1 : ℝ) else 0) =
        if ∃ p : Fin N, T.parent m = p.succ ∧ T.IsAncestor k p then 1 else 0 := by
    split_ifs with hex
    · obtain ⟨p, hp⟩ := hex
      rw [Finset.sum_eq_single p]
      · simp [hp]
      · intro n _ hne
        have hnot : ¬(T.parent m = n.succ ∧ T.IsAncestor k n) :=
          fun hn ↦ hne (Fin.succ_injective _ (hn.1.symm.trans hp.1))
        simp [hnot]
      · simp
    · push Not at hex
      exact Finset.sum_eq_zero fun n _ ↦ by
        simp [show ¬(T.parent m = n.succ ∧ T.IsAncestor k n) from fun h ↦ hex n h.1 h.2]
  simp only [hp_sum, T.isAncestor_parent_iff k m]
  by_cases hmk : m = k
  · subst hmk; simp
  · have hne' : k ≠ m := Ne.symm hmk
    simp only [hmk, ite_false, neg_zero, hne', ne_eq, not_false_eq_true, true_and]
    split_ifs <;> ring

/-- Dual incidence--descendant identity: `D * Aᵀ = -1`. -/
@[simp]
theorem RadialTreeTopology.descendantMatrix_mul_incidenceSubmatrix_transpose {N : ℕ}
    (T : RadialTreeTopology N) :
    T.descendantMatrix * T.incidenceSubmatrixᵀ = (-1 : Matrix (Fin N) (Fin N) ℝ) := by
  have h := congrArg Matrix.transpose T.incidenceSubmatrix_mul_descendantMatrix_transpose
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_neg,
    Matrix.transpose_one] at h
  exact h

/-- Commuted inverse identity: `Dᵀ * A = -1`. -/
@[simp]
theorem RadialTreeTopology.descendantMatrix_transpose_mul_incidenceSubmatrix {N : ℕ}
    (T : RadialTreeTopology N) :
    T.descendantMatrixᵀ * T.incidenceSubmatrix = (-1 : Matrix (Fin N) (Fin N) ℝ) := by
  have h1 : (-T.incidenceSubmatrix) * T.descendantMatrixᵀ = 1 := by
    rw [Matrix.neg_mul, T.incidenceSubmatrix_mul_descendantMatrix_transpose, neg_neg]
  have h2 : T.descendantMatrixᵀ * (-T.incidenceSubmatrix) = 1 := mul_eq_one_comm.mp h1
  rw [Matrix.mul_neg] at h2
  exact neg_inj.mp (by simpa using h2)

/-- Transposed commuted inverse identity: `Aᵀ * D = -1`. -/
@[simp]
theorem RadialTreeTopology.incidenceSubmatrix_transpose_mul_descendantMatrix {N : ℕ}
    (T : RadialTreeTopology N) :
    T.incidenceSubmatrixᵀ * T.descendantMatrix = (-1 : Matrix (Fin N) (Fin N) ℝ) := by
  have h := congrArg Matrix.transpose T.descendantMatrix_transpose_mul_incidenceSubmatrix
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_neg,
    Matrix.transpose_one] at h
  exact h

/-- Exact matrix inverse formula `A⁻¹ = -Dᵀ`. -/
theorem RadialTreeTopology.inv_incidenceSubmatrix_eq_neg_descendantMatrix_transpose {N : ℕ}
    (T : RadialTreeTopology N) :
    T.incidenceSubmatrix⁻¹ = -T.descendantMatrixᵀ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_neg, T.incidenceSubmatrix_mul_descendantMatrix_transpose, neg_neg]

/-- Row sum of the full incidence matrix vanishes: `A *ᵥ 1 + a₀ = 0`. -/
theorem RadialTreeTopology.incidenceSubmatrix_mulVec_one_add_reference {N : ℕ}
    (T : RadialTreeTopology N) :
    T.incidenceSubmatrix *ᵥ (fun _ ↦ 1) + T.referenceIncidenceCol = 0 := by
  ext m
  simp only [Pi.add_apply, mulVec, dotProduct, incidenceSubmatrix_apply,
    referenceIncidenceCol_apply, mul_one, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Pi.zero_apply]
  rcases Fin.eq_zero_or_eq_succ (T.parent m) with hp0 | ⟨p, hps⟩
  · have hzero : (∑ x : Fin N, if (0 : Fin (N + 1)) = x.succ then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [(Fin.succ_ne_zero x).symm]
    rw [hp0, hzero]; simp
  · have hone : (∑ x : Fin N, if p.succ = x.succ then (1 : ℝ) else 0) = 1 := by
      simp [Fin.succ_inj]
    rw [hps, hone]; simp [Fin.succ_ne_zero]

/-- Reference column recovery: `Dᵀ *ᵥ a₀ = 1` (equivalently `A⁻¹ *ᵥ a₀ = -1`). -/
@[simp]
theorem RadialTreeTopology.descendantMatrix_transpose_mulVec_reference {N : ℕ}
    (T : RadialTreeTopology N) :
    T.descendantMatrixᵀ *ᵥ T.referenceIncidenceCol = fun _ ↦ 1 := by
  have ha0 : T.referenceIncidenceCol = -(T.incidenceSubmatrix *ᵥ fun _ ↦ 1) :=
    eq_neg_of_add_eq_zero_right T.incidenceSubmatrix_mulVec_one_add_reference
  rw [ha0, mulVec_neg, mulVec_mulVec, T.descendantMatrix_transpose_mul_incidenceSubmatrix]
  ext i; simp [mulVec, dotProduct, Matrix.one_apply]

/-- Assemble full `(N + 1)`-bus vector from slack bus value `v₀` and non-reference bus vector
`v`. -/
def RadialTreeTopology.busVoltage {N : ℕ} (_T : RadialTreeTopology N)
    (v₀ : ℝ) (v : Fin N → ℝ) : Fin (N + 1) → ℝ :=
  Fin.cases v₀ v

/-- Definitional unfolding of `RadialTreeTopology.busVoltage`. -/
theorem RadialTreeTopology.busVoltage_def {N : ℕ} (T : RadialTreeTopology N)
    (v₀ : ℝ) (v : Fin N → ℝ) : T.busVoltage v₀ v = Fin.cases v₀ v := by rfl

/-- Evaluation of `RadialTreeTopology.busVoltage` at the slack bus `0`. -/
@[simp, grind =]
theorem RadialTreeTopology.busVoltage_zero {N : ℕ} (T : RadialTreeTopology N)
    (v₀ : ℝ) (v : Fin N → ℝ) : T.busVoltage v₀ v 0 = v₀ := by rfl

/-- Evaluation of `RadialTreeTopology.busVoltage` at non-reference bus `n.succ`. -/
@[simp, grind =]
theorem RadialTreeTopology.busVoltage_succ {N : ℕ} (T : RadialTreeTopology N)
    (v₀ : ℝ) (v : Fin N → ℝ) (n : Fin N) : T.busVoltage v₀ v n.succ = v n := by rfl

/-- Evaluation of `T.busVoltage v₀ v (T.parent m)` via the non-reference and slack incidence
operators: `T.busVoltage v₀ v (T.parent m) = v m + (A *ᵥ v) m + v₀ * a₀ m`. -/
theorem RadialTreeTopology.busVoltage_parent_eq {N : ℕ} (T : RadialTreeTopology N)
    (v₀ : ℝ) (v : Fin N → ℝ) (m : Fin N) :
    T.busVoltage v₀ v (T.parent m) =
      v m + (T.incidenceSubmatrix *ᵥ v) m + v₀ * T.referenceIncidenceCol m := by
  simp only [mulVec, dotProduct, incidenceSubmatrix_apply, referenceIncidenceCol_apply]
  have hs1 : (∑ x : Fin N, ((if T.parent m = x.succ then (1 : ℝ) else 0) -
      (if m = x then 1 else 0)) * v x) =
      (∑ x : Fin N, if T.parent m = x.succ then v x else 0) - v m := by
    have hpt : ∀ x : Fin N, ((if T.parent m = x.succ then (1 : ℝ) else 0) -
        (if m = x then 1 else 0)) * v x =
        (if T.parent m = x.succ then v x else 0) - (if m = x then v x else 0) := fun x ↦ by
      by_cases h2 : m = x
      · subst h2; by_cases h1 : T.parent m = m.succ <;> simp [h1]
      · by_cases h1 : T.parent m = x.succ <;> simp [h1, h2]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hs1]
  rcases Fin.eq_zero_or_eq_succ (T.parent m) with hp0 | ⟨p, hps⟩
  · have hzero : (∑ x : Fin N, if (0 : Fin (N + 1)) = x.succ then v x else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [(Fin.succ_ne_zero x).symm]
    rw [hp0, hzero]; simp
  · simp [hps, Fin.succ_inj, Fin.succ_ne_zero]

end Topology

/-! ### 2. Resistance, Reactance, and Loss Voltage Matrices (`R`, `X`, `M`) -/

section RXMMatrices

/-- Resistance sensitivity matrix `R := Dᵀ * diag(r) * D`. -/
def RadialTreeTopology.resistanceMatrix {N : ℕ} (T : RadialTreeTopology N) (r : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  T.descendantMatrixᵀ * Matrix.diagonal r * T.descendantMatrix

/-- Definitional unfolding of `RadialTreeTopology.resistanceMatrix`. -/
theorem RadialTreeTopology.resistanceMatrix_def {N : ℕ} (T : RadialTreeTopology N)
    (r : Fin N → ℝ) :
    T.resistanceMatrix r = T.descendantMatrixᵀ * Matrix.diagonal r * T.descendantMatrix := by
  rfl

/-- Reactance sensitivity matrix `X := Dᵀ * diag(x) * D`. -/
def RadialTreeTopology.reactanceMatrix {N : ℕ} (T : RadialTreeTopology N) (x : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  T.descendantMatrixᵀ * Matrix.diagonal x * T.descendantMatrix

/-- Definitional unfolding of `RadialTreeTopology.reactanceMatrix`. -/
theorem RadialTreeTopology.reactanceMatrix_def {N : ℕ} (T : RadialTreeTopology N)
    (x : Fin N → ℝ) :
    T.reactanceMatrix x = T.descendantMatrixᵀ * Matrix.diagonal x * T.descendantMatrix := by
  rfl

/-- Quadratic current voltage-drop sensitivity matrix
`M := Dᵀ * diag(r) * (1 - 2 • D) * diag(r) + Dᵀ * diag(x) * (1 - 2 • D) * diag(x)`. -/
def RadialTreeTopology.lossVoltageMatrix {N : ℕ} (T : RadialTreeTopology N)
    (r x : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  T.descendantMatrixᵀ * Matrix.diagonal r *
      (1 - (2 : ℝ) • T.descendantMatrix) * Matrix.diagonal r +
    T.descendantMatrixᵀ * Matrix.diagonal x *
      (1 - (2 : ℝ) • T.descendantMatrix) * Matrix.diagonal x

/-- Definitional unfolding of `RadialTreeTopology.lossVoltageMatrix`. -/
theorem RadialTreeTopology.lossVoltageMatrix_def {N : ℕ} (T : RadialTreeTopology N)
    (r x : Fin N → ℝ) :
    T.lossVoltageMatrix r x =
      T.descendantMatrixᵀ * Matrix.diagonal r *
          (1 - (2 : ℝ) • T.descendantMatrix) * Matrix.diagonal r +
        T.descendantMatrixᵀ * Matrix.diagonal x *
          (1 - (2 : ℝ) • T.descendantMatrix) * Matrix.diagonal x := by
  rfl

/-- Entrywise expansion of `R := Dᵀ * diag(r) * D` along shared ancestor branches. -/
theorem RadialTreeTopology.resistanceMatrix_apply {N : ℕ} (T : RadialTreeTopology N)
    (r : Fin N → ℝ) (i j : Fin N) :
    T.resistanceMatrix r i j =
      ∑ k : Fin N, T.descendantMatrix k i * r k * T.descendantMatrix k j := by
  simp only [resistanceMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hne; simp [hne]
  · simp

/-- Entrywise expansion of `X := Dᵀ * diag(x) * D` along shared ancestor branches. -/
theorem RadialTreeTopology.reactanceMatrix_apply {N : ℕ} (T : RadialTreeTopology N)
    (x : Fin N → ℝ) (i j : Fin N) :
    T.reactanceMatrix x i j =
      ∑ k : Fin N, T.descendantMatrix k i * x k * T.descendantMatrix k j := by
  exact T.resistanceMatrix_apply x i j

/-- Symmetry of the resistance sensitivity matrix `R := Dᵀ * diag(r) * D`. -/
theorem RadialTreeTopology.resistanceMatrix_symm {N : ℕ} (T : RadialTreeTopology N)
    (r : Fin N → ℝ) : (T.resistanceMatrix r).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, resistanceMatrix_apply]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Symmetry of the reactance sensitivity matrix `X := Dᵀ * diag(x) * D`. -/
theorem RadialTreeTopology.reactanceMatrix_symm {N : ℕ} (T : RadialTreeTopology N)
    (x : Fin N → ℝ) : (T.reactanceMatrix x).IsSymm := by
  exact T.resistanceMatrix_symm x

private theorem diag_one_sub_two_descendant_apply {N : ℕ} (T : RadialTreeTopology N)
    (d : Fin N → ℝ) (i j : Fin N) :
    (T.descendantMatrixᵀ * Matrix.diagonal d * (1 - (2 : ℝ) • T.descendantMatrix) *
      Matrix.diagonal d) i j =
      ∑ k : Fin N,
        T.descendantMatrix k i * d k * d j *
          ((if k = j then (1 : ℝ) else 0) - 2 * T.descendantMatrix k j) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq' Finset.univ j,
    Finset.mem_univ, ite_true]
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

private theorem diag_one_sub_two_descendant_nonpos {N : ℕ} (T : RadialTreeTopology N)
    {d : Fin N → ℝ} (hd : ∀ k, 0 ≤ d k) (i j : Fin N) :
    (T.descendantMatrixᵀ * Matrix.diagonal d * (1 - (2 : ℝ) • T.descendantMatrix) *
      Matrix.diagonal d) i j ≤ 0 := by
  rw [diag_one_sub_two_descendant_apply]
  refine Finset.sum_nonpos fun k _ ↦ ?_
  have h1 : 0 ≤ T.descendantMatrix k i * d k * d j :=
    mul_nonneg (mul_nonneg (T.descendantMatrix_nonneg k i) (hd k)) (hd j)
  have h2 : (if k = j then (1 : ℝ) else 0) - 2 * T.descendantMatrix k j ≤ 0 := by
    by_cases hkj : k = j
    · subst hkj; simp
    · simp only [hkj, ite_false, zero_sub, neg_nonpos]
      exact mul_nonneg (by norm_num) (T.descendantMatrix_nonneg k j)
  exact mul_nonpos_of_nonneg_of_nonpos h1 h2

private theorem diag_one_sub_two_descendant_mulVec {N : ℕ} (T : RadialTreeTopology N)
    (d l : Fin N → ℝ) (i : Fin N) :
    ((T.descendantMatrixᵀ * Matrix.diagonal d * (1 - (2 : ℝ) • T.descendantMatrix) *
      Matrix.diagonal d) *ᵥ l) i =
      ∑ m : Fin N, T.descendantMatrix m i *
        ((d m) ^ 2 * l m - 2 * d m * ∑ k : Fin N, T.descendantMatrix m k * (d k * l k)) := by
  simp only [mulVec, dotProduct, diag_one_sub_two_descendant_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 : ∀ j : Fin N,
      T.descendantMatrix m i * d m * d j *
        ((if m = j then (1 : ℝ) else 0) - 2 * T.descendantMatrix m j) * l j =
      (if m = j then T.descendantMatrix m i * (d m) ^ 2 * l m else 0) -
        2 * T.descendantMatrix m i * d m * (T.descendantMatrix m j * (d j * l j)) := fun j ↦ by
    split_ifs with hmj
    · subst hmj; ring
    · ring
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.mul_sum]
  ring

/-- All entries of `R := Dᵀ * diag(r) * D` are nonnegative when `0 ≤ r`. -/
theorem RadialTreeTopology.resistanceMatrix_nonneg {N : ℕ} (T : RadialTreeTopology N)
    {r : Fin N → ℝ} (hr : ∀ k, 0 ≤ r k) (i j : Fin N) :
    0 ≤ T.resistanceMatrix r i j := by
  rw [T.resistanceMatrix_apply]
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (mul_nonneg (T.descendantMatrix_nonneg k i) (hr k)) (T.descendantMatrix_nonneg k j)

/-- All entries of `X := Dᵀ * diag(x) * D` are nonnegative when `0 ≤ x`. -/
theorem RadialTreeTopology.reactanceMatrix_nonneg {N : ℕ} (T : RadialTreeTopology N)
    {x : Fin N → ℝ} (hx : ∀ k, 0 ≤ x k) (i j : Fin N) :
    0 ≤ T.reactanceMatrix x i j := by
  exact T.resistanceMatrix_nonneg hx i j

/-- All entries of `M := Dᵀ * diag(r) * (1 - 2 • D) * diag(r) +
Dᵀ * diag(x) * (1 - 2 • D) * diag(x)` are nonpositive when `0 ≤ r` and `0 ≤ x`. -/
theorem RadialTreeTopology.lossVoltageMatrix_nonpos {N : ℕ} (T : RadialTreeTopology N)
    {r x : Fin N → ℝ} (hr : ∀ k, 0 ≤ r k) (hx : ∀ k, 0 ≤ x k) (i j : Fin N) :
    T.lossVoltageMatrix r x i j ≤ 0 := by
  exact add_nonpos (diag_one_sub_two_descendant_nonpos T hr i j)
    (diag_one_sub_two_descendant_nonpos T hx i j)

/-- Explicit matrix-vector evaluation of `M *ᵥ l` along ancestor paths and descendant subtrees. -/
theorem RadialTreeTopology.lossVoltageMatrix_mulVec_apply {N : ℕ} (T : RadialTreeTopology N)
    (r x l : Fin N → ℝ) (i : Fin N) :
    (T.lossVoltageMatrix r x *ᵥ l) i =
      (∑ m : Fin N, T.descendantMatrix m i *
        ((r m) ^ 2 * l m - 2 * r m * ∑ k : Fin N, T.descendantMatrix m k * (r k * l k))) +
      (∑ m : Fin N, T.descendantMatrix m i *
        ((x m) ^ 2 * l m - 2 * x m * ∑ k : Fin N, T.descendantMatrix m k * (x k * l k))) := by
  simp only [lossVoltageMatrix, add_mulVec, Pi.add_apply, diag_one_sub_two_descendant_mulVec]

/-- Entrywise evaluation of `(D - 1) * diag(d)`: off-diagonal ancestor entries equal `d j`, and
diagonal or non-ancestor entries vanish. -/
theorem RadialTreeTopology.descendantMatrix_sub_one_mul_diagonal_apply {N : ℕ}
    (T : RadialTreeTopology N) (d : Fin N → ℝ) (i j : Fin N) :
    ((T.descendantMatrix - 1) * Matrix.diagonal d) i j =
      if i ≠ j ∧ T.IsAncestor i j then d j else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.sub_apply, descendantMatrix_apply, Matrix.one_apply, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq' Finset.univ j, Finset.mem_univ, ite_true]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ne_eq, not_false_eq_true, ite_false, sub_zero, true_and]
    split_ifs <;> ring

/-- Entrywise nonnegativity of `(D - 1) * diag(d)` when `0 ≤ d`. -/
theorem RadialTreeTopology.descendantMatrix_sub_one_mul_diagonal_nonneg {N : ℕ}
    (T : RadialTreeTopology N) {d : Fin N → ℝ} (hd : ∀ k, 0 ≤ d k) (i j : Fin N) :
    0 ≤ ((T.descendantMatrix - 1) * Matrix.diagonal d) i j := by
  rw [T.descendantMatrix_sub_one_mul_diagonal_apply]
  split_ifs
  · exact hd j
  · exact le_rfl

/-- Matrix-vector product of `R := Dᵀ * diag(r) * D` with `p`. -/
theorem RadialTreeTopology.resistanceMatrix_mulVec_apply {N : ℕ} (T : RadialTreeTopology N)
    (r p : Fin N → ℝ) (n : Fin N) :
    (T.resistanceMatrix r *ᵥ p) n =
      ∑ k ∈ Finset.univ.filter (fun k ↦ T.IsAncestor k n),
        r k * ∑ m ∈ T.descendantSet k, p m := by
  simp only [mulVec, dotProduct, resistanceMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have houter : (∑ k : Fin N, ∑ m : Fin N,
      T.descendantMatrix k n * r k * T.descendantMatrix k m * p m) =
      ∑ k : Fin N, if T.IsAncestor k n then
        ∑ m : Fin N, r k * T.descendantMatrix k m * p m else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkn : T.IsAncestor k n
    · simp [descendantMatrix_apply, hkn]
    · simp [descendantMatrix_apply, hkn]
  rw [houter, ← Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum, descendantSet, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hkm : T.IsAncestor k m <;> simp [descendantMatrix_apply, hkm]

/-- Matrix-vector product of `X := Dᵀ * diag(x) * D` with `q`. -/
theorem RadialTreeTopology.reactanceMatrix_mulVec_apply {N : ℕ} (T : RadialTreeTopology N)
    (x q : Fin N → ℝ) (n : Fin N) :
    (T.reactanceMatrix x *ᵥ q) n =
      ∑ k ∈ Finset.univ.filter (fun k ↦ T.IsAncestor k n),
        x k * ∑ m ∈ T.descendantSet k, q m := by
  exact T.resistanceMatrix_mulVec_apply x q n

end RXMMatrices

/-! ### 3. Graph-Theoretic Rooted-Tree Equivalence -/

section TreeBridge

/-- Underlying undirected graph on `Fin (N + 1)` associated with a rooted tree topology `T`. -/
def RadialTreeTopology.toSimpleGraph {N : ℕ} (T : RadialTreeTopology N) :
    SimpleGraph (Fin (N + 1)) where
  Adj u v := (∃ m : Fin N, u = T.parent m ∧ v = m.succ) ∨
    (∃ m : Fin N, v = T.parent m ∧ u = m.succ)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨m, hu1, hu2⟩ | ⟨m, hu1, hu2⟩ <;>
    · have := T.parent_le m
      have h1 : (u : ℕ) = (T.parent m : ℕ) := Fin.val_eq_of_eq hu1
      have h2 : (u : ℕ) = (m : ℕ) + 1 := Fin.val_eq_of_eq hu2
      omega⟩

/-- Adjacency characterization for `RadialTreeTopology.toSimpleGraph`. -/
@[simp, grind =]
theorem RadialTreeTopology.toSimpleGraph_adj {N : ℕ} (T : RadialTreeTopology N)
    (u v : Fin (N + 1)) :
    T.toSimpleGraph.Adj u v ↔
      (∃ m : Fin N, u = T.parent m ∧ v = m.succ) ∨
        (∃ m : Fin N, v = T.parent m ∧ u = m.succ) := by
  rfl

private theorem toSimpleGraph_parentPath {N : ℕ} (T : RadialTreeTopology N) (u : Fin (N + 1)) :
    ∃ p : T.toSimpleGraph.Walk u 0, p.IsPath ∧ ∀ x ∈ p.support, (x : ℕ) ≤ (u : ℕ) := by
  suffices ∀ (k : ℕ) (u : Fin (N + 1)), (u : ℕ) = k →
      ∃ p : T.toSimpleGraph.Walk u 0, p.IsPath ∧ ∀ x ∈ p.support, (x : ℕ) ≤ (u : ℕ) from
    this (u : ℕ) u rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro u hu
      rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨m, rfl⟩
      · refine ⟨.nil, SimpleGraph.Walk.IsPath.nil, fun x hx ↦ ?_⟩
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
        subst hx
        exact le_rfl
      · have hp_lt : (T.parent m : ℕ) < k := by
          have := T.parent_le m
          have hm_succ : (m : ℕ) + 1 = k := by simpa using hu
          omega
        obtain ⟨p₀, hp₀, hle₀⟩ := ih (T.parent m) hp_lt (T.parent m) rfl
        have hadj : T.toSimpleGraph.Adj m.succ (T.parent m) :=
          (T.toSimpleGraph_adj _ _).mpr (Or.inr ⟨m, rfl, rfl⟩)
        have hnotmem : m.succ ∉ p₀.support := fun hmem ↦ by
          have h1 := hle₀ m.succ hmem
          have h2 := T.parent_le m
          simp only [Fin.val_succ] at h1
          omega
        refine ⟨.cons hadj p₀, hp₀.cons hnotmem, fun x hx ↦ ?_⟩
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact le_rfl
        · have h1 := hle₀ x hx
          have h2 := T.parent_le m
          simp only [Fin.val_succ]
          omega

private theorem toSimpleGraph_reachable {N : ℕ} (T : RadialTreeTopology N) (u : Fin (N + 1)) :
    T.toSimpleGraph.Reachable 0 u := by
  obtain ⟨p, -, -⟩ := toSimpleGraph_parentPath T u
  exact p.reverse.reachable

private theorem toSimpleGraph_lt_neighbor_unique {N : ℕ} (T : RadialTreeTopology N)
    {m : Fin N} {u : Fin (N + 1)} (h : T.toSimpleGraph.Adj u m.succ)
    (hu : (u : ℕ) < (m.succ : ℕ)) :
    u = T.parent m := by
  rcases (T.toSimpleGraph_adj u m.succ).mp h with ⟨k, rfl, hk⟩ | ⟨k, hpk, hu_eq⟩
  · obtain rfl : m = k := Fin.succ_injective _ hk
    rfl
  · have := T.parent_le k
    have h1 : (m.succ : ℕ) = (T.parent k : ℕ) := Fin.val_eq_of_eq hpk
    have h2 : (u : ℕ) = (k : ℕ) + 1 := Fin.val_eq_of_eq hu_eq
    omega

private theorem toSimpleGraph_isAcyclic {N : ℕ} (T : RadialTreeTopology N) :
    T.toSimpleGraph.IsAcyclic := by
  intro v w hw
  have hne : w.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr w.start_mem_support⟩
  let vmax : Fin (N + 1) := w.support.toFinset.max' hne
  have hvmax : vmax ∈ w.support := List.mem_toFinset.mp (Finset.max'_mem w.support.toFinset hne)
  have hmax : ∀ x ∈ w.support, (x : ℕ) ≤ (vmax : ℕ) :=
    fun x hx ↦ Finset.le_max' w.support.toFinset x (List.mem_toFinset.mpr hx)
  have hlen : 3 ≤ w.length := hw.three_le_length
  have htail_inj : ∀ (a b : ℕ) (ha1 : 1 ≤ a) (ha2 : a < w.support.length)
      (hb1 : 1 ≤ b) (hb2 : b < w.support.length),
      w.support[a] = w.support[b] → a = b := by
    intro a b ha1 ha2 hb1 hb2 hab
    have hlen_tail : w.support.tail.length = w.support.length - 1 := List.length_tail
    have heq : w.support.tail[a - 1]'(by omega) = w.support.tail[b - 1]'(by omega) := by
      simpa [List.getElem_tail, Nat.sub_add_cancel ha1, Nat.sub_add_cancel hb1] using hab
    have hidx := (List.Nodup.getElem_inj_iff hw.support_nodup).mp heq
    omega
  obtain ⟨u, z, hu_mem, hz_mem, hu_adj, hz_adj, huz⟩ :
      ∃ u z : Fin (N + 1), u ∈ w.support ∧ z ∈ w.support ∧
        T.toSimpleGraph.Adj u vmax ∧ T.toSimpleGraph.Adj z vmax ∧ u ≠ z := by
    by_cases hv0 : v = vmax
    · let u := w.getVert 1
      let z := w.getVert (w.length - 1)
      have he1 : u = w.support[1]'(by rw [w.length_support]; omega) :=
        w.getVert_eq_support_getElem (by omega)
      have he2 : z = w.support[w.length - 1]'(by rw [w.length_support]; omega) :=
        w.getVert_eq_support_getElem (by omega)
      have hu : T.toSimpleGraph.Adj u vmax := by
        rw [← hv0]
        have h0 := (w.adj_getVert_succ (i := 0) (by omega)).symm
        rwa [w.getVert_zero] at h0
      have hz : T.toSimpleGraph.Adj z vmax := by
        rw [← hv0]
        have hstep := w.adj_getVert_succ (i := w.length - 1) (by omega)
        have hlast : w.getVert (w.length - 1 + 1) = v := by
          rw [show w.length - 1 + 1 = w.length from by omega, w.getVert_length]
        rwa [hlast] at hstep
      have hne_uz : u ≠ z := fun heq ↦ by
        have h12 := htail_inj 1 (w.length - 1) (by omega) (by rw [w.length_support]; omega)
          (by omega) (by rw [w.length_support]; omega) (he1.symm.trans (heq.trans he2))
        omega
      exact ⟨u, z, he1 ▸ List.getElem_mem _, he2 ▸ List.getElem_mem _, hu, hz, hne_uz⟩
    · obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.mp hvmax
      have hi_lt : i < w.length + 1 := w.length_support ▸ hi
      have hi0 : i ≠ 0 := fun h0 ↦ hv0 (by
        have he0 := w.getVert_eq_support_getElem (by omega : 0 ≤ w.length)
        rw [w.getVert_zero] at he0
        exact he0.trans (by simpa [h0] using hiv))
      have hil : i ≠ w.length := fun hl ↦ hv0 (by
        have hel := w.getVert_eq_support_getElem (by omega : w.length ≤ w.length)
        rw [w.getVert_length] at hel
        exact hel.trans (by simpa [hl] using hiv))
      let u := w.getVert (i - 1)
      let z := w.getVert (i + 1)
      have he1 : u = w.support[i - 1]'(by rw [w.length_support]; omega) :=
        w.getVert_eq_support_getElem (by omega)
      have he2 : z = w.support[i + 1]'(by rw [w.length_support]; omega) :=
        w.getVert_eq_support_getElem (by omega)
      have hv_eq : w.getVert i = vmax :=
        (w.getVert_eq_support_getElem (by omega : i ≤ w.length)).trans hiv
      have hu : T.toSimpleGraph.Adj u vmax := by
        have hstep := w.adj_getVert_succ (i := i - 1) (by omega)
        rwa [show i - 1 + 1 = i from by omega, hv_eq] at hstep
      have hz : T.toSimpleGraph.Adj z vmax := by
        have hstep := w.adj_getVert_succ (i := i) (by omega)
        rw [hv_eq] at hstep
        exact hstep.symm
      have hne_uz : u ≠ z := fun heq ↦ by
        by_cases hi1 : i = 1
        · subst hi1
          have hu_last : u = w.support[w.length]'(by rw [w.length_support]; omega) := by
            have hel := w.getVert_eq_support_getElem (by omega : w.length ≤ w.length)
            rw [← hel]; simp [u]
          have hlen2 := htail_inj w.length 2 (by omega) (by rw [w.length_support]; omega)
            (by omega) (by rw [w.length_support]; omega) (hu_last.symm.trans (heq.trans he2))
          omega
        · have h12 := htail_inj (i - 1) (i + 1) (by omega) (by rw [w.length_support]; omega)
            (by omega) (by rw [w.length_support]; omega) (he1.symm.trans (heq.trans he2))
          omega
      exact ⟨u, z, he1 ▸ List.getElem_mem _, he2 ▸ List.getElem_mem _, hu, hz, hne_uz⟩
  rcases Fin.eq_zero_or_eq_succ vmax with hvmax0 | ⟨m, hm_eq⟩
  · have hu_le : (u : ℕ) ≤ 0 := by simpa [hvmax0] using hmax u hu_mem
    have hu0 : u = 0 := Fin.ext (Nat.eq_zero_of_le_zero hu_le)
    exact False.elim (hu_adj.ne (hu0.trans hvmax0.symm))
  · rw [hm_eq] at hu_adj hz_adj
    have hu_lt : (u : ℕ) < (m.succ : ℕ) :=
      lt_of_le_of_ne (hm_eq ▸ hmax u hu_mem) (Fin.val_ne_of_ne hu_adj.ne)
    have hz_lt : (z : ℕ) < (m.succ : ℕ) :=
      lt_of_le_of_ne (hm_eq ▸ hmax z hz_mem) (Fin.val_ne_of_ne hz_adj.ne)
    exact huz ((toSimpleGraph_lt_neighbor_unique T hu_adj hu_lt).trans
      (toSimpleGraph_lt_neighbor_unique T hz_adj hz_lt).symm)

/-- Every `RadialTreeTopology N` induces a genuine `SimpleGraph.IsTree` on `Fin (N + 1)`. -/
theorem RadialTreeTopology.isTree_toSimpleGraph {N : ℕ} (T : RadialTreeTopology N) :
    T.toSimpleGraph.IsTree := by
  exact ⟨SimpleGraph.Connected.mk
    (fun u v ↦ (toSimpleGraph_reachable T u).symm.trans (toSimpleGraph_reachable T v)),
    toSimpleGraph_isAcyclic T⟩

/-- Exact equivalence between `T.IsAncestor n m` and
`SimpleGraph.IsTree.IsAncestor 0 n.succ m.succ` on the induced `SimpleGraph.IsTree`. -/
theorem RadialTreeTopology.isAncestor_toSimpleGraph_iff {N : ℕ} (T : RadialTreeTopology N)
    (n m : Fin N) :
    T.isTree_toSimpleGraph.IsAncestor 0 n.succ m.succ ↔ T.IsAncestor n m := by
  have htree := T.isTree_toSimpleGraph
  suffices ∀ (k : ℕ) (m : Fin N), (m : ℕ) = k →
      (htree.IsAncestor 0 n.succ m.succ ↔ T.IsAncestor n m) from this (m : ℕ) m rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro m hm
      have hm_ne : m.succ ≠ (0 : Fin (N + 1)) := Fin.succ_ne_zero m
      have hp_eq : htree.treeParent 0 m.succ = T.parent m := by
        obtain ⟨p₀, hp₀, hle₀⟩ := toSimpleGraph_parentPath T (T.parent m)
        have hadj : T.toSimpleGraph.Adj m.succ (T.parent m) :=
          (T.toSimpleGraph_adj _ _).mpr (Or.inr ⟨m, rfl, rfl⟩)
        have hnotmem : m.succ ∉ p₀.support := fun hmem ↦ by
          have h1 := hle₀ m.succ hmem
          have h2 := T.parent_le m
          simp only [Fin.val_succ] at h1
          omega
        have hpath : ((SimpleGraph.Walk.cons hadj p₀).reverse).IsPath :=
          (hp₀.cons hnotmem).reverse
        have huniq := htree.uniquePath_eq_of_isPath hpath
        have hmem_sup : T.parent m ∈ (htree.uniquePath 0 m.succ).support := by
          rw [← huniq, SimpleGraph.Walk.support_reverse, SimpleGraph.Walk.support_cons,
            List.mem_reverse, List.mem_cons]
          exact Or.inr p₀.start_mem_support
        have hanc : htree.IsAncestor 0 (T.parent m) m.succ :=
          (htree.isAncestor_def 0 (T.parent m) m.succ).mpr hmem_sup
        have hchild : htree.IsChild 0 (T.parent m) m.succ :=
          (htree.isChild_def 0 (T.parent m) m.succ).mpr ⟨hadj.symm, hanc⟩
        exact (htree.treeParent_eq_iff hm_ne).mpr hchild
      rw [htree.isAncestor_iff_eq_or_isAncestor_treeParent hm_ne, hp_eq,
        Fin.succ_inj, T.isAncestor_iff n m]
      refine or_congr_right ?_
      rcases Fin.eq_zero_or_eq_succ (T.parent m) with hp0 | ⟨p, hps⟩
      · simp only [hp0, htree.isAncestor_root_iff, Fin.succ_ne_zero, false_iff, not_exists,
          not_and]
        intro p hp'
        exact False.elim (Fin.succ_ne_zero p hp'.symm)
      · have hpk : (p : ℕ) < k := by
          have := T.parent_le m
          have : (T.parent m : ℕ) = (p : ℕ) + 1 := Fin.val_eq_of_eq hps
          omega
        rw [hps]
        constructor
        · intro hrec
          exact ⟨p, rfl, (ih (p : ℕ) hpk p rfl).mp hrec⟩
        · rintro ⟨p', hp', hrec⟩
          have hqp : p' = p := Fin.succ_injective _ hp'.symm
          subst p'
          exact (ih (p : ℕ) hpk p rfl).mpr hrec

end TreeBridge

end Optimization
