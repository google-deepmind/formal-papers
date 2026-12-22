module

public import PaperLib.Combinatorics.LabeledTree.RootedForest

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card

/-!
# Hooks, Depth, and Mahonian Statistics on Rooted Forests

This module develops the directed parent-child and ancestor-descendant structure on a rooted forest
`(F, roots)` (`SimpleGraph.IsRootedForest`), defines vertex hooks `hF.hook u`, hook lengths
`hF.hookLength u`, and total forest depth `hF.depth`, proves the recursive child decomposition of
hooks and the equivalence between non-root hook sums, `∑ u, (h(u) - 1)`, and root-distance sums,
and develops the Björner–Wachs left/right hook lengths and major/comajor indices alongside the
Mallows–Riordan inversion/coinversion indices on finite linearly ordered vertex types.

All results are proved under standard Lean axioms.

## Main declarations

* `SimpleGraph.IsRootedForest.IsChild`, `SimpleGraph.IsRootedForest.isChild_def`,
  `SimpleGraph.IsRootedForest.isChild_iff`,
  `SimpleGraph.IsRootedForest.isChild_iff_adj_and_dist_lt`:
  directed parent-to-child relation away from `roots`.
* `SimpleGraph.IsRootedForest.IsAncestor`, `SimpleGraph.IsRootedForest.isAncestor_def`,
  `SimpleGraph.IsRootedForest.isAncestor_iff`,
  `SimpleGraph.IsRootedForest.dist_iterate_forestParent`,
  `SimpleGraph.IsRootedForest.isAncestor_iff_eq_or_exists_isChild`,
  `SimpleGraph.IsRootedForest.IsChild.isAncestor_unique`:
  iterated-parent ancestor partial order and unique-child step along paths from roots.
* `SimpleGraph.IsRootedForest.children`, `SimpleGraph.IsRootedForest.hook`,
  `SimpleGraph.IsRootedForest.ancestors`, `SimpleGraph.IsRootedForest.hookLength`,
  `SimpleGraph.IsRootedForest.depth`,
  `SimpleGraph.IsRootedForest.hookLength_eq_one_add_sum_children`,
  `SimpleGraph.IsRootedForest.depth_eq_sum_hookLength_sub_one`,
  `SimpleGraph.IsRootedForest.depth_eq_sum_dist_rootOf`,
  `SimpleGraph.IsRootedForest.hookLength_optionTree_some`:
  finite child sets, hooks, ancestor sets, hook lengths, total depth, and `Option`-tree
  compatibility.
* `SimpleGraph.IsRootedForest.leftHookLength`, `SimpleGraph.IsRootedForest.rightHookLength`,
  `SimpleGraph.IsRootedForest.maj`, `SimpleGraph.IsRootedForest.comaj`,
  `SimpleGraph.IsRootedForest.vertexInv`, `SimpleGraph.IsRootedForest.vertexCoinv`,
  `SimpleGraph.IsRootedForest.inv`, `SimpleGraph.IsRootedForest.coinv`,
  `SimpleGraph.IsRootedForest.maj_add_comaj_eq_depth`,
  `SimpleGraph.IsRootedForest.inv_add_coinv_eq_depth`:
  left/right hook lengths and Mahonian statistics on linearly ordered rooted forests, together with
  root-preserving graph-isomorphism and order-isomorphism invariance and a concrete `Fin 3` witness
  separating `maj` from `inv` pointwise.

## References

* John Irving, Amarpreet Rattan, *$k$-Factorizations of the full cycle and generalized Mahonian
  statistics on $k$-forests*, arXiv:2110.13906 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Directed Children and Ancestors in a Rooted Forest -/

section Ancestors

variable {V : Type*} {F : SimpleGraph V} {roots : Set V}

/-- Vertex `v` is a child of `u` in the rooted forest `(F, roots)` if `v ∉ roots` and
`hF.forestParent v = u`. -/
def IsRootedForest.IsChild (hF : F.IsRootedForest roots) (u v : V) : Prop :=
  v ∉ roots ∧ hF.forestParent v = u

/-- Definitional unfolding of `SimpleGraph.IsRootedForest.IsChild`. -/
theorem IsRootedForest.isChild_def (hF : F.IsRootedForest roots) (u v : V) :
    hF.IsChild u v = (v ∉ roots ∧ hF.forestParent v = u) := by
  rfl

/-- Characterization of `SimpleGraph.IsRootedForest.IsChild`. -/
@[simp, grind =]
theorem IsRootedForest.isChild_iff (hF : F.IsRootedForest roots) (u v : V) :
    hF.IsChild u v ↔ v ∉ roots ∧ hF.forestParent v = u := by
  rfl

/-- A child does not belong to `roots`. -/
theorem IsRootedForest.IsChild.notMem_roots {hF : F.IsRootedForest roots} {u v : V}
    (h : hF.IsChild u v) : v ∉ roots :=
  h.1

/-- The forest parent of a child `v` of `u` is `u`. -/
theorem IsRootedForest.IsChild.forestParent_eq {hF : F.IsRootedForest roots} {u v : V}
    (h : hF.IsChild u v) : hF.forestParent v = u :=
  h.2

/-- If `v` is a child of `u`, then `u` and `v` are adjacent in `F`. -/
theorem IsRootedForest.IsChild.adj {hF : F.IsRootedForest roots} {u v : V}
    (h : hF.IsChild u v) : F.Adj u v :=
  (h.2 ▸ hF.adj_forestParent_of_notMem_roots h.1).symm

/-- A child is distinct from its parent. -/
theorem IsRootedForest.IsChild.ne {hF : F.IsRootedForest roots} {u v : V}
    (h : hF.IsChild u v) : u ≠ v :=
  h.adj.ne

/-- Parent and child share the same component root. -/
theorem IsRootedForest.IsChild.rootOf_eq {hF : F.IsRootedForest roots} {u v : V}
    (h : hF.IsChild u v) : hF.rootOf v = hF.rootOf u :=
  hF.rootOf_eq_of_adj h.adj.symm

/-- Moving from `u` to a child `v` increases distance from the component root by `1`. -/
theorem IsRootedForest.IsChild.dist_eq {hF : F.IsRootedForest roots} {u v : V}
    (h : hF.IsChild u v) : F.dist v (hF.rootOf u) = F.dist u (hF.rootOf u) + 1 := by
  have hd := hF.dist_forestParent_add_one h.1
  rw [h.2, h.rootOf_eq] at hd
  exact hd.symm

/-- Adjacency-and-distance characterization of `SimpleGraph.IsRootedForest.IsChild`. -/
theorem IsRootedForest.isChild_iff_adj_and_dist_lt (hF : F.IsRootedForest roots) (u v : V) :
    hF.IsChild u v ↔ F.Adj u v ∧ F.dist u (hF.rootOf u) < F.dist v (hF.rootOf u) := by
  constructor
  · intro h
    exact ⟨h.adj, by rw [h.dist_eq]; omega⟩
  · rintro ⟨hadj, hlt⟩
    have hroot : hF.rootOf v = hF.rootOf u := hF.rootOf_eq_of_adj hadj.symm
    have hv_not : v ∉ roots := fun hr ↦ by
      have hv_eq := hF.rootOf_eq_of_mem_roots hr
      rw [← hroot, hv_eq, dist_self] at hlt
      omega
    have hv_ne : v ≠ hF.rootOf v := fun heq ↦ hv_not (heq ▸ hF.rootOf_mem_roots v)
    refine ⟨hv_not, (hF.forestParent_eq_iff v u).mpr (Or.inr ⟨hv_ne, hadj.symm, ?_⟩)⟩
    rwa [hroot]

/-- Vertex `u` is an ancestor of `v` in `(F, roots)` if iterating `hF.forestParent` from `v`
reaches `u`. -/
def IsRootedForest.IsAncestor (hF : F.IsRootedForest roots) (u v : V) : Prop :=
  ∃ k : ℕ, (hF.forestParent)^[k] v = u

/-- Definitional unfolding of `SimpleGraph.IsRootedForest.IsAncestor`. -/
theorem IsRootedForest.isAncestor_def (hF : F.IsRootedForest roots) (u v : V) :
    hF.IsAncestor u v = ∃ k : ℕ, (hF.forestParent)^[k] v = u := by
  rfl

/-- Characterization of `SimpleGraph.IsRootedForest.IsAncestor`. -/
theorem IsRootedForest.isAncestor_iff (hF : F.IsRootedForest roots) (u v : V) :
    hF.IsAncestor u v ↔ ∃ k : ℕ, (hF.forestParent)^[k] v = u := by
  rfl

/-- Every vertex is an ancestor of itself. -/
@[simp]
theorem IsRootedForest.isAncestor_refl (hF : F.IsRootedForest roots) (u : V) :
    hF.IsAncestor u u :=
  ⟨0, rfl⟩

/-- Transitivity of `SimpleGraph.IsRootedForest.IsAncestor`. -/
theorem IsRootedForest.IsAncestor.trans {hF : F.IsRootedForest roots} {u v w : V}
    (huv : hF.IsAncestor u v) (hvw : hF.IsAncestor v w) : hF.IsAncestor u w := by
  rcases huv with ⟨k₁, rfl⟩
  rcases hvw with ⟨k₂, rfl⟩
  exact ⟨k₁ + k₂, Function.iterate_add_apply hF.forestParent k₁ k₂ w⟩

/-- A parent is an ancestor of any of its children. -/
theorem IsRootedForest.IsChild.isAncestor {hF : F.IsRootedForest roots} {u v : V}
    (h : hF.IsChild u v) : hF.IsAncestor u v :=
  ⟨1, h.2⟩

private theorem rootOf_forestParent (hF : F.IsRootedForest roots) (v : V) :
    hF.rootOf (hF.forestParent v) = hF.rootOf v := by
  by_cases hv : v ∈ roots
  · rw [hF.forestParent_of_mem_roots hv]
  · exact hF.rootOf_eq_of_adj (hF.adj_forestParent_of_notMem_roots hv).symm

private theorem rootOf_iterate_forestParent (hF : F.IsRootedForest roots) (k : ℕ) (v : V) :
    hF.rootOf ((hF.forestParent)^[k] v) = hF.rootOf v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', rootOf_forestParent, ih]

/-- Iterating `hF.forestParent` `m ≤ F.dist w (hF.rootOf w)` times decreases distance to
`hF.rootOf w` by `m`. -/
theorem IsRootedForest.dist_iterate_forestParent (hF : F.IsRootedForest roots) (w : V) {m : ℕ}
    (hm : m ≤ F.dist w (hF.rootOf w)) :
    F.dist ((hF.forestParent)^[m] w) (hF.rootOf w) + m = F.dist w (hF.rootOf w) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih (Nat.le_of_succ_le hm)
    have hx_root : hF.rootOf ((hF.forestParent)^[m] w) = hF.rootOf w :=
      rootOf_iterate_forestParent hF m w
    have hx_not : (hF.forestParent)^[m] w ∉ roots := fun hr ↦ by
      have hx0 : F.dist ((hF.forestParent)^[m] w) (hF.rootOf w) = 0 := by
        rw [← hx_root, hF.rootOf_eq_of_mem_roots hr, dist_self]
      omega
    have hstep := hF.dist_forestParent_add_one hx_not
    rw [hx_root] at hstep
    rw [Function.iterate_succ_apply']
    omega

/-- Iterating `hF.forestParent` at least `F.dist w (hF.rootOf w)` times reaches `hF.rootOf w`. -/
theorem IsRootedForest.iterate_forestParent_eq_rootOf (hF : F.IsRootedForest roots) (w : V)
    {m : ℕ} (hm : F.dist w (hF.rootOf w) ≤ m) :
    (hF.forestParent)^[m] w = hF.rootOf w := by
  let d := F.dist w (hF.rootOf w)
  have hd_eq : (hF.forestParent)^[d] w = hF.rootOf w := by
    have hdist0 : F.dist ((hF.forestParent)^[d] w) (hF.rootOf w) = 0 := by
      have h := hF.dist_iterate_forestParent w (le_refl d)
      omega
    have hreach : F.Reachable ((hF.forestParent)^[d] w) (hF.rootOf w) := by
      rw [← rootOf_iterate_forestParent hF d w]
      exact hF.reachable_rootOf _
    exact hreach.dist_eq_zero_iff.mp hdist0
  have hsplit : m = (m - d) + d := (Nat.sub_add_cancel hm).symm
  rw [hsplit, Function.iterate_add_apply, hd_eq]
  exact Function.iterate_fixed (hF.forestParent_of_mem_roots (hF.rootOf_mem_roots w)) (m - d)

/-- Every component root `hF.rootOf v` is an ancestor of `v`. -/
theorem IsRootedForest.isAncestor_rootOf (hF : F.IsRootedForest roots) (v : V) :
    hF.IsAncestor (hF.rootOf v) v :=
  ⟨F.dist v (hF.rootOf v), hF.iterate_forestParent_eq_rootOf v le_rfl⟩

/-- Ancestor and descendant share the same component root. -/
theorem IsRootedForest.IsAncestor.rootOf_eq {hF : F.IsRootedForest roots} {u v : V}
    (h : hF.IsAncestor u v) : hF.rootOf u = hF.rootOf v := by
  rcases h with ⟨k, rfl⟩
  exact rootOf_iterate_forestParent hF k v

/-- Canonical iterate witness for `IsAncestor`: if `u` is an ancestor of `w`, then iterating
`hF.forestParent` exactly `F.dist w (hF.rootOf w) - F.dist u (hF.rootOf w)` times on `w` gives `u`,
and `F.dist u (hF.rootOf w) ≤ F.dist w (hF.rootOf w)`. -/
theorem IsRootedForest.IsAncestor.iterate_dist_sub {hF : F.IsRootedForest roots} {u w : V}
    (h : hF.IsAncestor u w) :
    F.dist u (hF.rootOf w) ≤ F.dist w (hF.rootOf w) ∧
      (hF.forestParent)^[F.dist w (hF.rootOf w) - F.dist u (hF.rootOf w)] w = u := by
  rcases h with ⟨k, rfl⟩
  rcases le_or_gt k (F.dist w (hF.rootOf w)) with hle | hgt
  · have hd := hF.dist_iterate_forestParent w hle
    refine ⟨by omega, ?_⟩
    have hk : F.dist w (hF.rootOf w) - F.dist ((hF.forestParent)^[k] w) (hF.rootOf w) = k := by
      omega
    rw [hk]
  · have heq := hF.iterate_forestParent_eq_rootOf w (le_of_lt hgt)
    rw [heq, dist_self, Nat.sub_zero]
    exact ⟨Nat.zero_le _, hF.iterate_forestParent_eq_rootOf w le_rfl⟩

/-- Distance to the component root is monotone along `IsAncestor`. -/
theorem IsRootedForest.IsAncestor.dist_le {hF : F.IsRootedForest roots} {u w : V}
    (h : hF.IsAncestor u w) : F.dist u (hF.rootOf u) ≤ F.dist w (hF.rootOf w) := by
  rw [h.rootOf_eq]
  exact h.iterate_dist_sub.1

/-- Antisymmetry of `SimpleGraph.IsRootedForest.IsAncestor`. -/
theorem IsRootedForest.IsAncestor.antisymm {hF : F.IsRootedForest roots} {u v : V}
    (huv : hF.IsAncestor u v) (hvu : hF.IsAncestor v u) : u = v := by
  have h1 := huv.iterate_dist_sub
  have h2 := hvu.dist_le
  rw [huv.rootOf_eq] at h2
  have hsub : F.dist v (hF.rootOf v) - F.dist u (hF.rootOf v) = 0 := by
    have := h1.1
    omega
  simpa [hsub] using h1.2.symm

/-- A root `r ∈ roots` is an ancestor of `v` if and only if `hF.rootOf v = r`. -/
theorem IsRootedForest.isAncestor_of_mem_roots_iff (hF : F.IsRootedForest roots) {r : V}
    (hr : r ∈ roots) (v : V) : hF.IsAncestor r v ↔ hF.rootOf v = r := by
  constructor
  · intro h
    rw [← h.rootOf_eq, hF.rootOf_eq_of_mem_roots hr]
  · rintro rfl
    exact hF.isAncestor_rootOf v

/-- Only `r` itself is an ancestor of a root `r ∈ roots`. -/
theorem IsRootedForest.isAncestor_mem_roots_right_iff (hF : F.IsRootedForest roots) (u : V)
    {r : V} (hr : r ∈ roots) : hF.IsAncestor u r ↔ u = r := by
  constructor
  · rintro ⟨k, rfl⟩
    exact Function.iterate_fixed (hF.forestParent_of_mem_roots hr) k
  · rintro rfl
    exact hF.isAncestor_refl u

/-- Step decomposition of `IsAncestor`: `u` is an ancestor of `w` iff either `u = w` or some child
`v` of `u` is an ancestor of `w`. -/
theorem IsRootedForest.isAncestor_iff_eq_or_exists_isChild (hF : F.IsRootedForest roots)
    (u w : V) : hF.IsAncestor u w ↔ u = w ∨ ∃ v : V, hF.IsChild u v ∧ hF.IsAncestor v w := by
  constructor
  · intro h
    by_cases huw : u = w
    · exact Or.inl huw
    · right
      obtain ⟨hd_le, hit⟩ := h.iterate_dist_sub
      have hd_lt : F.dist u (hF.rootOf w) < F.dist w (hF.rootOf w) := by
        rcases eq_or_lt_of_le hd_le with heq | hlt
        · exfalso
          have h0 : F.dist w (hF.rootOf w) - F.dist u (hF.rootOf w) = 0 := by omega
          rw [h0] at hit
          exact huw hit.symm
        · exact hlt
      let m := F.dist w (hF.rootOf w) - F.dist u (hF.rootOf w) - 1
      have hm1 : m + 1 = F.dist w (hF.rootOf w) - F.dist u (hF.rootOf w) := by omega
      have hpar : hF.forestParent ((hF.forestParent)^[m] w) = u := by
        rw [← Function.iterate_succ_apply' hF.forestParent m w]
        change (hF.forestParent)^[m + 1] w = u
        rwa [hm1]
      have hv_dist := hF.dist_iterate_forestParent w (show m ≤ F.dist w (hF.rootOf w) by omega)
      have hv_root := rootOf_iterate_forestParent hF m w
      have hv_not : (hF.forestParent)^[m] w ∉ roots := fun hr ↦ by
        have hv0 : F.dist ((hF.forestParent)^[m] w) (hF.rootOf w) = 0 := by
          rw [← hv_root, hF.rootOf_eq_of_mem_roots hr, dist_self]
        have hm_def : m = F.dist w (hF.rootOf w) - F.dist u (hF.rootOf w) - 1 := rfl
        omega
      exact ⟨(hF.forestParent)^[m] w, ⟨hv_not, hpar⟩, ⟨m, rfl⟩⟩
  · rintro (rfl | ⟨v, huv, hvw⟩)
    · exact hF.isAncestor_refl u
    · exact huv.isAncestor.trans hvw

/-- At most one child of `u` can be an ancestor of a given vertex `w`. -/
theorem IsRootedForest.IsChild.isAncestor_unique {hF : F.IsRootedForest roots} {u v₁ v₂ w : V}
    (hv₁ : hF.IsChild u v₁) (hv₂ : hF.IsChild u v₂)
    (hw₁ : hF.IsAncestor v₁ w) (hw₂ : hF.IsAncestor v₂ w) : v₁ = v₂ := by
  have hr₁ : hF.rootOf u = hF.rootOf w := hv₁.rootOf_eq.symm.trans hw₁.rootOf_eq
  have hd₁ : F.dist v₁ (hF.rootOf w) = F.dist u (hF.rootOf w) + 1 := by
    rw [← hr₁]; exact hv₁.dist_eq
  have hd₂ : F.dist v₂ (hF.rootOf w) = F.dist u (hF.rootOf w) + 1 := by
    rw [← hr₁]; exact hv₂.dist_eq
  have hit₁ := hw₁.iterate_dist_sub.2
  have hit₂ := hw₂.iterate_dist_sub.2
  rw [hd₁] at hit₁
  rw [hd₂, hit₁] at hit₂
  exact hit₂

end Ancestors

/-! ### 2. Finite Hooks, Hook Lengths, and Total Depth -/

section FiniteHooks

variable {V : Type*} [Fintype V] {F : SimpleGraph V} {roots : Set V}

/-- The finite set of children of `u` in `(F, roots)`. -/
noncomputable def IsRootedForest.children (hF : F.IsRootedForest roots) (u : V) : Finset V := by
  classical
  exact Finset.univ.filter (hF.IsChild u)

/-- Membership in `hF.children u`. -/
@[simp, grind =]
theorem IsRootedForest.mem_children (hF : F.IsRootedForest roots) (u v : V) :
    v ∈ hF.children u ↔ hF.IsChild u v := by
  classical
  simp [IsRootedForest.children]

/-- The hook (subtree vertex set) at `u` in `(F, roots)`. -/
noncomputable def IsRootedForest.hook (hF : F.IsRootedForest roots) (u : V) : Finset V := by
  classical
  exact Finset.univ.filter (hF.IsAncestor u)

/-- Membership in `hF.hook u`. -/
@[simp, grind =]
theorem IsRootedForest.mem_hook (hF : F.IsRootedForest roots) (u v : V) :
    v ∈ hF.hook u ↔ hF.IsAncestor u v := by
  classical
  simp [IsRootedForest.hook]

/-- The finite set of ancestors of `w` in `(F, roots)`. -/
noncomputable def IsRootedForest.ancestors (hF : F.IsRootedForest roots) (w : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun u : V ↦ hF.IsAncestor u w)

/-- Membership in `hF.ancestors w`. -/
@[simp, grind =]
theorem IsRootedForest.mem_ancestors (hF : F.IsRootedForest roots) (w u : V) :
    u ∈ hF.ancestors w ↔ hF.IsAncestor u w := by
  classical
  simp [IsRootedForest.ancestors]

/-- Every vertex belongs to its own hook. -/
theorem IsRootedForest.self_mem_hook (hF : F.IsRootedForest roots) (u : V) :
    u ∈ hF.hook u := by
  rw [mem_hook]
  exact hF.isAncestor_refl u

/-- Distinct children of `u` have disjoint hooks. -/
theorem IsRootedForest.disjoint_hook_of_mem_children (hF : F.IsRootedForest roots) {u v₁ v₂ : V}
    (hv₁ : v₁ ∈ hF.children u) (hv₂ : v₂ ∈ hF.children u) (hne : v₁ ≠ v₂) :
    Disjoint (hF.hook v₁) (hF.hook v₂) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  exact hne (((hF.mem_children u v₁).mp hv₁).isAncestor_unique
    ((hF.mem_children u v₂).mp hv₂) ((hF.mem_hook v₁ w).mp hw₁) ((hF.mem_hook v₂ w).mp hw₂))

/-- Decomposition of `hF.hook u` into `u` and the hooks of its children. -/
theorem IsRootedForest.hook_eq_insert_biUnion_children [DecidableEq V]
    (hF : F.IsRootedForest roots) (u : V) :
    hF.hook u = insert u ((hF.children u).biUnion hF.hook) := by
  ext w
  simp only [Finset.mem_insert, Finset.mem_biUnion, mem_hook, mem_children,
    hF.isAncestor_iff_eq_or_exists_isChild u w, eq_comm (a := u) (b := w)]

/-- Vertex `u` does not belong to the hook of any of its children. -/
theorem IsRootedForest.notMem_biUnion_children_hook [DecidableEq V]
    (hF : F.IsRootedForest roots) (u : V) :
    u ∉ (hF.children u).biUnion hF.hook := by
  rw [Finset.mem_biUnion]
  rintro ⟨v, hv, hu⟩
  have hchild : hF.IsChild u v := (hF.mem_children u v).mp hv
  have hanc : hF.IsAncestor v u := (hF.mem_hook v u).mp hu
  exact hchild.ne (hchild.isAncestor.antisymm hanc)

/-- The hook length `|H_F(u)|` at vertex `u` in `(F, roots)`. -/
noncomputable def IsRootedForest.hookLength (hF : F.IsRootedForest roots) (u : V) : ℕ :=
  (hF.hook u).card

/-- Definitional unfolding of `SimpleGraph.IsRootedForest.hookLength`. -/
theorem IsRootedForest.hookLength_def (hF : F.IsRootedForest roots) (u : V) :
    hF.hookLength u = (hF.hook u).card := by
  rfl

/-- Every hook length in a rooted forest is strictly positive. -/
theorem IsRootedForest.hookLength_pos (hF : F.IsRootedForest roots) (u : V) :
    0 < hF.hookLength u :=
  Finset.card_pos.mpr ⟨u, hF.self_mem_hook u⟩

/-- Every hook length in a rooted forest is at least `1`. -/
theorem IsRootedForest.one_le_hookLength (hF : F.IsRootedForest roots) (u : V) :
    1 ≤ hF.hookLength u :=
  hF.hookLength_pos u

/-- Recursive child formula for `hF.hookLength u`. -/
theorem IsRootedForest.hookLength_eq_one_add_sum_children (hF : F.IsRootedForest roots) (u : V) :
    hF.hookLength u = 1 + ∑ v ∈ hF.children u, hF.hookLength v := by
  classical
  rw [hookLength_def, hF.hook_eq_insert_biUnion_children u,
    Finset.card_insert_of_notMem (hF.notMem_biUnion_children_hook u),
    Finset.card_biUnion (fun v₁ hv₁ v₂ hv₂ hne ↦
      hF.disjoint_hook_of_mem_children hv₁ hv₂ hne), add_comm]
  rfl

/-- For a tree `T` rooted at `{r}`, the hook at `r` is `Finset.univ` and has length
`Fintype.card V`. -/
theorem IsTree.hookLength_singleton_root {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    (hT.isRootedForest_singleton r).hookLength r = Fintype.card V := by
  let hF := hT.isRootedForest_singleton r
  have huniv : hF.hook r = Finset.univ := by
    ext v
    simp only [IsRootedForest.mem_hook, Finset.mem_univ, iff_true]
    have hmem : hF.rootOf v ∈ ({r} : Set V) := hF.rootOf_mem_roots v
    rw [Set.mem_singleton_iff] at hmem
    exact (hF.isAncestor_of_mem_roots_iff (Set.mem_singleton r) v).mpr hmem
  rw [IsRootedForest.hookLength_def, huniv, Finset.card_univ]

private theorem forestParent_singleton_eq_rootParent {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (r : W) :
    (hT.isRootedForest_singleton r).forestParent = hT.rootParent r := by
  let hFT := hT.isRootedForest_singleton r
  funext x
  have hrx : hFT.rootOf x = r := Set.mem_singleton_iff.mp (hFT.rootOf_mem_roots x)
  apply (hFT.forestParent_eq_iff x (hT.rootParent r x)).mpr
  rw [hrx]
  exact (hT.rootParent_eq_iff r x (hT.rootParent r x)).mp rfl

/-- Compatibility of `hookLength` with adjoining the virtual root `none` in
`optionTreeOfForest F roots`. -/
theorem IsRootedForest.hookLength_optionTree_some (hF : F.IsRootedForest roots) (u : V) :
    ((isTree_optionTreeOfForest hF).isRootedForest_singleton none).hookLength (some u) =
      hF.hookLength u := by
  classical
  let T := optionTreeOfForest F roots
  let hT := isTree_optionTreeOfForest hF
  let hFT := hT.isRootedForest_singleton (none : Option V)
  let p : Option V → Option V := fun x ↦ match x with
    | none => none
    | some v => if v ∈ roots then none else some (hF.forestParent v)
  have hp_none : p none = none := rfl
  have hp_iter : ∀ x : Option V, ∃ k, p^[k] x = none := by
    rintro (_ | v)
    · exact ⟨0, rfl⟩
    · let d := F.dist v (hF.rootOf v)
      have hstep : ∀ j ≤ d, p^[j] (some v) = some ((hF.forestParent)^[j] v) := by
        intro j hj
        induction j with
        | zero => rfl
        | succ j ihj =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            ihj (Nat.le_of_succ_le hj)]
          have hj_dist := hF.dist_iterate_forestParent v (Nat.le_of_succ_le hj)
          have hj_root := rootOf_iterate_forestParent hF j v
          have hj_not : (hF.forestParent)^[j] v ∉ roots := fun hr ↦ by
            have h0 : F.dist ((hF.forestParent)^[j] v) (hF.rootOf v) = 0 := by
              rw [← hj_root, hF.rootOf_eq_of_mem_roots hr, dist_self]
            omega
          simp [p, hj_not]
      refine ⟨d + 1, ?_⟩
      rw [Function.iterate_succ_apply', hstep d le_rfl,
        hF.iterate_forestParent_eq_rootOf v le_rfl]
      simp [p, hF.rootOf_mem_roots v]
  have hgraph_eq : graphOfParentMap p = T := by
    dsimp only [T]
    ext a b
    rw [graphOfParentMap_adj]
    cases a with
    | none =>
      cases b with
      | none => simp
      | some r => simp [p]
    | some x =>
      cases b with
      | none => simp [p]
      | some y =>
        simp only [optionTreeOfForest_adj_some, ne_eq, Option.some.injEq, p]
        constructor
        · rintro ⟨_, hx | hy⟩
          · split_ifs at hx with hxr
            cases hx
            exact hF.adj_forestParent_of_notMem_roots hxr
          · split_ifs at hy with hyr
            cases hy
            exact (hF.adj_forestParent_of_notMem_roots hyr).symm
        · intro hadj
          refine ⟨hadj.ne, ?_⟩
          have hroot := hF.rootOf_eq_of_adj hadj
          have hstep : F.dist x (hF.rootOf x) = F.dist y (hF.rootOf x) + 1 ∨
              F.dist y (hF.rootOf x) = F.dist x (hF.rootOf x) + 1 := by
            simpa only [dist_comm] using hF.isAcyclic.dist_eq_dist_add_one_of_adj_of_reachable
              (hF.rootOf x) hadj (hF.reachable_rootOf x).symm
          rcases hstep with hx_gt | hy_gt
          · have hxr : x ∉ roots := fun hr ↦ by
              rw [hF.rootOf_eq_of_mem_roots hr, dist_self] at hx_gt; omega
            have hpx : hF.forestParent x = y := (hF.forestParent_eq_iff x y).mpr
              (Or.inr ⟨fun h ↦ hxr (h ▸ hF.rootOf_mem_roots x), hadj, by omega⟩)
            exact Or.inl (by simp [hxr, hpx])
          · have hyr : y ∉ roots := fun hr ↦ by
              rw [hroot, hF.rootOf_eq_of_mem_roots hr, dist_self] at hy_gt; omega
            have hpy : hF.forestParent y = x := (hF.forestParent_eq_iff y x).mpr
              (Or.inr ⟨fun h ↦ hyr (h ▸ hF.rootOf_mem_roots y), hadj.symm, by rw [← hroot]; omega⟩)
            exact Or.inr (by simp [hyr, hpy])
  have hpar_eq : hFT.forestParent = p := by
    rw [forestParent_singleton_eq_rootParent hT none]
    have hsymm : (rootedTreeEquivParentMap (none : Option V)).symm ⟨p, hp_none, hp_iter⟩ =
        ⟨T, hT⟩ := Subtype.ext hgraph_eq
    have happ := congrArg (rootedTreeEquivParentMap (none : Option V)) hsymm
    rw [Equiv.apply_symm_apply] at happ
    exact (congrArg Subtype.val happ).symm
  have hanc_iff : ∀ x : Option V, hFT.IsAncestor (some u) x ↔
      ∃ w : V, x = some w ∧ hF.IsAncestor u w := by
    intro x
    simp only [isAncestor_iff, hpar_eq]
    constructor
    · rintro ⟨k, hk⟩
      induction k generalizing x with
      | zero =>
        cases x with
        | none => cases hk
        | some w =>
          injection hk with hwu
          exact ⟨w, rfl, ⟨0, hwu⟩⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply] at hk
        cases x with
        | none =>
          obtain ⟨w, hw, _⟩ := ih none hk
          cases hw
        | some w =>
          dsimp only [p] at hk
          split_ifs at hk with hw_root
          · have hfix : p^[k] none = none := Function.iterate_fixed hp_none k
            rw [hfix] at hk
            cases hk
          · obtain ⟨z, hz, ⟨m, hm⟩⟩ := ih (some (hF.forestParent w)) hk
            injection hz with hzw
            subst hzw
            exact ⟨w, rfl, ⟨m + 1, by rw [Function.iterate_succ_apply]; exact hm⟩⟩
    · rintro ⟨w, rfl, hanc⟩
      have hanc' : hF.IsAncestor u w := (hF.isAncestor_iff u w).mpr hanc
      obtain ⟨hd_le, hit⟩ := hanc'.iterate_dist_sub
      let m := F.dist w (hF.rootOf w) - F.dist u (hF.rootOf w)
      have hiter_some : ∀ j ≤ m, p^[j] (some w) = some ((hF.forestParent)^[j] w) := by
        intro j hj
        induction j with
        | zero => rfl
        | succ j ihj =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            ihj (Nat.le_of_succ_le hj)]
          have hj_dist := hF.dist_iterate_forestParent w (show j ≤ F.dist w (hF.rootOf w) by omega)
          have hj_root := rootOf_iterate_forestParent hF j w
          have hj_not : (hF.forestParent)^[j] w ∉ roots := fun hr ↦ by
            have hw0 : F.dist ((hF.forestParent)^[j] w) (hF.rootOf w) = 0 := by
              rw [← hj_root, hF.rootOf_eq_of_mem_roots hr, dist_self]
            omega
          simp [p, hj_not]
      exact ⟨m, by rw [hiter_some m le_rfl, hit]⟩
  rw [hookLength_def, hookLength_def]
  refine (Finset.card_bij (fun w _ ↦ (some w : Option V))
    (fun w hw ↦ (hFT.mem_hook _ _).mpr ((hanc_iff (some w)).mpr ⟨w, rfl, (hF.mem_hook u w).mp hw⟩))
    (fun _ _ _ _ h ↦ Option.some.inj h)
    (fun x hx ↦ ?_)).symm
  obtain ⟨w, rfl, hw⟩ := (hanc_iff x).mp ((hFT.mem_hook _ _).mp hx)
  exact ⟨w, (hF.mem_hook u w).mpr hw, rfl⟩

/-- The cardinality of `hF.ancestors w` equals `F.dist w (hF.rootOf w) + 1`. -/
theorem IsRootedForest.card_ancestors_eq_dist_add_one (hF : F.IsRootedForest roots) (w : V) :
    (hF.ancestors w).card = F.dist w (hF.rootOf w) + 1 := by
  let d := F.dist w (hF.rootOf w)
  rw [← Finset.card_range (d + 1)]
  refine (Finset.card_bij (fun m _ ↦ (hF.forestParent)^[m] w)
    (fun m _ ↦ (hF.mem_ancestors w _).mpr ⟨m, rfl⟩)
    (fun m₁ hm₁ m₂ hm₂ heq ↦ ?_)
    (fun u hu ↦ ?_)).symm
  · have h₁ : m₁ ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₁)
    have h₂ : m₂ ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₂)
    have hd₁ := hF.dist_iterate_forestParent w h₁
    have hd₂ := hF.dist_iterate_forestParent w h₂
    rw [heq] at hd₁
    omega
  · have hanc : hF.IsAncestor u w := (hF.mem_ancestors w u).mp hu
    obtain ⟨hd_le, hit⟩ := hanc.iterate_dist_sub
    exact ⟨d - F.dist u (hF.rootOf w), Finset.mem_range.mpr (by omega), hit⟩

/-- Total depth (path length) of a finite rooted forest `(F, roots)`, defined as the sum of
`hF.hookLength v` over all non-root vertices `v ∉ roots`. -/
noncomputable def IsRootedForest.depth (hF : F.IsRootedForest roots) : ℕ := by
  classical
  exact ∑ v ∈ Finset.univ.filter (· ∉ roots), hF.hookLength v

/-- Definitional unfolding of `SimpleGraph.IsRootedForest.depth`. -/
theorem IsRootedForest.depth_def [DecidablePred (· ∈ roots)] (hF : F.IsRootedForest roots) :
    hF.depth = ∑ v ∈ Finset.univ.filter (· ∉ roots), hF.hookLength v := by
  unfold IsRootedForest.depth
  congr 1
  ext v
  simp

/-- `hF.depth` equals `∑ u : V, (hF.hookLength u - 1)`. -/
theorem IsRootedForest.depth_eq_sum_hookLength_sub_one (hF : F.IsRootedForest roots) :
    hF.depth = ∑ u : V, (hF.hookLength u - 1) := by
  classical
  have hsub : ∀ u : V, hF.hookLength u - 1 = ∑ v ∈ hF.children u, hF.hookLength v := fun u ↦ by
    rw [hF.hookLength_eq_one_add_sum_children u]
    omega
  simp_rw [hsub]
  rw [← Finset.sum_biUnion]
  · rw [hF.depth_def]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, mem_children]
    exact ⟨fun hv ↦ ⟨hF.forestParent v, ⟨hv, rfl⟩⟩, fun ⟨_, hv, _⟩ ↦ hv⟩
  · intro u₁ _ u₂ _ hne
    change Disjoint (hF.children u₁) (hF.children u₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hne (((hF.mem_children u₁ v).mp hv₁).2.symm.trans ((hF.mem_children u₂ v).mp hv₂).2)

/-- `hF.depth` equals the total root-distance `∑ w : V, F.dist w (hF.rootOf w)`. -/
theorem IsRootedForest.depth_eq_sum_dist_rootOf (hF : F.IsRootedForest roots) :
    hF.depth = ∑ w : V, F.dist w (hF.rootOf w) := by
  classical
  rw [hF.depth_eq_sum_hookLength_sub_one]
  have hdouble :
      ∑ u : V, hF.hookLength u = ∑ w : V, (hF.ancestors w).card := by
    have h1 : ∀ u : V, hF.hookLength u = ∑ w : V, if hF.IsAncestor u w then 1 else 0 := fun u ↦ by
      rw [hookLength_def, ← Finset.card_filter]
      exact congrArg Finset.card (Finset.ext fun w ↦ by simp [mem_hook])
    have h2 : ∀ w : V, (hF.ancestors w).card =
        ∑ u : V, if hF.IsAncestor u w then 1 else 0 := fun w ↦ by
      rw [← Finset.card_filter]
      exact congrArg Finset.card (Finset.ext fun u ↦ by simp [mem_ancestors])
    simp_rw [h1, h2]
    exact Finset.sum_comm
  simp_rw [hF.card_ancestors_eq_dist_add_one] at hdouble
  have hsum_one : ∑ u : V, hF.hookLength u = (∑ u : V, (hF.hookLength u - 1)) + Fintype.card V := by
    have h1 : Fintype.card V = ∑ _ : V, (1 : ℕ) := by
      simp [Finset.sum_const, Finset.card_univ]
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have := hF.one_le_hookLength u
    omega
  rw [Finset.sum_add_distrib] at hdouble
  have hc1 : (∑ _ : V, (1 : ℕ)) = Fintype.card V := by
    simp [Finset.sum_const, Finset.card_univ]
  rw [hc1] at hdouble
  omega

end FiniteHooks

/-! ### 3. Left/Right Hook Lengths and Forest Mahonian Statistics -/

section Mahonian

variable {V : Type*} [Fintype V] [LinearOrder V] {F : SimpleGraph V} {roots : Set V}

/-- Left hook length `h_L(u) = ∑_{v ∈ children(u), v < u} h(v)` at vertex `u`. -/
noncomputable def IsRootedForest.leftHookLength (hF : F.IsRootedForest roots) (u : V) : ℕ :=
  ∑ v ∈ (hF.children u).filter (· < u), hF.hookLength v

/-- Definitional unfolding of `SimpleGraph.IsRootedForest.leftHookLength`. -/
theorem IsRootedForest.leftHookLength_def (hF : F.IsRootedForest roots) (u : V) :
    hF.leftHookLength u = ∑ v ∈ (hF.children u).filter (· < u), hF.hookLength v := by
  rfl

/-- Right hook length `h_R(u) = ∑_{v ∈ children(u), u < v} h(v)` at vertex `u`. -/
noncomputable def IsRootedForest.rightHookLength (hF : F.IsRootedForest roots) (u : V) : ℕ :=
  ∑ v ∈ (hF.children u).filter (u < ·), hF.hookLength v

/-- Definitional unfolding of `SimpleGraph.IsRootedForest.rightHookLength`. -/
theorem IsRootedForest.rightHookLength_def (hF : F.IsRootedForest roots) (u : V) :
    hF.rightHookLength u = ∑ v ∈ (hF.children u).filter (u < ·), hF.hookLength v := by
  rfl

/-- Decomposition `h(u) = h_L(u) + h_R(u) + 1`. -/
theorem IsRootedForest.hookLength_eq_leftHookLength_add_rightHookLength_add_one
    (hF : F.IsRootedForest roots) (u : V) :
    hF.hookLength u = hF.leftHookLength u + hF.rightHookLength u + 1 := by
  rw [hF.hookLength_eq_one_add_sum_children u, leftHookLength_def, rightHookLength_def]
  have hpart : hF.children u =
      (hF.children u).filter (· < u) ∪ (hF.children u).filter (u < ·) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hv ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases lt_trichotomy v u with hlt | rfl | hgt
    · exact Or.inl ⟨hv, hlt⟩
    · exact (((hF.mem_children v v).mp hv).ne rfl).elim
    · exact Or.inr ⟨hv, hgt⟩
  have hdisj : Disjoint ((hF.children u).filter (· < u)) ((hF.children u).filter (u < ·)) := by
    rw [Finset.disjoint_left]
    intro v h₁ h₂
    exact lt_asymm (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  rw [← Finset.sum_union hdisj, ← hpart]
  omega

/-- Major index `maj(F) = ∑ u, h_L(u)` of a linearly ordered rooted forest. -/
noncomputable def IsRootedForest.maj (hF : F.IsRootedForest roots) : ℕ :=
  ∑ u : V, hF.leftHookLength u

/-- Definitional unfolding of `SimpleGraph.IsRootedForest.maj`. -/
theorem IsRootedForest.maj_def (hF : F.IsRootedForest roots) :
    hF.maj = ∑ u : V, hF.leftHookLength u := by
  rfl

/-- Comajor index `comaj(F) = ∑ u, h_R(u)` of a linearly ordered rooted forest. -/
noncomputable def IsRootedForest.comaj (hF : F.IsRootedForest roots) : ℕ :=
  ∑ u : V, hF.rightHookLength u

/-- Definitional unfolding of `SimpleGraph.IsRootedForest.comaj`. -/
theorem IsRootedForest.comaj_def (hF : F.IsRootedForest roots) :
    hF.comaj = ∑ u : V, hF.rightHookLength u := by
  rfl

/-- Sum identity `maj(F) + comaj(F) = depth(F)`. -/
theorem IsRootedForest.maj_add_comaj_eq_depth (hF : F.IsRootedForest roots) :
    hF.maj + hF.comaj = hF.depth := by
  rw [maj_def, comaj_def, ← Finset.sum_add_distrib, hF.depth_eq_sum_hookLength_sub_one]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have := hF.hookLength_eq_leftHookLength_add_rightHookLength_add_one u
  omega

/-- Vertex inversion count `#{v ∈ hook(u) | v < u}` at `u`. -/
noncomputable def IsRootedForest.vertexInv (hF : F.IsRootedForest roots) (u : V) : ℕ :=
  ((hF.hook u).filter (· < u)).card

/-- Definitional unfolding of `SimpleGraph.IsRootedForest.vertexInv`. -/
theorem IsRootedForest.vertexInv_def (hF : F.IsRootedForest roots) (u : V) :
    hF.vertexInv u = ((hF.hook u).filter (· < u)).card := by
  rfl

/-- Vertex coinversion count `#{v ∈ hook(u) | u < v}` at `u`. -/
noncomputable def IsRootedForest.vertexCoinv (hF : F.IsRootedForest roots) (u : V) : ℕ :=
  ((hF.hook u).filter (u < ·)).card

/-- Definitional unfolding of `SimpleGraph.IsRootedForest.vertexCoinv`. -/
theorem IsRootedForest.vertexCoinv_def (hF : F.IsRootedForest roots) (u : V) :
    hF.vertexCoinv u = ((hF.hook u).filter (u < ·)).card := by
  rfl

/-- Decomposition `h(u) = vertexInv(u) + vertexCoinv(u) + 1`. -/
theorem IsRootedForest.hookLength_eq_vertexInv_add_vertexCoinv_add_one
    (hF : F.IsRootedForest roots) (u : V) :
    hF.hookLength u = hF.vertexInv u + hF.vertexCoinv u + 1 := by
  classical
  rw [hookLength_def, vertexInv_def, vertexCoinv_def]
  have hpart : hF.hook u =
      insert u (((hF.hook u).filter (· < u)) ∪ ((hF.hook u).filter (u < ·))) := by
    ext v
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hv
      rcases lt_trichotomy v u with hlt | rfl | hgt
      · exact Or.inr (Or.inl ⟨hv, hlt⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hv, hgt⟩)
    · rintro (rfl | ⟨hv, _⟩ | ⟨hv, _⟩)
      · exact hF.self_mem_hook v
      · exact hv
      · exact hv
  have hnot : u ∉ ((hF.hook u).filter (· < u)) ∪ ((hF.hook u).filter (u < ·)) := by
    simp
  have hdisj : Disjoint ((hF.hook u).filter (· < u)) ((hF.hook u).filter (u < ·)) := by
    rw [Finset.disjoint_left]
    intro v h₁ h₂
    exact lt_asymm (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  conv_lhs => rw [hpart]
  rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj, add_comm]

/-- Forest inversion index `inv(F) = ∑ u, vertexInv(u)`. -/
noncomputable def IsRootedForest.inv (hF : F.IsRootedForest roots) : ℕ :=
  ∑ u : V, hF.vertexInv u

/-- Definitional unfolding of `SimpleGraph.IsRootedForest.inv`. -/
theorem IsRootedForest.inv_def (hF : F.IsRootedForest roots) :
    hF.inv = ∑ u : V, hF.vertexInv u := by
  rfl

/-- Forest coinversion index `coinv(F) = ∑ u, vertexCoinv(u)`. -/
noncomputable def IsRootedForest.coinv (hF : F.IsRootedForest roots) : ℕ :=
  ∑ u : V, hF.vertexCoinv u

/-- Definitional unfolding of `SimpleGraph.IsRootedForest.coinv`. -/
theorem IsRootedForest.coinv_def (hF : F.IsRootedForest roots) :
    hF.coinv = ∑ u : V, hF.vertexCoinv u := by
  rfl

/-- Sum identity `inv(F) + coinv(F) = depth(F)`. -/
theorem IsRootedForest.inv_add_coinv_eq_depth (hF : F.IsRootedForest roots) :
    hF.inv + hF.coinv = hF.depth := by
  rw [inv_def, coinv_def, ← Finset.sum_add_distrib, hF.depth_eq_sum_hookLength_sub_one]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have := hF.hookLength_eq_vertexInv_add_vertexCoinv_add_one u
  omega

end Mahonian

/-! ### 4. Graph-Isomorphism and Order-Isomorphism Invariance, Plus `Fin 3` Witness -/

section Invariance

/-- Transporting a rooted forest along a graph isomorphism `φ : F₁ ≃g F₂` preserves `IsRootedForest`
on `φ '' roots₁`. -/
theorem IsRootedForest.map_iso {V₁ V₂ : Type*} {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂}
    {roots₁ : Set V₁} {roots₂ : Set V₂} (hF₁ : F₁.IsRootedForest roots₁) (φ : F₁ ≃g F₂)
    (hroots : φ '' roots₁ = roots₂) : F₂.IsRootedForest roots₂ := by
  refine ⟨?_, fun c₂ ↦ ?_⟩
  · intro u₂ p₂ hp₂
    exact hF₁.isAcyclic (p₂.map φ.symm.toHom) (hp₂.map φ.symm.injective)
  · obtain ⟨v₂, rfl⟩ := Quot.exists_rep c₂
    obtain ⟨r₁, ⟨hr₁_mem, hr₁_cc⟩, hr₁_uniq⟩ :=
      hF₁.existsUnique_root (F₁.connectedComponentMk (φ.symm v₂))
    have hreach₁ : F₁.Reachable r₁ (φ.symm v₂) := ConnectedComponent.exact hr₁_cc
    refine ⟨φ r₁, ⟨hroots ▸ ⟨r₁, hr₁_mem, rfl⟩,
      ConnectedComponent.sound (by simpa using hreach₁.map φ.toHom)⟩, ?_⟩
    rintro y₂ ⟨hy₂_mem, hy₂_cc⟩
    rw [← hroots] at hy₂_mem
    rcases hy₂_mem with ⟨s₁, hs₁_mem, rfl⟩
    have hreach₂ : F₂.Reachable (φ s₁) v₂ := ConnectedComponent.exact hy₂_cc
    have hs₁_eq : s₁ = r₁ := hr₁_uniq s₁ ⟨hs₁_mem,
      ConnectedComponent.sound (by simpa using hreach₂.map φ.symm.toHom)⟩
    rw [hs₁_eq]

/-- A root-preserving graph isomorphism intertwines `hookLength`. -/
theorem IsRootedForest.hookLength_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂} {roots₁ : Set V₁} {roots₂ : Set V₂}
    (hF₁ : F₁.IsRootedForest roots₁) (hF₂ : F₂.IsRootedForest roots₂) (φ : F₁ ≃g F₂)
    (hroots : ∀ v, φ v ∈ roots₂ ↔ v ∈ roots₁) (u : V₁) :
    hF₂.hookLength (φ u) = hF₁.hookLength u := by
  have hrootOf : ∀ v : V₁, hF₂.rootOf (φ v) = φ (hF₁.rootOf v) := fun v ↦ by
    have hmem : φ (hF₁.rootOf v) ∈ roots₂ := (hroots _).mpr (hF₁.rootOf_mem_roots v)
    have hreach : F₂.Reachable (φ (hF₁.rootOf v)) (φ v) :=
      (hF₁.reachable_rootOf v).symm.map φ.toHom
    exact ((hF₂.existsUnique_root (F₂.connectedComponentMk (φ v))).choose_spec.2
      (φ (hF₁.rootOf v)) ⟨hmem, ConnectedComponent.sound hreach⟩).symm
  have hpar : ∀ v : V₁, hF₂.forestParent (φ v) = φ (hF₁.forestParent v) := fun v ↦ by
    by_cases hv : v ∈ roots₁
    · rw [hF₂.forestParent_of_mem_roots ((hroots v).mpr hv), hF₁.forestParent_of_mem_roots hv]
    · have hv₂ : φ v ∉ roots₂ := mt (hroots v).mp hv
      have hne₂ : φ v ≠ hF₂.rootOf (φ v) := fun h ↦ hv₂ (h ▸ hF₂.rootOf_mem_roots (φ v))
      refine (hF₂.forestParent_eq_iff (φ v) (φ (hF₁.forestParent v))).mpr
        (Or.inr ⟨hne₂, φ.map_rel_iff.mpr (hF₁.adj_forestParent_of_notMem_roots hv), ?_⟩)
      rw [hrootOf v, φ.dist_eq, φ.dist_eq]
      have := hF₁.dist_forestParent_add_one hv
      omega
  have hiter : ∀ (k : ℕ) (v : V₁),
      (hF₂.forestParent)^[k] (φ v) = φ ((hF₁.forestParent)^[k] v) := fun k v ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hpar]
  have hanc : ∀ v : V₁, hF₂.IsAncestor (φ u) (φ v) ↔ hF₁.IsAncestor u v := fun v ↦ by
    simp only [isAncestor_iff, hiter, φ.injective.eq_iff]
  rw [hookLength_def, hookLength_def]
  refine Finset.card_equiv φ.toEquiv.symm fun w ↦ ?_
  simp only [mem_hook]
  have hw : w = φ (φ.symm w) := (φ.apply_symm_apply w).symm
  conv_lhs => rw [hw]
  exact hanc (φ.symm w)

/-- A root-preserving graph isomorphism preserves `IsRootedForest.depth`. -/
theorem IsRootedForest.depth_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂} {roots₁ : Set V₁} {roots₂ : Set V₂}
    (hF₁ : F₁.IsRootedForest roots₁) (hF₂ : F₂.IsRootedForest roots₂) (φ : F₁ ≃g F₂)
    (hroots : ∀ v, φ v ∈ roots₂ ↔ v ∈ roots₁) :
    hF₂.depth = hF₁.depth := by
  rw [hF₂.depth_eq_sum_hookLength_sub_one, hF₁.depth_eq_sum_hookLength_sub_one,
    ← φ.toEquiv.sum_comp]
  exact Finset.sum_congr rfl fun u _ ↦ by
    change hF₂.hookLength (φ u) - 1 = hF₁.hookLength u - 1
    rw [hF₁.hookLength_iso hF₂ φ hroots u]

/-- A root-preserving graph isomorphism that is also an order isomorphism preserves `maj`, `comaj`,
`inv`, and `coinv`. -/
theorem IsRootedForest.mahonian_orderIso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [LinearOrder V₁] [LinearOrder V₂]
    {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂} {roots₁ : Set V₁} {roots₂ : Set V₂}
    (hF₁ : F₁.IsRootedForest roots₁) (hF₂ : F₂.IsRootedForest roots₂) (φ : F₁ ≃g F₂)
    (hroots : ∀ v, φ v ∈ roots₂ ↔ v ∈ roots₁) (hord : ∀ a b : V₁, φ a < φ b ↔ a < b) :
    hF₂.maj = hF₁.maj ∧ hF₂.comaj = hF₁.comaj ∧
      hF₂.inv = hF₁.inv ∧ hF₂.coinv = hF₁.coinv := by
  have hrootOf : ∀ v : V₁, hF₂.rootOf (φ v) = φ (hF₁.rootOf v) := fun v ↦ by
    have hmem : φ (hF₁.rootOf v) ∈ roots₂ := (hroots _).mpr (hF₁.rootOf_mem_roots v)
    have hreach : F₂.Reachable (φ (hF₁.rootOf v)) (φ v) :=
      (hF₁.reachable_rootOf v).symm.map φ.toHom
    exact ((hF₂.existsUnique_root (F₂.connectedComponentMk (φ v))).choose_spec.2
      (φ (hF₁.rootOf v)) ⟨hmem, ConnectedComponent.sound hreach⟩).symm
  have hpar : ∀ v : V₁, hF₂.forestParent (φ v) = φ (hF₁.forestParent v) := fun v ↦ by
    by_cases hv : v ∈ roots₁
    · rw [hF₂.forestParent_of_mem_roots ((hroots v).mpr hv), hF₁.forestParent_of_mem_roots hv]
    · have hv₂ : φ v ∉ roots₂ := mt (hroots v).mp hv
      have hne₂ : φ v ≠ hF₂.rootOf (φ v) := fun h ↦ hv₂ (h ▸ hF₂.rootOf_mem_roots (φ v))
      refine (hF₂.forestParent_eq_iff (φ v) (φ (hF₁.forestParent v))).mpr
        (Or.inr ⟨hne₂, φ.map_rel_iff.mpr (hF₁.adj_forestParent_of_notMem_roots hv), ?_⟩)
      rw [hrootOf v, φ.dist_eq, φ.dist_eq]
      have := hF₁.dist_forestParent_add_one hv
      omega
  have hchild : ∀ u v : V₁, hF₂.IsChild (φ u) (φ v) ↔ hF₁.IsChild u v := fun u v ↦ by
    simp only [isChild_iff, hroots, hpar, φ.injective.eq_iff]
  have hiter : ∀ (k : ℕ) (v : V₁),
      (hF₂.forestParent)^[k] (φ v) = φ ((hF₁.forestParent)^[k] v) := fun k v ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hpar]
  have hanc : ∀ u v : V₁, hF₂.IsAncestor (φ u) (φ v) ↔ hF₁.IsAncestor u v := fun u v ↦ by
    simp only [isAncestor_iff, hiter, φ.injective.eq_iff]
  have hL : ∀ u : V₁, hF₂.leftHookLength (φ u) = hF₁.leftHookLength u := fun u ↦ by
    rw [leftHookLength_def, leftHookLength_def]
    refine (Finset.sum_bij (fun v _ ↦ φ v) ?_ ?_ ?_ ?_).symm
    · intro v hv
      simp only [Finset.mem_filter, mem_children] at hv ⊢
      exact ⟨(hchild u v).mpr hv.1, (hord v u).mpr hv.2⟩
    · intro _ _ _ _ h; exact φ.injective h
    · intro w hw
      refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
      simp only [Finset.mem_filter, mem_children] at hw ⊢
      exact ⟨(hchild u (φ.symm w)).mp (by simpa using hw.1),
        (hord (φ.symm w) u).mp (by simpa using hw.2)⟩
    · intro v _
      exact (hF₁.hookLength_iso hF₂ φ hroots v).symm
  have hinv_u : ∀ u : V₁, hF₂.vertexInv (φ u) = hF₁.vertexInv u := fun u ↦ by
    rw [vertexInv_def, vertexInv_def]
    refine Finset.card_equiv φ.toEquiv.symm fun w ↦ ?_
    simp only [Finset.mem_filter, mem_hook]
    have hw : w = φ (φ.symm w) := (φ.apply_symm_apply w).symm
    conv_lhs => rw [hw]
    simp only [hanc, hord]
    exact Iff.rfl
  have hmaj : hF₂.maj = hF₁.maj := by
    rw [maj_def, maj_def, ← φ.toEquiv.sum_comp]
    exact Finset.sum_congr rfl fun u _ ↦ hL u
  have hinv : hF₂.inv = hF₁.inv := by
    rw [inv_def, inv_def, ← φ.toEquiv.sum_comp]
    exact Finset.sum_congr rfl fun u _ ↦ hinv_u u
  have hdep := hF₁.depth_iso hF₂ φ hroots
  have hmc₁ := hF₁.maj_add_comaj_eq_depth
  have hmc₂ := hF₂.maj_add_comaj_eq_depth
  have hic₁ := hF₁.inv_add_coinv_eq_depth
  have hic₂ := hF₂.inv_add_coinv_eq_depth
  exact ⟨hmaj, by omega, hinv, by omega⟩

/-- Concrete `Fin 3` witness: on the path `1 - 0 - 2` rooted at `{1}`, `maj = 2` while `inv = 1`. -/
theorem exists_isRootedForest_maj_ne_inv_fin3 :
    ∃ (F : SimpleGraph (Fin 3)) (roots : Set (Fin 3)) (hF : F.IsRootedForest roots),
      hF.maj = 2 ∧ hF.inv = 1 := by
  let p : Fin 3 → Fin 3 := ![1, 1, 0]
  have hp0 : p 1 = 1 := rfl
  have hpk : ∀ v : Fin 3, ∃ k, p^[k] v = 1 := by
    intro v
    fin_cases v
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  let F := graphOfParentMap p
  have hT : F.IsTree := isTree_graphOfParentMap hp0 hpk
  let hF : F.IsRootedForest {1} := hT.isRootedForest_singleton 1
  have hpar_eq : hF.forestParent = p := by
    rw [forestParent_singleton_eq_rootParent hT 1]
    have hsymm : (rootedTreeEquivParentMap (1 : Fin 3)).symm ⟨p, hp0, hpk⟩ = ⟨F, hT⟩ := rfl
    have happ := congrArg (rootedTreeEquivParentMap (1 : Fin 3)) hsymm
    rw [Equiv.apply_symm_apply] at happ
    exact (congrArg Subtype.val happ).symm
  have hchild_iff : ∀ u v : Fin 3, hF.IsChild u v ↔ v ≠ 1 ∧ p v = u := fun u v ↦ by
    rw [hF.isChild_iff, Set.mem_singleton_iff, hpar_eq]
  have hc0 : hF.children 0 = {2} := by
    ext v; rw [hF.mem_children, hchild_iff]; fin_cases v <;> decide
  have hc1 : hF.children 1 = {0} := by
    ext v; rw [hF.mem_children, hchild_iff]; fin_cases v <;> decide
  have hc2 : hF.children 2 = ∅ := by
    ext v; rw [hF.mem_children, hchild_iff]; fin_cases v <;> decide
  have hh2 : hF.hookLength 2 = 1 := by
    rw [hF.hookLength_eq_one_add_sum_children 2, hc2]; simp
  have hh0 : hF.hookLength 0 = 2 := by
    rw [hF.hookLength_eq_one_add_sum_children 0, hc0, Finset.sum_singleton, hh2]
  have hh1 : hF.hookLength 1 = 3 := hT.hookLength_singleton_root 1
  have hmaj : hF.maj = 2 := by
    rw [hF.maj_def, Fin.sum_univ_three]
    have hL0 : hF.leftHookLength 0 = 0 := by
      rw [hF.leftHookLength_def, hc0]
      have hf : ({2} : Finset (Fin 3)).filter (· < 0) = ∅ := by decide
      rw [hf]; simp
    have hL1 : hF.leftHookLength 1 = 2 := by
      rw [hF.leftHookLength_def, hc1]
      have hf : ({0} : Finset (Fin 3)).filter (· < 1) = {0} := by decide
      rw [hf, Finset.sum_singleton, hh0]
    have hL2 : hF.leftHookLength 2 = 0 := by
      rw [hF.leftHookLength_def, hc2]; simp
    omega
  have hhk2 : hF.hook 2 = {2} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · rw [Finset.singleton_subset_iff]; exact hF.self_mem_hook 2
    · rw [← hF.hookLength_def, hh2]; decide
  have hhk0 : hF.hook 0 = {0, 2} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [hF.mem_hook]
      rcases hx with rfl | rfl
      · exact hF.isAncestor_refl 0
      · exact ⟨1, congrFun hpar_eq 2⟩
    · rw [← hF.hookLength_def, hh0]; decide
  have hhk1 : hF.hook 1 = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [← hF.hookLength_def, hh1, Fintype.card_fin]
  have hinv : hF.inv = 1 := by
    rw [hF.inv_def, Fin.sum_univ_three, hF.vertexInv_def, hF.vertexInv_def, hF.vertexInv_def,
      hhk0, hhk1, hhk2]
    decide
  exact ⟨F, {1}, hF, hmaj, hinv⟩

end Invariance

end SimpleGraph
