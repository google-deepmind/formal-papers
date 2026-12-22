module

public import PaperLib.Combinatorics.GraphPebbling.Defs
public import PaperLib.Combinatorics.GraphPebbling.WeightBound
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Subtree Accumulation, Exact Root Solvability on Trees, and Optimal Path Bounds

Exact characterization of target and global pebbling solvability on finite trees `(hG : G.IsTree)`
via the bottom-up rooted subtree accumulation `SimpleGraph.IsTree.treeMaxPebbles`, together with
exact optimal pebbling evaluations on small path graphs `SimpleGraph.pathGraph n` and a tree
sharpness counterexample for the Hurlbert--Chung dyadic weight bound.

## Main declarations

- **Rooted subtree pebble accumulation**:
  `SimpleGraph.IsTree.treeMaxPebbles`, `SimpleGraph.IsTree.treeMaxPebbles_eq_toFinset`,
  `SimpleGraph.IsTree.treeMaxPebbles_eq`, `SimpleGraph.IsTree.treeMaxPebbles_of_children_empty`,
  `SimpleGraph.IsTree.le_treeMaxPebbles`, `SimpleGraph.IsTree.treeMaxPebbles_zero`,
  `SimpleGraph.IsTree.treeMaxPebbles_congr_sector`,
  `SimpleGraph.IsTree.treeMaxPebbles_mono_sector`, `SimpleGraph.IsTree.treeMaxPebbles_mono`,
  `SimpleGraph.IsTree.treeMaxPebbles_add_le`, `SimpleGraph.Iso.treeMaxPebbles_eq`.
- **Subtree achievability, step non-increase, and exact root solvability**:
  `SimpleGraph.IsTree.exists_pebblingSteps_treeMaxPebbles`,
  `SimpleGraph.IsTree.exists_pebblingSteps_root_treeMaxPebbles`,
  `SimpleGraph.IsTree.treeMaxPebbles_eq_of_isChild_step`,
  `SimpleGraph.IsTree.treeMaxPebbles_le_of_pebblingStep`,
  `SimpleGraph.IsTree.treeMaxPebbles_le_of_pebblingSteps`,
  `SimpleGraph.IsTree.apply_root_le_treeMaxPebbles`,
  `SimpleGraph.IsTree.isGreatest_pebblingSteps_root`,
  `SimpleGraph.IsTree.exists_pebblingSteps_le_root_iff`,
  `SimpleGraph.IsTree.pebblingReachable_iff_one_le_treeMaxPebbles`,
  `SimpleGraph.IsTree.isPebblingSolvable_iff_forall_one_le_treeMaxPebbles`.
- **Exact small path graph optimal pebbling numbers and weight-sharpness witness**:
  `SimpleGraph.pebblingWeight_eq_one_and_not_pebblingReachable_pathGraph_three`,
  `SimpleGraph.optimalPebblingNumber_pathGraph_one`,
  `SimpleGraph.optimalPebblingNumber_pathGraph_two`,
  `SimpleGraph.optimalPebblingNumber_pathGraph_three`,
  `SimpleGraph.optimalPebblingNumber_pathGraph_four`.

## References

* Thomas M. Lewis, Fabian Salinas, *Optimal pebbling of complete binary trees and a
  meta-Fibonacci sequence*, arXiv:2109.07328 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Rooted Subtree Pebble Accumulation -/

section TreeAccumulation

variable {V W : Type*} {G : SimpleGraph V} {K : SimpleGraph W}

private lemma child_measure_lt (hG : G.IsTree) [Fintype V] {r u c : V}
    (hc : hG.IsChild r u c) :
    Fintype.card V - G.dist r c < Fintype.card V - G.dist r u := by
  have hdist : G.dist r c = G.dist r u + 1 := (hG.isChild_iff_adj_and_dist_eq.mp hc).2
  have hlt : G.dist r c < Fintype.card V := by
    rw [← hG.uniquePath_length_eq_dist r c]
    exact (hG.uniquePath_isPath r c).length_lt
  omega

/-- Bottom-up subtree pebble accumulation $\mu_{G, r}(f, u)$ in a finite rooted tree `(G, r)`:
the maximum number of pebbles deliverable to `u` using only moves within `hG.sector r u`. -/
noncomputable def IsTree.treeMaxPebbles (hG : G.IsTree) [Fintype V] (r : V) (f : V → ℕ)
    (u : V) : ℕ :=
  f u + ∑ c ∈ (Set.toFinite (hG.children r u)).toFinset.attach,
    hG.treeMaxPebbles r f c.val / 2
termination_by Fintype.card V - G.dist r u
decreasing_by
  exact child_measure_lt hG ((Set.Finite.mem_toFinset _).mp c.property)

/-- Unfolding formula for `IsTree.treeMaxPebbles` over `(Set.toFinite (hG.children r u)).toFinset`
without requiring `[G.LocallyFinite]`. -/
theorem IsTree.treeMaxPebbles_eq_toFinset (hG : G.IsTree) [Fintype V] (r : V) (f : V → ℕ)
    (u : V) :
    hG.treeMaxPebbles r f u =
      f u + ∑ c ∈ (Set.toFinite (hG.children r u)).toFinset, hG.treeMaxPebbles r f c / 2 := by
  conv_lhs => rw [IsTree.treeMaxPebbles]
  rw [Finset.sum_attach _ (fun c ↦ hG.treeMaxPebbles r f c / 2)]

/-- Recursive equation for `IsTree.treeMaxPebbles` over `hG.childrenFinset r u`. -/
theorem IsTree.treeMaxPebbles_eq (hG : G.IsTree) [Fintype V] [G.LocallyFinite] (r : V)
    (f : V → ℕ) (u : V) :
    hG.treeMaxPebbles r f u =
      f u + ∑ c ∈ hG.childrenFinset r u, hG.treeMaxPebbles r f c / 2 := by
  rw [hG.treeMaxPebbles_eq_toFinset r f u]
  have hfin : (Set.toFinite (hG.children r u)).toFinset = hG.childrenFinset r u := by
    ext c; simp
  rw [hfin]

/-- At a leaf `u` relative to `r` (`hG.children r u = ∅`), `treeMaxPebbles` equals `f u`. -/
theorem IsTree.treeMaxPebbles_of_children_empty (hG : G.IsTree) [Fintype V] {r u : V}
    (hempty : hG.children r u = ∅) (f : V → ℕ) :
    hG.treeMaxPebbles r f u = f u := by
  rw [hG.treeMaxPebbles_eq_toFinset]
  have hfin : (Set.toFinite (hG.children r u)).toFinset = ∅ := by
    ext c; simp [hempty]
  simp [hfin]

/-- At every vertex `u`, `f u ≤ hG.treeMaxPebbles r f u`. -/
theorem IsTree.le_treeMaxPebbles (hG : G.IsTree) [Fintype V] (r : V) (f : V → ℕ) (u : V) :
    f u ≤ hG.treeMaxPebbles r f u := by
  rw [hG.treeMaxPebbles_eq_toFinset]
  exact Nat.le_add_right _ _

@[simp, grind =]
theorem IsTree.treeMaxPebbles_zero (hG : G.IsTree) [Fintype V] (r u : V) :
    hG.treeMaxPebbles r 0 u = 0 := by
  have haux : ∀ k : ℕ, ∀ v : V, Fintype.card V - G.dist r v = k →
      hG.treeMaxPebbles r 0 v = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hkv
      rw [hG.treeMaxPebbles_eq_toFinset]
      simp only [Pi.zero_apply, zero_add]
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      have hchild : hG.IsChild r v c := (Set.Finite.mem_toFinset _).mp hc
      have hlt : Fintype.card V - G.dist r c < k := hkv ▸ child_measure_lt hG hchild
      rw [ih _ hlt c rfl]
      norm_num
  exact haux _ u rfl

/-- Sector locality: `hG.treeMaxPebbles r f u` depends only on the values of `f` on
`hG.sector r u`. -/
theorem IsTree.treeMaxPebbles_congr_sector (hG : G.IsTree) [Fintype V] {r : V}
    {f₁ f₂ : V → ℕ} {u : V} (h : ∀ x ∈ hG.sector r u, f₁ x = f₂ x) :
    hG.treeMaxPebbles r f₁ u = hG.treeMaxPebbles r f₂ u := by
  have haux : ∀ k : ℕ, ∀ v : V, Fintype.card V - G.dist r v = k →
      (∀ x ∈ hG.sector r v, f₁ x = f₂ x) →
      hG.treeMaxPebbles r f₁ v = hG.treeMaxPebbles r f₂ v := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hkv hv_eq
      rw [hG.treeMaxPebbles_eq_toFinset r f₁ v, hG.treeMaxPebbles_eq_toFinset r f₂ v,
        hv_eq v (hG.self_mem_sector r v)]
      congr 1
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hchild : hG.IsChild r v c := (Set.Finite.mem_toFinset _).mp hc
      have hlt : Fintype.card V - G.dist r c < k := hkv ▸ child_measure_lt hG hchild
      rw [ih _ hlt c rfl fun x hx ↦ hv_eq x (hG.isAncestor_trans hchild.isAncestor hx)]
  exact haux _ u rfl h

/-- Sector-local monotonicity of `IsTree.treeMaxPebbles`. -/
theorem IsTree.treeMaxPebbles_mono_sector (hG : G.IsTree) [Fintype V] {r : V}
    {f₁ f₂ : V → ℕ} {u : V} (h : ∀ x ∈ hG.sector r u, f₁ x ≤ f₂ x) :
    hG.treeMaxPebbles r f₁ u ≤ hG.treeMaxPebbles r f₂ u := by
  have haux : ∀ k : ℕ, ∀ v : V, Fintype.card V - G.dist r v = k →
      (∀ x ∈ hG.sector r v, f₁ x ≤ f₂ x) →
      hG.treeMaxPebbles r f₁ v ≤ hG.treeMaxPebbles r f₂ v := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hkv hv_le
      rw [hG.treeMaxPebbles_eq_toFinset r f₁ v, hG.treeMaxPebbles_eq_toFinset r f₂ v]
      refine Nat.add_le_add (hv_le v (hG.self_mem_sector r v)) (Finset.sum_le_sum fun c hc ↦ ?_)
      have hchild : hG.IsChild r v c := (Set.Finite.mem_toFinset _).mp hc
      have hlt : Fintype.card V - G.dist r c < k := hkv ▸ child_measure_lt hG hchild
      exact Nat.div_le_div_right
        (ih _ hlt c rfl fun x hx ↦ hv_le x (hG.isAncestor_trans hchild.isAncestor hx))
  exact haux _ u rfl h

/-- Pointwise monotonicity of `IsTree.treeMaxPebbles`. -/
theorem IsTree.treeMaxPebbles_mono (hG : G.IsTree) [Fintype V] (r : V) {f₁ f₂ : V → ℕ}
    (h : f₁ ≤ f₂) (u : V) :
    hG.treeMaxPebbles r f₁ u ≤ hG.treeMaxPebbles r f₂ u :=
  hG.treeMaxPebbles_mono_sector fun x _ ↦ h x

/-- Superadditivity of `IsTree.treeMaxPebbles` under pointwise addition of configurations. -/
theorem IsTree.treeMaxPebbles_add_le (hG : G.IsTree) [Fintype V] (r : V) (f₁ f₂ : V → ℕ)
    (u : V) :
    hG.treeMaxPebbles r f₁ u + hG.treeMaxPebbles r f₂ u ≤
      hG.treeMaxPebbles r (f₁ + f₂) u := by
  have haux : ∀ k : ℕ, ∀ v : V, Fintype.card V - G.dist r v = k →
      hG.treeMaxPebbles r f₁ v + hG.treeMaxPebbles r f₂ v ≤
        hG.treeMaxPebbles r (f₁ + f₂) v := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hkv
      rw [hG.treeMaxPebbles_eq_toFinset r f₁ v, hG.treeMaxPebbles_eq_toFinset r f₂ v,
        hG.treeMaxPebbles_eq_toFinset r (f₁ + f₂) v]
      have hsum :
          (∑ c ∈ (Set.toFinite (hG.children r v)).toFinset, hG.treeMaxPebbles r f₁ c / 2) +
          (∑ c ∈ (Set.toFinite (hG.children r v)).toFinset, hG.treeMaxPebbles r f₂ c / 2) ≤
          ∑ c ∈ (Set.toFinite (hG.children r v)).toFinset,
            hG.treeMaxPebbles r (f₁ + f₂) c / 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun c hc ↦ ?_
        have hchild : hG.IsChild r v c := (Set.Finite.mem_toFinset _).mp hc
        have hlt : Fintype.card V - G.dist r c < k := hkv ▸ child_measure_lt hG hchild
        have hc_le := ih _ hlt c rfl
        omega
      change f₁ v + _ + (f₂ v + _) ≤ f₁ v + f₂ v + _
      omega
  exact haux _ u rfl

/-- Graph isomorphisms commute with `IsTree.treeMaxPebbles`. -/
theorem Iso.treeMaxPebbles_eq (e : G ≃g K) (hG : G.IsTree) [Fintype V] [Fintype W]
    (r : V) (f : V → ℕ) (u : V) :
    (e.isTree_iff.mp hG).treeMaxPebbles (e r) (f ∘ e.symm) (e u) =
      hG.treeMaxPebbles r f u := by
  classical
  let hK : K.IsTree := e.isTree_iff.mp hG
  have hchild_iff : ∀ a b : V, hK.IsChild (e r) (e a) (e b) ↔ hG.IsChild r a b := by
    intro a b
    rw [hK.isChild_iff_adj_and_dist_eq, hG.isChild_iff_adj_and_dist_eq, e.map_adj_iff,
      e.dist_eq, e.dist_eq]
  have haux : ∀ k : ℕ, ∀ v : V, Fintype.card V - G.dist r v = k →
      hK.treeMaxPebbles (e r) (f ∘ e.symm) (e v) = hG.treeMaxPebbles r f v := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hkv
      rw [hK.treeMaxPebbles_eq_toFinset, hG.treeMaxPebbles_eq_toFinset]
      have hf : (f ∘ e.symm) (e v) = f v := by simp
      rw [hf]
      congr 1
      have hmap : (Set.toFinite (hK.children (e r) (e v))).toFinset =
          ((Set.toFinite (hG.children r v)).toFinset).map e.toEquiv.toEmbedding := by
        ext w
        simp only [Set.Finite.mem_toFinset, IsTree.mem_children_iff, Finset.mem_map_equiv]
        have hw : w = e (e.symm w) := (e.apply_symm_apply w).symm
        conv_lhs => rw [hw]
        exact hchild_iff v (e.symm w)
      rw [hmap, Finset.sum_map]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hchild : hG.IsChild r v c := (Set.Finite.mem_toFinset _).mp hc
      have hlt : Fintype.card V - G.dist r c < k := hkv ▸ child_measure_lt hG hchild
      change hK.treeMaxPebbles (e r) (f ∘ e.symm) (e c) / 2 = hG.treeMaxPebbles r f c / 2
      rw [ih _ hlt c rfl]
  exact haux _ u rfl

end TreeAccumulation

/-! ### 2. Subtree Achievability, Step Non-Increase, and Exact Root Optimality -/

section AchievabilityAndOptimality

variable {V : Type*} {G : SimpleGraph V}

private lemma exists_pebblingSteps_of_adj_mul {f : V → ℕ} {u v : V}
    (hadj : G.Adj u v) (k : ℕ) (hfu : 2 * k ≤ f u) :
    ∃ f' : V → ℕ, G.PebblingSteps f f' ∧
      f' u = f u - 2 * k ∧ f' v = f v + k ∧
      ∀ x : V, x ≠ u → x ≠ v → f' x = f x := by
  classical
  let E : V → ℕ := fun w ↦ if w = u then f u - 2 * k else f w
  have hf_eq : pebblingSingleStack u (2 * k) + E = f := by
    ext w
    obtain rfl | hwu := eq_or_ne w u
    · simp only [Pi.add_apply, pebblingSingleStack_self, E, ↓reduceIte]; omega
    · simp only [Pi.add_apply, pebblingSingleStack_of_ne (2 * k) hwu, zero_add, E, hwu,
        ↓reduceIte]
  refine ⟨pebblingSingleStack v k + E, ?_, ?_, ?_, ?_⟩
  · simpa only [hf_eq] using (PebblingSteps.pebblingSingleStack_adj hadj k).add_right E
  · simp [pebblingSingleStack_of_ne k hadj.ne, E]
  · simp [hadj.ne.symm, E, add_comm]
  · intro x hxu hxv
    simp [pebblingSingleStack_of_ne k hxv, E, hxu]

/-- **Subtree Achievability**: for every vertex `u` in a finite tree `(G, r)` and every
configuration `f : V → ℕ`, some reachable configuration `f'` places `hG.treeMaxPebbles r f u`
pebbles on `u` while leaving every vertex outside `hG.sector r u` unchanged. -/
theorem IsTree.exists_pebblingSteps_treeMaxPebbles (hG : G.IsTree) [Fintype V] (r : V)
    (f : V → ℕ) (u : V) :
    ∃ f' : V → ℕ, G.PebblingSteps f f' ∧ f' u = hG.treeMaxPebbles r f u ∧
      ∀ x : V, x ∉ hG.sector r u → f' x = f x := by
  classical
  have haux : ∀ k : ℕ, ∀ v : V, Fintype.card V - G.dist r v = k → ∀ g : V → ℕ,
      ∃ g' : V → ℕ, G.PebblingSteps g g' ∧ g' v = hG.treeMaxPebbles r g v ∧
        ∀ x : V, x ∉ hG.sector r v → g' x = g x := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hkv g
      let C : Finset V := (Set.toFinite (hG.children r v)).toFinset
      have hstep_child : ∀ c ∈ C, ∀ h : V → ℕ,
          ∃ h' : V → ℕ, G.PebblingSteps h h' ∧
            h' v = h v + hG.treeMaxPebbles r h c / 2 ∧
            ∀ x : V, x ≠ v → x ∉ hG.sector r c → h' x = h x := by
        intro c hc h
        have hchild : hG.IsChild r v c := (Set.Finite.mem_toFinset _).mp hc
        have hlt : Fintype.card V - G.dist r c < k := hkv ▸ child_measure_lt hG hchild
        obtain ⟨h₁, hreach₁, hc₁, hout₁⟩ := ih _ hlt c rfl h
        have hv_out : v ∉ hG.sector r c := hG.notMem_sector_of_isChild hchild
        have hv₁ : h₁ v = h v := hout₁ v hv_out
        have hmul : 2 * (hG.treeMaxPebbles r h c / 2) ≤ h₁ c := by omega
        obtain ⟨h₂, hreach₂, -, hv₂, hother₂⟩ :=
          exists_pebblingSteps_of_adj_mul hchild.adj.symm (hG.treeMaxPebbles r h c / 2) hmul
        refine ⟨h₂, hreach₁.trans hreach₂, by omega, fun x hxv hxc ↦ ?_⟩
        have hxc_ne : x ≠ c := fun heq ↦ hxc (heq ▸ hG.self_mem_sector r c)
        rw [hother₂ x hxc_ne hxv, hout₁ x hxc]
      have hfold : ∀ S : Finset V, S ⊆ C →
          ∃ g_S : V → ℕ, G.PebblingSteps g g_S ∧
            g_S v = g v + ∑ c ∈ S, hG.treeMaxPebbles r g c / 2 ∧
            ∀ x : V, x ≠ v → (∀ c ∈ S, x ∉ hG.sector r c) → g_S x = g x := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          intro _
          exact ⟨g, .refl _, by simp, fun _ _ _ ↦ rfl⟩
        | @insert c₀ S hc₀S ihS =>
          intro hSC
          have hc₀C : c₀ ∈ C := hSC (Finset.mem_insert_self c₀ S)
          have hchild₀ : hG.IsChild r v c₀ := (Set.Finite.mem_toFinset _).mp hc₀C
          obtain ⟨g_S, hreach_S, hv_S, hout_S⟩ :=
            ihS (Finset.Subset.trans (Finset.subset_insert c₀ S) hSC)
          have hcongr₀ : hG.treeMaxPebbles r g_S c₀ = hG.treeMaxPebbles r g c₀ := by
            refine hG.treeMaxPebbles_congr_sector fun x hx ↦ hout_S x ?_ fun c hcS ↦ ?_
            · rintro rfl
              exact hG.notMem_sector_of_isChild hchild₀ hx
            · have hchild_c : hG.IsChild r v c :=
                (Set.Finite.mem_toFinset _).mp (hSC (Finset.mem_insert_of_mem hcS))
              have hne : c₀ ≠ c := fun heq ↦ hc₀S (heq ▸ hcS)
              exact Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne hchild₀ hchild_c hne) hx
          obtain ⟨g', hreach', hv', hout'⟩ := hstep_child c₀ hc₀C g_S
          refine ⟨g', hreach_S.trans hreach', ?_, fun x hxv hx_all ↦ ?_⟩
          · rw [hv', hv_S, hcongr₀, Finset.sum_insert hc₀S, add_assoc,
              add_comm (∑ c ∈ S, hG.treeMaxPebbles r g c / 2)]
          · rw [hout' x hxv (hx_all c₀ (Finset.mem_insert_self c₀ S)),
              hout_S x hxv fun c hcS ↦ hx_all c (Finset.mem_insert_of_mem hcS)]
      obtain ⟨g_C, hreach_C, hv_C, hout_C⟩ := hfold C Finset.Subset.rfl
      refine ⟨g_C, hreach_C, ?_, fun x hx ↦ ?_⟩
      · rwa [hG.treeMaxPebbles_eq_toFinset r g v]
      · rw [hG.sector_eq_insert_biUnion_children r v] at hx
        simp only [Set.mem_insert_iff, Set.mem_iUnion, not_or, not_exists] at hx
        exact hout_C x hx.1 fun c hcC ↦ hx.2 c ((Set.Finite.mem_toFinset _).mp hcC)
  exact haux _ u rfl f

/-- Specializing subtree achievability to the root `r` yields a reachable configuration achieving
`hG.treeMaxPebbles r f r` pebbles at `r`. -/
theorem IsTree.exists_pebblingSteps_root_treeMaxPebbles (hG : G.IsTree) [Fintype V] (r : V)
    (f : V → ℕ) :
    ∃ f' : V → ℕ, G.PebblingSteps f f' ∧ f' r = hG.treeMaxPebbles r f r := by
  obtain ⟨f', hreach, hfr, -⟩ := hG.exists_pebblingSteps_treeMaxPebbles r f r
  exact ⟨f', hreach, hfr⟩

private lemma propagate_sector_le (hG : G.IsTree) [Fintype V] {r p : V} {f f' : V → ℕ}
    (hp : hG.treeMaxPebbles r f' p ≤ hG.treeMaxPebbles r f p)
    (hout : ∀ z : V, z ∉ hG.sector r p → f' z = f z) :
    hG.treeMaxPebbles r f' r ≤ hG.treeMaxPebbles r f r := by
  have haux : ∀ k : ℕ, ∀ u : V, Fintype.card V - G.dist r u = k →
      (u = p ∨ u ∉ hG.sector r p) →
      hG.treeMaxPebbles r f' u ≤ hG.treeMaxPebbles r f u := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro u hku hup
      rcases hup with rfl | hu_not
      · exact hp
      · rw [hG.treeMaxPebbles_eq_toFinset r f' u, hG.treeMaxPebbles_eq_toFinset r f u,
          hout u hu_not]
        refine Nat.add_le_add le_rfl (Finset.sum_le_sum fun c hc ↦ ?_)
        have hchild : hG.IsChild r u c := (Set.Finite.mem_toFinset _).mp hc
        have hlt : Fintype.card V - G.dist r c < k := hku ▸ child_measure_lt hG hchild
        have hcp : c = p ∨ c ∉ hG.sector r p := by
          by_cases hmem : c ∈ hG.sector r p
          · rw [IsTree.mem_sector_iff,
              hG.isAncestor_iff_eq_or_isAncestor_treeParent hchild.ne_root,
              hG.isAncestor_treeParent_of_isChild hchild] at hmem
            rcases hmem with rfl | hpu
            · exact Or.inl rfl
            · exact (hu_not hpu).elim
          · exact Or.inr hmem
        exact Nat.div_le_div_right (ih _ hlt c rfl hcp)
  have hr : r = p ∨ r ∉ hG.sector r p := by
    by_cases hmem : r ∈ hG.sector r p
    · exact Or.inl (hG.isAncestor_root_iff.mp hmem).symm
    · exact Or.inr hmem
  exact haux _ r rfl hr

private lemma propagate_sector_eq (hG : G.IsTree) [Fintype V] {r p : V} {f f' : V → ℕ}
    (hp : hG.treeMaxPebbles r f' p = hG.treeMaxPebbles r f p)
    (hout : ∀ z : V, z ∉ hG.sector r p → f' z = f z) :
    hG.treeMaxPebbles r f' r = hG.treeMaxPebbles r f r :=
  le_antisymm (propagate_sector_le hG hp.le hout)
    (propagate_sector_le hG hp.symm.le fun z hz ↦ (hout z hz).symm)

/-- Moving two pebbles from a child `x` to its parent `y` in `(G, r)` preserves
`hG.treeMaxPebbles r · r` with exact equality. -/
theorem IsTree.treeMaxPebbles_eq_of_isChild_step (hG : G.IsTree) [Fintype V] {r x y : V}
    {f f' : V → ℕ} (hxy : hG.IsChild r y x) (hfx : 2 ≤ f x) (hx' : f' x + 2 = f x)
    (hy' : f' y = f y + 1) (hother : ∀ z : V, z ≠ x → z ≠ y → f' z = f z) :
    hG.treeMaxPebbles r f' r = hG.treeMaxPebbles r f r := by
  classical
  have hx_sub : f' x = f x - 2 := by omega
  have hx_eq : hG.treeMaxPebbles r f' x = hG.treeMaxPebbles r f x - 2 := by
    rw [hG.treeMaxPebbles_eq_toFinset r f' x, hG.treeMaxPebbles_eq_toFinset r f x, hx_sub]
    have hsum : ∑ c ∈ (Set.toFinite (hG.children r x)).toFinset, hG.treeMaxPebbles r f' c / 2 =
        ∑ c ∈ (Set.toFinite (hG.children r x)).toFinset, hG.treeMaxPebbles r f c / 2 := by
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hxc : hG.IsChild r x c := (Set.Finite.mem_toFinset _).mp hc
      rw [hG.treeMaxPebbles_congr_sector (u := c) fun z hz ↦ hother z ?_ ?_]
      · rintro rfl; exact hG.notMem_sector_of_isChild hxc hz
      · rintro rfl
        exact hG.notMem_sector_of_isChild hxy (hG.isAncestor_trans hxc.isAncestor hz)
    rw [hsum]
    omega
  have hx_ge2 : 2 ≤ hG.treeMaxPebbles r f x := hfx.trans (hG.le_treeMaxPebbles r f x)
  have hy_eq : hG.treeMaxPebbles r f' y = hG.treeMaxPebbles r f y := by
    let Cy := (Set.toFinite (hG.children r y)).toFinset
    have hxCy : x ∈ Cy := (Set.Finite.mem_toFinset _).mpr hxy
    rw [hG.treeMaxPebbles_eq_toFinset r f' y, hG.treeMaxPebbles_eq_toFinset r f y,
      ← Finset.add_sum_erase _ _ hxCy, ← Finset.add_sum_erase Cy _ hxCy, hy', hx_eq]
    have hsib : ∑ c ∈ Cy.erase x, hG.treeMaxPebbles r f' c / 2 =
        ∑ c ∈ Cy.erase x, hG.treeMaxPebbles r f c / 2 := by
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      obtain ⟨hcx, hcCy⟩ := Finset.mem_erase.mp hc
      have hyc : hG.IsChild r y c := (Set.Finite.mem_toFinset _).mp hcCy
      rw [hG.treeMaxPebbles_congr_sector (u := c) fun z hz ↦ hother z ?_ ?_]
      · intro hzx; rw [hzx] at hz
        exact Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne hyc hxy hcx) hz
          (hG.self_mem_sector r x)
      · rintro rfl; exact hG.notMem_sector_of_isChild hyc hz
    rw [hsib]
    omega
  refine propagate_sector_eq hG hy_eq fun z hz ↦ hother z ?_ ?_
  · intro hzx; rw [hzx] at hz; exact hz hxy.isAncestor
  · intro hzy; rw [hzy] at hz; exact hz (hG.self_mem_sector r y)

/-- **Step Non-Increase**: under any elementary pebbling step `G.PebblingStep f f'` on a finite
tree `G` (whether child-to-parent or parent-to-child), `hG.treeMaxPebbles r f' r ≤
hG.treeMaxPebbles r f r`. -/
theorem IsTree.treeMaxPebbles_le_of_pebblingStep (hG : G.IsTree) [Fintype V] (r : V)
    {f f' : V → ℕ} (hstep : G.PebblingStep f f') :
    hG.treeMaxPebbles r f' r ≤ hG.treeMaxPebbles r f r := by
  classical
  obtain ⟨x, y, hadj, hfx, hx', hy', hother⟩ := hstep
  rcases (hG.adj_iff_isChild_or_isChild (o := r)).mp hadj with hyx | hxy
  · -- Parent-to-child step (`y` is a child of `x`)
    have hy_eq : hG.treeMaxPebbles r f' y = hG.treeMaxPebbles r f y + 1 := by
      rw [hG.treeMaxPebbles_eq_toFinset r f' y, hG.treeMaxPebbles_eq_toFinset r f y, hy']
      have hsum : ∑ c ∈ (Set.toFinite (hG.children r y)).toFinset, hG.treeMaxPebbles r f' c / 2 =
          ∑ c ∈ (Set.toFinite (hG.children r y)).toFinset, hG.treeMaxPebbles r f c / 2 := by
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hyc : hG.IsChild r y c := (Set.Finite.mem_toFinset _).mp hc
        rw [hG.treeMaxPebbles_congr_sector (u := c) fun z hz ↦ hother z ?_ ?_]
        · rintro rfl
          exact hG.notMem_sector_of_isChild hyx (hG.isAncestor_trans hyc.isAncestor hz)
        · rintro rfl; exact hG.notMem_sector_of_isChild hyc hz
      rw [hsum]
      omega
    have hx_le : hG.treeMaxPebbles r f' x ≤ hG.treeMaxPebbles r f x := by
      let Cx := (Set.toFinite (hG.children r x)).toFinset
      have hyCx : y ∈ Cx := (Set.Finite.mem_toFinset _).mpr hyx
      have hx_sub : f' x = f x - 2 := by omega
      rw [hG.treeMaxPebbles_eq_toFinset r f' x, hG.treeMaxPebbles_eq_toFinset r f x,
        ← Finset.add_sum_erase _ _ hyCx, ← Finset.add_sum_erase Cx _ hyCx, hx_sub, hy_eq]
      have hsib : ∑ c ∈ Cx.erase y, hG.treeMaxPebbles r f' c / 2 =
          ∑ c ∈ Cx.erase y, hG.treeMaxPebbles r f c / 2 := by
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        obtain ⟨hcy, hcCx⟩ := Finset.mem_erase.mp hc
        have hxc : hG.IsChild r x c := (Set.Finite.mem_toFinset _).mp hcCx
        rw [hG.treeMaxPebbles_congr_sector (u := c) fun z hz ↦ hother z ?_ ?_]
        · rintro rfl; exact hG.notMem_sector_of_isChild hxc hz
        · intro hzy; rw [hzy] at hz
          exact Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne hxc hyx hcy) hz
            (hG.self_mem_sector r y)
      rw [hsib]
      omega
    refine propagate_sector_le hG hx_le fun z hz ↦ hother z ?_ ?_
    · intro hzx; rw [hzx] at hz; exact hz (hG.self_mem_sector r x)
    · intro hzy; rw [hzy] at hz; exact hz hyx.isAncestor
  · -- Child-to-parent step (`x` is a child of `y`)
    exact (hG.treeMaxPebbles_eq_of_isChild_step hxy hfx hx' hy' hother).le

/-- Multi-step pebbling reachability on a finite tree never increases `hG.treeMaxPebbles r · r`. -/
theorem IsTree.treeMaxPebbles_le_of_pebblingSteps (hG : G.IsTree) [Fintype V] (r : V)
    {f f' : V → ℕ} (h : G.PebblingSteps f f') :
    hG.treeMaxPebbles r f' r ≤ hG.treeMaxPebbles r f r := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact (hG.treeMaxPebbles_le_of_pebblingStep r hstep).trans ih

/-- Along any reachability derivation `G.PebblingSteps f f'` on a finite tree, the number of
pebbles placed on the root `r` is at most `hG.treeMaxPebbles r f r`. -/
theorem IsTree.apply_root_le_treeMaxPebbles (hG : G.IsTree) [Fintype V] (r : V)
    {f f' : V → ℕ} (h : G.PebblingSteps f f') :
    f' r ≤ hG.treeMaxPebbles r f r :=
  (hG.le_treeMaxPebbles r f' r).trans (hG.treeMaxPebbles_le_of_pebblingSteps r h)

/-- `hG.treeMaxPebbles r f r` is the exact maximum number of pebbles achievable at `r` over all
configurations reachable from `f`. -/
theorem IsTree.isGreatest_pebblingSteps_root (hG : G.IsTree) [Fintype V] (r : V)
    (f : V → ℕ) :
    IsGreatest {m : ℕ | ∃ f' : V → ℕ, G.PebblingSteps f f' ∧ f' r = m}
      (hG.treeMaxPebbles r f r) :=
  ⟨hG.exists_pebblingSteps_root_treeMaxPebbles r f,
    fun _ ⟨_, hreach, hfr⟩ ↦ hfr ▸ hG.apply_root_le_treeMaxPebbles r hreach⟩

/-- At least `m` pebbles can be delivered to the root `r` of a finite tree `G` from `f` if and
only if `m ≤ hG.treeMaxPebbles r f r`. -/
theorem IsTree.exists_pebblingSteps_le_root_iff (hG : G.IsTree) [Fintype V] (r : V)
    (f : V → ℕ) (m : ℕ) :
    (∃ f' : V → ℕ, G.PebblingSteps f f' ∧ m ≤ f' r) ↔ m ≤ hG.treeMaxPebbles r f r := by
  constructor
  · rintro ⟨f', hreach, hm⟩
    exact hm.trans (hG.apply_root_le_treeMaxPebbles r hreach)
  · intro hm
    obtain ⟨f', hreach, hfr⟩ := hG.exists_pebblingSteps_root_treeMaxPebbles r f
    exact ⟨f', hreach, hfr ▸ hm⟩

/-- **Exact Root Solvability on Trees**: on a finite tree `G`, `r` is pebbling-reachable from `f`
if and only if `1 ≤ hG.treeMaxPebbles r f r`. -/
theorem IsTree.pebblingReachable_iff_one_le_treeMaxPebbles (hG : G.IsTree) [Fintype V] (r : V)
    (f : V → ℕ) :
    G.PebblingReachable f r ↔ 1 ≤ hG.treeMaxPebbles r f r := by
  rw [pebblingReachable_iff_exists]
  exact hG.exists_pebblingSteps_le_root_iff r f 1

/-- **Global Solvability on Trees**: on a finite tree `G`, `f` is pebbling-solvable on `G` if and
only if `1 ≤ hG.treeMaxPebbles r f r` for every root `r : V`. -/
theorem IsTree.isPebblingSolvable_iff_forall_one_le_treeMaxPebbles (hG : G.IsTree) [Fintype V]
    (f : V → ℕ) :
    G.IsPebblingSolvable f ↔ ∀ r : V, 1 ≤ hG.treeMaxPebbles r f r := by
  rw [isPebblingSolvable_iff_forall]
  exact forall_congr' fun r ↦ hG.pebblingReachable_iff_one_le_treeMaxPebbles r f

end AchievabilityAndOptimality

/-! ### 3. Optimal Pebbling Evaluations on Small Path Graphs and Weight Sharpness -/

section PathEvaluations

private lemma dist_pathGraph_eq {n : ℕ} (u v : Fin n) :
    (pathGraph n).dist u v = ((u.val : ℤ) - (v.val : ℤ)).natAbs := by
  have hn : 1 ≤ n := u.pos
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  have hwalk_le : ∀ {a b : Fin n} (p : (pathGraph n).Walk a b),
      ((a.val : ℤ) - (b.val : ℤ)).natAbs ≤ p.length := by
    intro a b p
    induction p with
    | nil => simp
    | @cons x y z hxy tail ih =>
      have hstep : x.val + 1 = y.val ∨ y.val + 1 = x.val := pathGraph_adj.mp hxy
      rw [Walk.length_cons]
      omega
  have hlower : ((u.val : ℤ) - (v.val : ℤ)).natAbs ≤ (pathGraph n).dist u v := by
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
    exact hp ▸ hwalk_le p
  have hwalk_up : ∀ (d : ℕ) (a b : Fin n), a.val + d = b.val →
      ∃ p : (pathGraph n).Walk a b, p.length = d := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      have heq : a = b := Fin.ext (by omega)
      subst heq
      exact ⟨.nil, rfl⟩
    | succ d ih =>
      intro a b hab
      let a' : Fin n := ⟨a.val + 1, by omega⟩
      have hadj : (pathGraph n).Adj a a' := pathGraph_adj.mpr (Or.inl rfl)
      obtain ⟨p, hp⟩ := ih a' b (by dsimp [a']; omega)
      exact ⟨.cons hadj p, by simp [hp]⟩
  have hupper : (pathGraph n).dist u v ≤ ((u.val : ℤ) - (v.val : ℤ)).natAbs := by
    rcases le_total u.val v.val with huv | hvu
    · obtain ⟨p, hp⟩ := hwalk_up (v.val - u.val) u v (by omega)
      exact (dist_le p).trans (by omega)
    · obtain ⟨p, hp⟩ := hwalk_up (u.val - v.val) v u (by omega)
      rw [dist_comm]
      exact (dist_le p).trans (by omega)
  exact le_antisymm hupper hlower

/-- Sharpness counterexample on `pathGraph 3`: the configuration `f = (1, 0, 1)` has Hurlbert--Chung
dyadic weight `1` at the center vertex `1`, yet its integer subtree accumulation is `0` and vertex
`1` is not pebbling-reachable from `f`. -/
theorem pebblingWeight_eq_one_and_not_pebblingReachable_pathGraph_three :
    let f : Fin 3 → ℕ := fun i ↦ if i = 1 then 0 else 1
    (pathGraph 3).pebblingWeight f 1 = 1 ∧
      (isTree_pathGraph_add_one 2).treeMaxPebbles 1 f 1 = 0 ∧
      ¬ (pathGraph 3).PebblingReachable f 1 := by
  intro f
  have hconn : (pathGraph 3).Connected := connected_pathGraph_add_one 2
  have hwt : (pathGraph 3).pebblingWeight f 1 = 1 := by
    rw [hconn.pebblingWeight_eq, Fin.sum_univ_three]
    have hd0 : (pathGraph 3).dist 0 1 = 1 := by rw [dist_pathGraph_eq]; decide
    have hd1 : (pathGraph 3).dist 1 1 = 0 := by simp
    have hd2 : (pathGraph 3).dist 2 1 = 1 := by rw [dist_pathGraph_eq]; decide
    rw [hd0, hd1, hd2]
    dsimp [f]
    norm_num
  have hnot : ¬ (pathGraph 3).PebblingReachable f 1 := by
    rw [pebblingReachable_iff_exists]
    rintro ⟨f', hreach, h1⟩
    have heq : f' = f := hreach.eq_of_forall_lt_two fun u ↦ by fin_cases u <;> decide
    rw [heq] at h1
    dsimp [f] at h1
    omega
  have htree : (isTree_pathGraph_add_one 2).treeMaxPebbles 1 f 1 = 0 := by
    by_contra hne
    exact hnot (((isTree_pathGraph_add_one 2).pebblingReachable_iff_one_le_treeMaxPebbles 1 f).mpr
      (by omega))
  exact ⟨hwt, htree, hnot⟩

/-- On the 1-vertex path graph `pathGraph 1`, `(pathGraph 1).optimalPebblingNumber = 1`. -/
theorem optimalPebblingNumber_pathGraph_one :
    (pathGraph 1).optimalPebblingNumber = 1 := by
  rw [Subsingleton.elim (pathGraph 1) ⊤, optimalPebblingNumber_top_of_unique]

/-- On the 2-vertex path graph `pathGraph 2`, `(pathGraph 2).optimalPebblingNumber = 2`. -/
@[simp]
theorem optimalPebblingNumber_pathGraph_two :
    (pathGraph 2).optimalPebblingNumber = 2 := by
  rw [pathGraph_two_eq_top, optimalPebblingNumber_top_of_nontrivial]

/-- On the 3-vertex path graph `pathGraph 3`, `(pathGraph 3).optimalPebblingNumber = 2`. -/
@[simp]
theorem optimalPebblingNumber_pathGraph_three :
    (pathGraph 3).optimalPebblingNumber = 2 := by
  have hlb : 2 ≤ (pathGraph 3).optimalPebblingNumber :=
    (optimalPebblingNumber_top_of_nontrivial (V := Fin 3)).symm.trans_le
      (optimalPebblingNumber_anti_graph le_top)
  refine le_antisymm ?_ hlb
  let f : Fin 3 → ℕ := fun i ↦ if i = 1 then 2 else 0
  have hf_tot : pebblingSize f = 2 := by decide
  have hf_peb : (pathGraph 3).IsPebblingSolvable f := by
    rw [isPebblingSolvable_iff_forall]
    intro w
    fin_cases w
    · have hadj : (pathGraph 3).Adj 1 0 := pathGraph_adj.mpr (Or.inr rfl)
      rw [pebblingReachable_iff_exists]
      exact ⟨pebblingMove f 1 0, PebblingSteps.single (pebblingStep_pebblingMove hadj (by decide)),
        by decide⟩
    · exact canReachTarget_of_le (by decide)
    · have hadj : (pathGraph 3).Adj 1 2 := pathGraph_adj.mpr (Or.inl rfl)
      rw [pebblingReachable_iff_exists]
      exact ⟨pebblingMove f 1 2, PebblingSteps.single (pebblingStep_pebblingMove hadj (by decide)),
        by decide⟩
  exact (optimalPebblingNumber_le_of_isPebblingSolvable hf_peb).trans_eq hf_tot

/-- On the 4-vertex path graph `pathGraph 4`, `(pathGraph 4).optimalPebblingNumber = 3`, realized
by `(0, 2, 1, 0)`. -/
@[simp]
theorem optimalPebblingNumber_pathGraph_four :
    (pathGraph 4).optimalPebblingNumber = 3 := by
  have hconn : (pathGraph 4).Connected := connected_pathGraph_add_one 3
  refine le_antisymm ?_ ?_
  · let f : Fin 4 → ℕ := fun i ↦ if i = 1 then 2 else if i = 2 then 1 else 0
    have hf_tot : pebblingSize f = 3 := by decide
    have hf_peb : (pathGraph 4).IsPebblingSolvable f := by
      rw [isPebblingSolvable_iff_forall]
      intro w
      fin_cases w
      · have hadj : (pathGraph 4).Adj 1 0 := pathGraph_adj.mpr (Or.inr rfl)
        rw [pebblingReachable_iff_exists]
        exact ⟨pebblingMove f 1 0,
          PebblingSteps.single (pebblingStep_pebblingMove hadj (by decide)), by decide⟩
      · exact canReachTarget_of_le (by decide)
      · exact canReachTarget_of_le (by decide)
      · have hadj₁₂ : (pathGraph 4).Adj 1 2 := pathGraph_adj.mpr (Or.inl rfl)
        have hadj₂₃ : (pathGraph 4).Adj 2 3 := pathGraph_adj.mpr (Or.inl rfl)
        let f₁ := pebblingMove f 1 2
        let f₂ := pebblingMove f₁ 2 3
        have hs₁ : (pathGraph 4).PebblingStep f f₁ := pebblingStep_pebblingMove hadj₁₂ (by decide)
        have hs₂ : (pathGraph 4).PebblingStep f₁ f₂ := pebblingStep_pebblingMove hadj₂₃ (by decide)
        rw [pebblingReachable_iff_exists]
        exact ⟨f₂, (PebblingSteps.single hs₁).tail hs₂, by decide⟩
    exact (optimalPebblingNumber_le_of_isPebblingSolvable hf_peb).trans_eq hf_tot
  · rw [le_optimalPebblingNumber_iff]
    intro f hf
    rw [isPebblingSolvable_iff_forall] at hf
    by_contra hlt
    have hsum : f 0 + f 1 + f 2 + f 3 ≤ 2 := by
      have : pebblingSize f = f 0 + f 1 + f 2 + f 3 := by
        rw [pebblingSize_def, Fin.sum_univ_four]
      omega
    by_cases hex2 : ∃ u : Fin 4, 2 ≤ f u
    · obtain ⟨u, hu⟩ := hex2
      have hd_eq :
          ∀ a b : Fin 4, (pathGraph 4).dist a b = ((a.val : ℤ) - (b.val : ℤ)).natAbs :=
        dist_pathGraph_eq
      have hu4 : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by fin_cases u <;> simp
      rcases hu4 with rfl | rfl | rfl | rfl
      · have hwt := (hf 3).one_le_pebblingWeight
        rw [hconn.pebblingWeight_eq, Fin.sum_univ_four] at hwt
        have hvals : f 0 = 2 ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 := by omega
        simp [hvals, hd_eq] at hwt
        norm_num at hwt
      · have hwt := (hf 3).one_le_pebblingWeight
        rw [hconn.pebblingWeight_eq, Fin.sum_univ_four] at hwt
        have hvals : f 0 = 0 ∧ f 1 = 2 ∧ f 2 = 0 ∧ f 3 = 0 := by omega
        simp [hvals, hd_eq] at hwt
        norm_num at hwt
      · have hwt := (hf 0).one_le_pebblingWeight
        rw [hconn.pebblingWeight_eq, Fin.sum_univ_four] at hwt
        have hvals : f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 2 ∧ f 3 = 0 := by omega
        simp [hvals, hd_eq] at hwt
        norm_num at hwt
      · have hwt := (hf 0).one_le_pebblingWeight
        rw [hconn.pebblingWeight_eq, Fin.sum_univ_four] at hwt
        have hvals : f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 2 := by omega
        simp [hvals, hd_eq] at hwt
        norm_num at hwt
    · push Not at hex2
      have hall1 : ∀ w : Fin 4, 1 ≤ f w := fun w ↦ by
        obtain ⟨f', hreach, h1⟩ := pebblingReachable_iff_exists.mp (hf w)
        rwa [hreach.eq_of_forall_lt_two hex2] at h1
      have h0 := hall1 0
      have h1 := hall1 1
      have h2 := hall1 2
      have h3 := hall1 3
      omega

end PathEvaluations

end SimpleGraph
