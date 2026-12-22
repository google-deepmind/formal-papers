/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphPebbling.WeightMethod

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Chung's Rooted Tree Pebbling Theorem

This module proves Chung's exact formula for the rooted pebbling number of a finite tree:

1. **Monotone tree pebbling potential (`SimpleGraph.pebbleVal`)**: defines the recursive upward
   potential `pebbleVal` on a finite rooted tree `(T, r)`, proves it never increases at the root
   under arbitrary pebbling moves (`SimpleGraph.pebbleVal_le_of_pebblingStep`,
   `SimpleGraph.pebbleVal_le_of_pebblingSteps`), and establishes the exact reachability
   characterization `SimpleGraph.pebblingReachable_iff_one_le_pebbleVal`.
2. **Rooted path partitions (`SimpleGraph.RootedPathPartition`)**: defines partitions of `T.edgeSet`
   into edge-disjoint downward simple paths and proves the lower bound
   `SimpleGraph.sum_two_pow_sub_one_add_one_le_rootPebblingNumber` for any rooted path partition.
3. **Greedy partitions and Chung's formula (`SimpleGraph.IsGreedyRootedPathPartition`,
   `SimpleGraph.exists_greedyRootedPathPartition`, `SimpleGraph.rootPebblingNumber_tree_eq`)**:
   proves that every finite rooted tree admits a greedy rooted path partition and computes
   `T.rootPebblingNumber r = ∑ i, (2 ^ (P.path i).length - 1) + 1` via Hurlbert's tree strategies,
   illustrated by a sharpness witness on the 5-vertex broom tree
   (`SimpleGraph.broomTree_rootPebblingNumber_witness`).

## References

* Lingwen Li, *Applying Hurlbert's Linear Optimization Technique to Establish Bounds on Pebbling
  Numbers*, arXiv:2509.11024 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

variable {V : Type*}

/-! ## Monotone tree pebbling potential -/

private lemma dist_lt_card_of_isTree [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r u : V) :
    T.dist r u < Fintype.card V := by
  classical
  have hlen : (hT.uniquePath r u).support.length = T.dist r u + 1 := by
    rw [Walk.length_support, hT.uniquePath_length_eq_dist]
  have hcard : (hT.uniquePath r u).support.length ≤ Fintype.card V := by
    rw [← List.toFinset_card_of_nodup (hT.uniquePath_isPath r u).support_nodup]
    exact Finset.card_le_univ _
  omega

private lemma tree_child_measure_lt [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {r u c : V}
    (hc : hT.IsChild r u c) : Fintype.card V - T.dist r c < Fintype.card V - T.dist r u := by
  have h1 := hc.vertexLength_eq; have h2 := dist_lt_card_of_isTree hT r c
  rw [vertexLength_def, vertexLength_def] at h1
  omega

private lemma tree_dist_triangle {T : SimpleGraph V} (hT : T.IsTree) (a b c : V) :
    T.dist a c ≤ T.dist a b + T.dist b c := by
  simpa [← hT.uniquePath_length_eq_dist, Walk.length_append] using
    T.dist_le ((hT.uniquePath a b).append (hT.uniquePath b c))

private lemma isAncestor_of_mem_uniquePath {T : SimpleGraph V} (hT : T.IsTree) {r a b x : V}
    (hab : hT.IsAncestor r a b) (hx : x ∈ (hT.uniquePath a b).support) :
    hT.IsAncestor r a x ∧ hT.IsAncestor r x b := by
  have h_ab := hT.isAncestor_iff_dist_add_dist_eq.mp hab
  have h_axb := hT.dist_add_dist_eq_of_mem_uniquePath_support hx
  have h_rxb : x ∈ (hT.uniquePath r b).support := by
    rw [← hT.uniquePath_append_of_mem_support hab, Walk.mem_support_append_iff]
    exact Or.inr hx
  have h_rxb_dist := hT.dist_add_dist_eq_of_mem_uniquePath_support h_rxb
  have h_tri1 := tree_dist_triangle hT r a x
  have h_tri2 := tree_dist_triangle hT a x b
  exact ⟨hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega), h_rxb⟩

/-- Recursive upward pebbling potential at vertex `u` in a finite rooted tree `(T, r)`:
`D u + ∑ c ∈ hT.childrenFinset r u, pebbleVal hT r D c / 2`. -/
noncomputable def pebbleVal [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (D : V → ℕ) (u : V) : ℕ :=
  D u + ∑ c : V,
    @dite ℕ (hT.IsChild r u c) (Classical.propDecidable _)
      (fun _hc ↦ pebbleVal hT r D c / 2) (fun _ ↦ 0)
termination_by Fintype.card V - T.dist r u
decreasing_by exact tree_child_measure_lt hT _hc

/-- Unfolding equation for `pebbleVal` as a sum over all vertices. -/
theorem pebbleVal_eq_sum [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V) (D : V → ℕ)
    (u : V) :
    pebbleVal hT r D u =
      D u + ∑ c : V, @ite ℕ (hT.IsChild r u c) (Classical.propDecidable _)
        (pebbleVal hT r D c / 2) 0 := by
  rw [pebbleVal]; congr 1

/-- Unfolding equation for `pebbleVal` as a sum over `hT.childrenFinset r u`. -/
theorem pebbleVal_eq [Fintype V] {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) (r : V)
    (D : V → ℕ) (u : V) :
    pebbleVal hT r D u = D u + ∑ c ∈ hT.childrenFinset r u, pebbleVal hT r D c / 2 := by
  classical
  rw [pebbleVal_eq_sum, ← Finset.sum_filter]; congr 1
  refine Finset.sum_congr (by ext c; simp [hT.mem_childrenFinset_iff]) fun _ _ ↦ rfl

private lemma sum_ite_isChild_div_le {T : SimpleGraph V} (hT : T.IsTree) (r u : V)
    (f g : V → ℕ) (s : Finset V) (h : ∀ c ∈ s, hT.IsChild r u c → f c ≤ g c) :
    (∑ c ∈ s, @ite ℕ (hT.IsChild r u c) (Classical.propDecidable _) (f c / 2) 0) ≤
      ∑ c ∈ s, @ite ℕ (hT.IsChild r u c) (Classical.propDecidable _) (g c / 2) 0 := by
  classical
  refine Finset.sum_le_sum fun c hc_mem ↦ ?_
  by_cases hc : hT.IsChild r u c
  · simp [hc, Nat.div_le_div_right (h c hc_mem hc)]
  · simp [hc]

/-- `pebbleVal` is monotone in the pebble configuration. -/
theorem pebbleVal_mono_config [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    {D₁ D₂ : V → ℕ} (hle : D₁ ≤ D₂) (u : V) :
    pebbleVal hT r D₁ u ≤ pebbleVal hT r D₂ u := by
  have haux : ∀ m u, Fintype.card V - T.dist r u = m →
      pebbleVal hT r D₁ u ≤ pebbleVal hT r D₂ u := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro u hm
      rw [pebbleVal_eq_sum, pebbleVal_eq_sum]
      exact Nat.add_le_add (hle u) (sum_ite_isChild_div_le hT r u _ _ Finset.univ
        fun c _ hc ↦ ih _ (hm ▸ tree_child_measure_lt hT hc) c rfl)
  exact haux _ u rfl

private lemma pebbleVal_step_up [Fintype V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) {D₁ D₂ : V → ℕ} {a b : V} (hab : hT.IsChild r b a) (ha : 2 ≤ D₁ a)
    (hD₂ : D₂ = pebblingMove D₁ a b) :
    ∀ u : V, (if u = a then pebbleVal hT r D₂ u + 2 else pebbleVal hT r D₂ u) ≤
      pebbleVal hT r D₁ u := by
  classical
  subst hD₂
  have hne : a ≠ b := hab.ne.symm
  have haux : ∀ m u, Fintype.card V - T.dist r u = m →
      (if u = a then pebbleVal hT r (pebblingMove D₁ a b) u + 2 else
        pebbleVal hT r (pebblingMove D₁ a b) u) ≤ pebbleVal hT r D₁ u := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro u hm
      have hchild : ∀ c ∈ Finset.univ, hT.IsChild r u c →
          pebbleVal hT r (pebblingMove D₁ a b) c ≤ pebbleVal hT r D₁ c := fun c _ hc ↦ by
        have hih := ih _ (hm ▸ tree_child_measure_lt hT hc) c rfl
        split_ifs at hih <;> omega
      have hsum_le := sum_ite_isChild_div_le hT r u _ _ Finset.univ hchild
      by_cases hua : u = a
      · subst hua
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, pebbleVal_eq_sum, pebbleVal_eq_sum,
          pebblingMove_apply_source D₁ hne]
        omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hua]
        by_cases hub : u = b
        · subst hub
          rw [pebbleVal_eq_sum, pebbleVal_eq_sum, pebblingMove_apply_target,
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
          have hiha := ih _ (hm ▸ tree_child_measure_lt hT hab) a rfl
          simp only [ite_true] at hiha
          have hrest := sum_ite_isChild_div_le hT r u _ _ (Finset.univ.erase a)
            (fun c _ _ ↦ hchild c (Finset.mem_univ c) ‹_›)
          simp only [hab, ite_true] at hrest ⊢
          omega
        · rw [pebbleVal_eq_sum, pebbleVal_eq_sum, pebblingMove_apply_of_ne D₁ hua hub]
          omega
  exact fun u ↦ haux _ u rfl

private lemma pebbleVal_step_down [Fintype V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) {D₁ D₂ : V → ℕ} {a b : V} (hab : hT.IsChild r a b) (ha : 2 ≤ D₁ a)
    (hD₂ : D₂ = pebblingMove D₁ a b) :
    ∀ u : V, pebbleVal hT r D₂ u ≤ pebbleVal hT r D₁ u + if u = b then 1 else 0 := by
  classical
  subst hD₂
  have hne : a ≠ b := hab.ne
  have haux : ∀ m u, Fintype.card V - T.dist r u = m →
      pebbleVal hT r (pebblingMove D₁ a b) u ≤ pebbleVal hT r D₁ u + if u = b then 1 else 0 := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro u hm
      have hchild_ne : ∀ c, hT.IsChild r u c → c ≠ b →
          pebbleVal hT r (pebblingMove D₁ a b) c ≤ pebbleVal hT r D₁ c := fun c hc hcb ↦ by
        simpa [hcb] using ih _ (hm ▸ tree_child_measure_lt hT hc) c rfl
      by_cases hub : u = b
      · subst hub
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, pebbleVal_eq_sum, pebbleVal_eq_sum,
          pebblingMove_apply_target]
        have hsum := sum_ite_isChild_div_le hT r u _ _ Finset.univ
          fun c _ hc ↦ hchild_ne c hc hc.ne.symm
        omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hub, add_zero]
        by_cases hua : u = a
        · subst hua
          rw [pebbleVal_eq_sum, pebbleVal_eq_sum, pebblingMove_apply_source D₁ hne,
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b),
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
          have hihb := ih _ (hm ▸ tree_child_measure_lt hT hab) b rfl
          simp only [ite_true] at hihb
          have hrest := sum_ite_isChild_div_le hT r u _ _ (Finset.univ.erase b)
            fun c hm hc ↦ hchild_ne c hc (Finset.ne_of_mem_erase hm)
          simp only [hab, ite_true] at hrest ⊢
          omega
        · rw [pebbleVal_eq_sum, pebbleVal_eq_sum, pebblingMove_apply_of_ne D₁ hua hub]
          have hsum := sum_ite_isChild_div_le hT r u _ _ Finset.univ fun c _ hc ↦
            hchild_ne c hc fun h ↦ hua (hc.unique_parent (h ▸ hab))
          omega
  exact fun u ↦ haux _ u rfl

/-- No single pebbling step in a tree `T` increases the potential `pebbleVal` at the root `r`. -/
theorem pebbleVal_le_of_pebblingStep [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    {D₁ D₂ : V → ℕ} (hs : T.PebblingStep D₁ D₂) :
    pebbleVal hT r D₂ r ≤ pebbleVal hT r D₁ r := by
  classical
  obtain ⟨a, b, hadj, ha, hD₂⟩ := pebblingStep_iff_exists_pebblingMove.mp hs
  rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with hab | hba
  · simpa [hab.ne_root.symm] using pebbleVal_step_down hT r hab ha hD₂ r
  · simpa [hba.ne_root.symm] using pebbleVal_step_up hT r hba ha hD₂ r

/-- Multi-step pebbling sequences in a tree `T` never increase `pebbleVal` at the root `r`. -/
theorem pebbleVal_le_of_pebblingSteps [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    {D₁ D₂ : V → ℕ} (hr : T.PebblingSteps D₁ D₂) :
    pebbleVal hT r D₂ r ≤ pebbleVal hT r D₁ r := by
  rw [pebblingSteps_def] at hr
  induction hr with
  | refl => exact le_rfl
  | tail _ hs ih => exact le_trans (pebbleVal_le_of_pebblingStep hT r hs) ih

private lemma pebblingSteps_transfer_children {T : SimpleGraph V} {u : V} (s : Finset V)
    (g A : V → ℕ) (hu : u ∉ s) (hadj : ∀ c ∈ s, T.Adj c u) (hbound : ∀ c ∈ s, 2 * g c ≤ A c) :
    ∃ A', T.PebblingSteps A A' ∧ A u + ∑ c ∈ s, g c ≤ A' u := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty => exact ⟨A, PebblingSteps.refl A, by simp⟩
  | @insert c₀ s hc₀ ih =>
    obtain ⟨A₁, hr₁, _, hAu₁, hother⟩ := PebblingSteps.transfer_mul
      (hadj c₀ (Finset.mem_insert_self _ _)) (g c₀) (hbound c₀ (Finset.mem_insert_self _ _))
    have hu' : u ∉ s := fun h ↦ hu (Finset.mem_insert_of_mem h)
    have hbound' : ∀ c ∈ s, 2 * g c ≤ A₁ c := fun c hc ↦ by
      rw [hother c (fun h ↦ hc₀ (h ▸ hc)) (fun h ↦ hu' (h ▸ hc))]
      exact hbound c (Finset.mem_insert_of_mem hc)
    obtain ⟨A', hr', hAu'⟩ := ih A₁ hu' (fun c hc ↦ hadj c (Finset.mem_insert_of_mem hc)) hbound'
    rw [Finset.sum_insert hc₀]
    exact ⟨A', hr₁.trans hr', by omega⟩

private lemma pebbleVal_reach_sector [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (D : V → ℕ) :
    ∀ u : V, ∃ D', T.PebblingSteps (fun x ↦ @ite ℕ (hT.IsAncestor r u x)
        (Classical.propDecidable _) (D x) 0) D' ∧ pebbleVal hT r D u ≤ D' u := by
  classical
  let Dsec : V → V → ℕ := fun u x ↦ if hT.IsAncestor r u x then D x else 0
  have haux : ∀ m u, Fintype.card V - T.dist r u = m →
      ∃ D', T.PebblingSteps (Dsec u) D' ∧ pebbleVal hT r D u ≤ D' u := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro u hm
      let children := Finset.univ.filter (hT.IsChild r u)
      have hsec_eq : Dsec u =
          fun x ↦ pebblingSingleStack u (D u) x + ∑ c ∈ children, Dsec c x := by
        funext x
        dsimp only [Dsec]
        by_cases hanc : hT.IsAncestor r u x
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hanc h]
          by_cases hxu : x = u
          · subst hxu
            have hsum0 : ∑ c ∈ children, (if hT.IsAncestor r c x then D x else 0) = 0 :=
              Finset.sum_eq_zero fun c hc ↦ ite_eq_right_iff.mpr fun h ↦
                absurd h (hT.notMem_sector_of_isChild (Finset.mem_filter.mp hc).2)
            simp [hsum0]
          · rw [pebblingSingleStack_of_ne (D u) hxu, zero_add]
            obtain ⟨c₀, ⟨hc₀_child, hc₀_anc⟩, hc₀_uniq⟩ :=
              (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := u) (v := x)).mp ⟨hanc, hxu⟩
            rw [Finset.sum_eq_single c₀]
            · simp [show hT.IsAncestor r c₀ x from hc₀_anc]
            · intro c hc hcc₀
              have hne : ¬ hT.IsAncestor r c x := fun hcx ↦
                hcc₀ (hc₀_uniq c ⟨(Finset.mem_filter.mp hc).2, hcx⟩)
              simp [hne]
            · intro hno; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₀_child⟩) hno
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hanc]
          have hxu : x ≠ u := by rintro rfl; exact hanc (hT.isAncestor_refl r x)
          rw [pebblingSingleStack_of_ne (D u) hxu, zero_add]
          refine (Finset.sum_eq_zero fun c hc ↦ ?_).symm
          have hca : ¬ hT.IsAncestor r c x := fun hcx ↦
            hanc (hT.isAncestor_trans (Finset.mem_filter.mp hc).2.isAncestor hcx)
          simp [hca]
      choose Dc hreachc hboundc using fun c (hc : c ∈ children) ↦
        ih _ (hm ▸ tree_child_measure_lt hT (Finset.mem_filter.mp hc).2) c rfl
      let Dc' : V → V → ℕ := fun c ↦ if hc : c ∈ children then Dc c hc else Dsec c
      have hreach_sum : T.PebblingSteps (fun x ↦ ∑ c ∈ children, Dsec c x)
          (fun x ↦ ∑ c ∈ children, Dc' c x) :=
        PebblingSteps.finset_sum children fun c hc ↦ by
          have hEq : Dc' c = Dc c hc := dite_eq_left hc
          exact hEq ▸ hreachc c hc
      let A : V → ℕ := fun x ↦ pebblingSingleStack u (D u) x + ∑ c ∈ children, Dc' c x
      have hreach_A : T.PebblingSteps (Dsec u) A :=
        hsec_eq ▸ hreach_sum.add_left (pebblingSingleStack u (D u))
      have hu_nmem : u ∉ children := fun h ↦ (Finset.mem_filter.mp h).2.ne rfl
      have hadj : ∀ c ∈ children, T.Adj c u := fun c hc ↦ (Finset.mem_filter.mp hc).2.adj.symm
      have hbound : ∀ c ∈ children, 2 * (pebbleVal hT r D c / 2) ≤ A c := fun c hc ↦ by
        have h2 : pebbleVal hT r D c ≤ (Dc c hc) c := hboundc c hc
        have h3 : (Dc c hc) c ≤ A c := by
          dsimp only [A]
          rw [show (Dc c hc) c = Dc' c c by simp [Dc', hc]]
          have hsingle := Finset.single_le_sum (f := fun c' ↦ Dc' c' c)
            (fun _ _ ↦ Nat.zero_le _) hc
          omega
        omega
      obtain ⟨A', hreach_A', hAu'⟩ := pebblingSteps_transfer_children children
        (fun c ↦ pebbleVal hT r D c / 2) A hu_nmem hadj hbound
      have hAu_ge : D u ≤ A u := by simp [A]
      have hsum_eq : ∑ c ∈ children, pebbleVal hT r D c / 2 =
          ∑ c : V, if hT.IsChild r u c then pebbleVal hT r D c / 2 else 0 := by
        rw [← Finset.sum_filter]
      refine ⟨A', hreach_A.trans hreach_A', ?_⟩
      rw [pebbleVal_eq_sum]
      omega
  intro u; simpa [Dsec] using haux _ u rfl

/-- Exact tree reachability characterization: on a finite rooted tree `(T, r)`, root `r` is
`1`-reachable from `D` iff `1 ≤ pebbleVal hT r D r`. -/
theorem pebblingReachable_iff_one_le_pebbleVal [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) (D : V → ℕ) :
    T.PebblingReachable D r ↔ 1 ≤ pebbleVal hT r D r := by
  classical
  rw [pebblingReachable_iff_exists]; constructor
  · rintro ⟨D', hreach, hDr⟩
    have hle := pebbleVal_le_of_pebblingSteps hT r hreach
    rw [pebbleVal_eq_sum] at hle
    omega
  · intro h1
    obtain ⟨D', hreach, hDr⟩ := pebbleVal_reach_sector hT r D r
    have hsec : (fun x ↦ @ite ℕ (hT.IsAncestor r r x) (Classical.propDecidable _) (D x) 0) = D :=
      funext fun x ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hT.isAncestor_root r x) h
    exact ⟨D', hsec ▸ hreach, h1.trans hDr⟩

/-! ## Rooted path partitions and lower bound -/

private lemma walk_penultimate_spec {T : SimpleGraph V} :
    ∀ {a b : V} (q : T.Walk a b), ¬ q.Nil →
      q.penultimate ∈ q.support ∧ s(q.penultimate, b) ∈ q.edges
  | _, _, .nil, h => by simp at h
  | _, _, .cons _ .nil, _ => by simp [Walk.penultimate]
  | _, _, .cons hxy (.cons hyz tail), _ => by
    obtain ⟨hsupp, hedge⟩ := walk_penultimate_spec (Walk.cons hyz tail) (by simp)
    exact ⟨Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ hsupp, List.mem_cons_of_mem _ hedge⟩

private lemma mem_uniquePath_edgeSet_of_ne {T : SimpleGraph V} (hT : T.IsTree) {r a b v : V}
    (hab : hT.IsAncestor r a b) (hv : v ∈ (hT.uniquePath a b).support) (hva : v ≠ a) :
    s(hT.treeParent r v, v) ∈ (hT.uniquePath a b).edgeSet := by
  classical
  let p := hT.uniquePath a b
  let q := p.takeUntil v hv
  have hq_not_nil : ¬ q.Nil := Walk.not_nil_of_ne hva.symm
  let w := q.penultimate
  have hadj : T.Adj w v := q.adj_penultimate hq_not_nil
  obtain ⟨hw_q, hw_edge⟩ := walk_penultimate_spec q hq_not_nil
  have hanc_a : hT.IsAncestor r a v := (isAncestor_of_mem_uniquePath hT hab hv).1
  have hq_eq : q = hT.uniquePath a v :=
    hT.uniquePath_eq_of_isPath ((hT.uniquePath_isPath a b).takeUntil hv)
  have hw_anc_v : w ∈ (hT.uniquePath r v).support := by
    rw [← hT.uniquePath_append_of_mem_support hanc_a]
    exact (Walk.mem_support_append_iff _ _).mpr (Or.inr (hq_eq ▸ hw_q))
  have hw_eq : w = hT.treeParent r v :=
    (hT.isAncestor_treeParent_of_isChild ⟨hadj, hw_anc_v⟩).symm
  have hedge_sub : q.edgeSet ⊆ p.edgeSet := by
    rw [← Walk.take_spec p hv, Walk.edgeSet_append]; exact Set.subset_union_left
  exact hw_eq ▸ hedge_sub (Walk.mem_edgeSet.mpr hw_edge)

/-- A decomposition of the edge set of `T` into `numPaths` edge-disjoint downward simple paths
`top i ↝ bot i` relative to root `r`. -/
structure RootedPathPartition (T : SimpleGraph V) (r : V) where
  /-- Number of paths in the partition. -/
  numPaths : ℕ
  /-- Top (root-closest) endpoint of the `i`-th path. -/
  top : Fin numPaths → V
  /-- Bottom (root-farthest) endpoint of the `i`-th path. -/
  bot : Fin numPaths → V
  /-- The `i`-th downward walk from `top i` to `bot i`. -/
  path : ∀ i : Fin numPaths, T.Walk (top i) (bot i)
  /-- Each walk is a simple path. -/
  isPath : ∀ i, (path i).IsPath
  /-- Each path contains at least one edge. -/
  one_le_length : ∀ i, 1 ≤ (path i).length
  /-- Each path descends monotonically from `r` in graph distance. -/
  dist_add_length : ∀ i, T.dist r (top i) + (path i).length = T.dist r (bot i)
  /-- Distinct paths have disjoint edge sets. -/
  edgeSet_disjoint : Pairwise fun i j ↦ Disjoint (path i).edgeSet (path j).edgeSet
  /-- The paths cover all edges of `T`. -/
  iUnion_edgeSet : (⋃ i : Fin numPaths, (path i).edgeSet) = T.edgeSet

namespace RootedPathPartition

theorem path_eq_uniquePath {T : SimpleGraph V} {r : V} (hT : T.IsTree)
    (P : T.RootedPathPartition r) (i : Fin P.numPaths) :
    P.path i = hT.uniquePath (P.top i) (P.bot i) :=
  hT.uniquePath_eq_of_isPath (P.isPath i)

theorem top_isAncestor_bot {T : SimpleGraph V} {r : V} (hT : T.IsTree)
    (P : T.RootedPathPartition r) (i : Fin P.numPaths) :
    hT.IsAncestor r (P.top i) (P.bot i) := by
  rw [hT.isAncestor_iff_dist_add_dist_eq, ← hT.uniquePath_length_eq_dist (P.top i) (P.bot i),
    ← P.path_eq_uniquePath hT i]
  exact P.dist_add_length i

theorem uniquePath_bot_eq_append {T : SimpleGraph V} {r : V} (hT : T.IsTree)
    (P : T.RootedPathPartition r) (i : Fin P.numPaths) :
    (hT.uniquePath r (P.top i)).append (P.path i) = hT.uniquePath r (P.bot i) := by
  rw [P.path_eq_uniquePath hT i]
  exact hT.uniquePath_append_of_mem_support (P.top_isAncestor_bot hT i)

theorem mem_support_dist_eq {T : SimpleGraph V} {r : V} (hT : T.IsTree)
    (P : T.RootedPathPartition r) {i : Fin P.numPaths} {v : V} (hv : v ∈ (P.path i).support) :
    T.dist r (P.top i) + T.dist (P.top i) v = T.dist r v ∧ T.dist r v ≤ T.dist r (P.bot i) := by
  have hv_up : v ∈ (hT.uniquePath (P.top i) (P.bot i)).support :=
    P.path_eq_uniquePath hT i ▸ hv
  have hv_bot : v ∈ (hT.uniquePath r (P.bot i)).support := by
    rw [← P.uniquePath_bot_eq_append hT i, Walk.mem_support_append_iff]
    exact Or.inr hv
  have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hv_up
  have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hv_bot
  have h3 := hT.isAncestor_iff_dist_add_dist_eq.mp (P.top_isAncestor_bot hT i)
  omega

theorem mem_support_isAncestor_top {T : SimpleGraph V} {r : V} (hT : T.IsTree)
    (P : T.RootedPathPartition r) {i : Fin P.numPaths} {v : V} (hv : v ∈ (P.path i).support) :
    hT.IsAncestor r (P.top i) v ∧ hT.IsAncestor r v (P.bot i) := by
  refine ⟨hT.isAncestor_iff_dist_add_dist_eq.mpr (P.mem_support_dist_eq hT hv).1, ?_⟩
  rw [IsTree.isAncestor_def, ← P.uniquePath_bot_eq_append hT i]
  exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hv)

theorem parent_edge_mem_edgeSet_iff {T : SimpleGraph V} {r : V} (hT : T.IsTree)
    (P : T.RootedPathPartition r) {v : V} (hv : v ≠ r) (i : Fin P.numPaths) :
    s(hT.treeParent r v, v) ∈ (P.path i).edgeSet ↔ v ∈ (P.path i).support ∧ v ≠ P.top i := by
  constructor
  · intro he
    rw [Walk.mem_edgeSet] at he; have hp := (P.path i).fst_mem_support_of_mem_edges he
    have hv_mem := (P.path i).snd_mem_support_of_mem_edges he
    refine ⟨hv_mem, fun htop ↦ ?_⟩
    have hdist_p := (P.mem_support_dist_eq hT hp).1
    have hlen := hT.vertexLength_treeParent_add_one hv
    rw [vertexLength_def, vertexLength_def] at hlen
    have hv_eq : T.dist r (P.top i) = T.dist r v := congrArg (T.dist r) htop.symm
    omega
  · rintro ⟨hv_mem, hne_top⟩
    rw [P.path_eq_uniquePath hT i] at hv_mem ⊢
    exact mem_uniquePath_edgeSet_of_ne hT (P.top_isAncestor_bot hT i) hv_mem hne_top

theorem existsUnique_path_of_ne_root {T : SimpleGraph V} {r : V} (hT : T.IsTree)
    (P : T.RootedPathPartition r) {v : V} (hv : v ≠ r) :
    ∃! i : Fin P.numPaths, v ∈ (P.path i).support ∧ v ≠ P.top i := by
  have hedge : s(hT.treeParent r v, v) ∈ T.edgeSet := (T.mem_edgeSet).mpr (hT.adj_treeParent hv)
  rw [← P.iUnion_edgeSet, Set.mem_iUnion] at hedge; obtain ⟨i, hi⟩ := hedge
  refine ⟨i, (P.parent_edge_mem_edgeSet_iff hT hv i).mp hi, fun j hj ↦ ?_⟩
  have hj' := (P.parent_edge_mem_edgeSet_iff hT hv j).mpr hj; by_contra hji
  exact Set.disjoint_left.mp (P.edgeSet_disjoint hji) hj' hi

theorem bot_ne_root {T : SimpleGraph V} {r : V}
    (P : T.RootedPathPartition r) (i : Fin P.numPaths) : P.bot i ≠ r := fun hr ↦ by
  have h1 := P.one_le_length i; have h2 := P.dist_add_length i
  have h3 : T.dist r (P.bot i) = 0 := by rw [hr, dist_self]
  omega

theorem bot_ne_top {T : SimpleGraph V} {r : V}
    (P : T.RootedPathPartition r) (i : Fin P.numPaths) : P.bot i ≠ P.top i := fun heq ↦ by
  have h1 := P.one_le_length i; have h2 := P.dist_add_length i
  have h3 : T.dist r (P.bot i) = T.dist r (P.top i) := congrArg (T.dist r) heq
  omega

theorem bot_injective {T : SimpleGraph V} {r : V} (hT : T.IsTree)
    (P : T.RootedPathPartition r) : Function.Injective P.bot := fun i j hij ↦ by
  have hi : P.bot i ∈ (P.path i).support ∧ P.bot i ≠ P.top i :=
    ⟨(P.path i).end_mem_support, P.bot_ne_top i⟩
  have hj : P.bot i ∈ (P.path j).support ∧ P.bot i ≠ P.top j :=
    ⟨by rw [hij]; exact (P.path j).end_mem_support, by rw [hij]; exact P.bot_ne_top j⟩
  obtain ⟨_, _, huniq⟩ := P.existsUnique_path_of_ne_root hT (P.bot_ne_root i)
  exact (huniq i hi).trans (huniq j hj).symm

end RootedPathPartition

private lemma two_pow_succ_sub_one_div_two (d : ℕ) : (2 ^ (d + 1) - 1) / 2 = 2 ^ d - 1 := by
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow; rw [pow_succ']; omega

/-- Lower bound for an arbitrary rooted path partition `P` of `(T, r)`:
`∑ i, (2 ^ (P.path i).length - 1) + 1 ≤ T.rootPebblingNumber r`. -/
theorem sum_two_pow_sub_one_add_one_le_rootPebblingNumber [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : V} (P : T.RootedPathPartition r) :
    ((∑ i : Fin P.numPaths, (2 ^ (P.path i).length - 1) + 1 : ℕ) : ℕ∞) ≤
      T.rootPebblingNumber r := by
  classical
  let C : V → ℕ := fun v ↦
    ∑ i : Fin P.numPaths, pebblingSingleStack (P.bot i) (2 ^ (P.path i).length - 1) v
  have hcnt : pebblingSize C = ∑ i : Fin P.numPaths, (2 ^ (P.path i).length - 1) := by
    dsimp only [C]; rw [pebblingSize_finset_sum]; simp
  have hC_bot : ∀ i : Fin P.numPaths, C (P.bot i) = 2 ^ (P.path i).length - 1 := fun i ↦ by
    dsimp only [C]; rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      exact pebblingSingleStack_of_ne _ fun h ↦ hji (P.bot_injective hT h).symm
    · intro h; exact absurd (Finset.mem_univ i) h
  have hC_nbot : ∀ u : V, (∀ i : Fin P.numPaths, u ≠ P.bot i) → C u = 0 := fun u hu ↦
    Finset.sum_eq_zero fun i _ ↦ pebblingSingleStack_of_ne _ (hu i)
  have hval_ne : ∀ m u, Fintype.card V - T.dist r u = m →
      ∀ (hu : u ≠ r) (i : Fin P.numPaths), u ∈ (P.path i).support → u ≠ P.top i →
        pebbleVal hT r C u = 2 ^ T.dist (P.top i) u - 1 := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro u hm hu i hui_mem hui_top
      have huniq_i := P.existsUnique_path_of_ne_root hT hu
      have hi_eq : ∀ j, u ∈ (P.path j).support ∧ u ≠ P.top j → j = i := fun j hj ↦
        ExistsUnique.unique huniq_i hj ⟨hui_mem, hui_top⟩
      have hchild_val : ∀ c : V, hT.IsChild r u c →
          (s(u, c) ∈ (P.path i).edgeSet →
            pebbleVal hT r C c = 2 ^ (T.dist (P.top i) u + 1) - 1) ∧
          (s(u, c) ∉ (P.path i).edgeSet → pebbleVal hT r C c = 1) := by
        intro c hc_child
        have hpc : hT.treeParent r c = u := hT.isAncestor_treeParent_of_isChild hc_child
        obtain ⟨j, ⟨hcj_mem, hcj_top⟩, _⟩ := P.existsUnique_path_of_ne_root hT hc_child.ne_root
        have hedge_j : s(u, c) ∈ (P.path j).edgeSet := hpc ▸
          (P.parent_edge_mem_edgeSet_iff hT hc_child.ne_root j).mpr ⟨hcj_mem, hcj_top⟩
        have hih_c := ih _ (hm ▸ tree_child_measure_lt hT hc_child) c rfl hc_child.ne_root j
          hcj_mem hcj_top
        constructor
        · intro hedge_i
          have hji : j = i := by
            by_contra hne; exact Set.disjoint_left.mp (P.edgeSet_disjoint hne) hedge_j hedge_i
          subst hji
          have hdist_u := (P.mem_support_dist_eq hT hui_mem).1
          have hdist_c := (P.mem_support_dist_eq hT hcj_mem).1
          have hlen_c := hc_child.vertexLength_eq; rw [vertexLength_def, vertexLength_def] at hlen_c
          rwa [show T.dist (P.top j) c = T.dist (P.top j) u + 1 by omega] at hih_c
        · intro hnot_i
          have hji : j ≠ i := fun h ↦ hnot_i (h ▸ hedge_j)
          rw [Walk.mem_edgeSet] at hedge_j
          have hu_top_j : u = P.top j := by
            by_contra hne
            exact hji (hi_eq j ⟨(P.path j).fst_mem_support_of_mem_edges hedge_j, hne⟩)
          have hdist_c := (P.mem_support_dist_eq hT hcj_mem).1
          have hlen_c := hc_child.vertexLength_eq
          have htu_eq : T.dist r (P.top j) = T.dist r u := congrArg (T.dist r) hu_top_j.symm
          rw [vertexLength_def, vertexLength_def] at hlen_c
          rw [show T.dist (P.top j) c = 1 by omega] at hih_c
          simpa using hih_c
      have huniq_child : ∀ c₁ c₂, hT.IsChild r u c₁ → hT.IsChild r u c₂ →
          s(u, c₁) ∈ (P.path i).edgeSet → s(u, c₂) ∈ (P.path i).edgeSet → c₁ = c₂ := by
        intro c₁ c₂ hc₁ hc₂ he₁ he₂
        rw [Walk.mem_edgeSet] at he₁ he₂
        have hc₁_bot := (P.mem_support_isAncestor_top hT
          ((P.path i).snd_mem_support_of_mem_edges he₁)).2
        have hc₂_bot := (P.mem_support_isAncestor_top hT
          ((P.path i).snd_mem_support_of_mem_edges he₂)).2
        by_contra hne
        exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc₁ hc₂ hne) hc₁_bot hc₂_bot
      rw [pebbleVal_eq_sum]
      by_cases hubot : u = P.bot i
      · subst hubot
        have hlen : T.dist (P.top i) (P.bot i) = (P.path i).length := by
          rw [← hT.uniquePath_length_eq_dist, ← P.path_eq_uniquePath hT i]
        have hsum0 : ∑ c : V, @ite ℕ (hT.IsChild r (P.bot i) c) (Classical.propDecidable _)
            (pebbleVal hT r C c / 2) 0 = 0 := Finset.sum_eq_zero fun c _ ↦ by
          by_cases hc : hT.IsChild r (P.bot i) c
          · have hno : s(P.bot i, c) ∉ (P.path i).edgeSet := fun he ↦ by
              rw [Walk.mem_edgeSet] at he
              have hle := (P.mem_support_dist_eq hT ((P.path i).snd_mem_support_of_mem_edges he)).2
              have hlen_c := hc.vertexLength_eq; rw [vertexLength_def, vertexLength_def] at hlen_c
              omega
            simp [hc, (hchild_val c hc).2 hno]
          · simp [hc]
        rw [hC_bot i, hsum0, add_zero, hlen]
      · have hnbot : ∀ j : Fin P.numPaths, u ≠ P.bot j := fun j huj ↦
          hubot (huj.trans (congrArg P.bot (hi_eq j
            ⟨huj ▸ (P.path j).end_mem_support, huj ▸ P.bot_ne_top j⟩)))
        obtain ⟨c₀, ⟨hc₀_child, hc₀_anc⟩, _⟩ :=
          (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := u) (v := P.bot i)).mp
            ⟨(P.mem_support_isAncestor_top hT hui_mem).2, Ne.symm hubot⟩
        have hc₀_dist : T.dist r u < T.dist r c₀ ∧ T.dist r c₀ ≤ T.dist r (P.bot i) := by
          have h1 := hc₀_child.vertexLength_eq; have h2 := hT.vertexLength_le_of_isAncestor hc₀_anc
          rw [vertexLength_def, vertexLength_def] at h1 h2; omega
        have hc₀_mem : c₀ ∈ (P.path i).support := by
          have hc₀_bot_up : c₀ ∈ (hT.uniquePath r (P.bot i)).support := hc₀_anc
          rw [← P.uniquePath_bot_eq_append hT i, Walk.mem_support_append_iff] at hc₀_bot_up
          rcases hc₀_bot_up with hc₀_r_top | hc₀_path
          · have hle := hT.vertexLength_le_of_isAncestor hc₀_r_top
            have hdist_u := (P.mem_support_dist_eq hT hui_mem).1
            rw [vertexLength_def, vertexLength_def] at hle; omega
          · exact hc₀_path
        have hc₀_top : c₀ ≠ P.top i := fun heq ↦ by
          have hdist_u := (P.mem_support_dist_eq hT hui_mem).1; rw [heq] at hc₀_dist; omega
        have hc₀_edge : s(u, c₀) ∈ (P.path i).edgeSet :=
          hT.isAncestor_treeParent_of_isChild hc₀_child ▸
            (P.parent_edge_mem_edgeSet_iff hT hc₀_child.ne_root i).mpr ⟨hc₀_mem, hc₀_top⟩
        rw [hC_nbot u hnbot, zero_add, Finset.sum_eq_single c₀]
        · simp [hc₀_child, (hchild_val c₀ hc₀_child).1 hc₀_edge, two_pow_succ_sub_one_div_two]
        · intro c _ hcc₀
          by_cases hc : hT.IsChild r u c
          · simp [hc, (hchild_val c hc).2 fun he ↦
              hcc₀ (huniq_child c c₀ hc hc₀_child he hc₀_edge)]
          · simp [hc]
        · intro hno; exact absurd (Finset.mem_univ c₀) hno
  have hval_r : pebbleVal hT r C r = 0 := by
    rw [pebbleVal_eq_sum, hC_nbot r (fun i h ↦ P.bot_ne_root i h.symm), zero_add]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hc_child : hT.IsChild r r c
    · obtain ⟨i, ⟨hci_mem, hci_top⟩, _⟩ := P.existsUnique_path_of_ne_root hT hc_child.ne_root
      have hci_val := hval_ne _ c rfl hc_child.ne_root i hci_mem hci_top
      have hdist_c := (P.mem_support_dist_eq hT hci_mem).1
      have hdist_r : T.dist r c = 1 := by
        have h := hc_child.vertexLength_eq; rw [vertexLength_def, vertexLength_def, dist_self] at h
        omega
      have hne_zero : T.dist (P.top i) c ≠ 0 := fun h ↦
        hci_top ((hT.connected.dist_eq_zero_iff.mp h).symm)
      have hdist_top_c : T.dist (P.top i) c = 1 := by omega
      simp [hc_child, hci_val, hdist_top_c]
    · simp [hc_child]
  have hunsol : ¬ T.PebblingReachable C r := by
    rw [pebblingReachable_iff_one_le_pebbleVal hT, hval_r]; omega
  exact add_one_le_rootPebblingNumber_of_blocking hcnt hunsol

/-! ## Greedy rooted path partitions and Chung's tree formula -/

/-- A rooted path partition `P` of `(T, r)` is *greedy* if its paths are ordered topologically
(each top vertex is `r` or lies on an earlier path) with non-increasing bottom depths. -/
def IsGreedyRootedPathPartition {T : SimpleGraph V} {r : V}
    (P : T.RootedPathPartition r) : Prop :=
  (∀ i : Fin P.numPaths, P.top i = r ∨
    ∃ j : Fin P.numPaths, j < i ∧ P.top i ∈ (P.path j).support) ∧
  ∀ {i j : Fin P.numPaths}, i ≤ j → T.dist r (P.bot j) ≤ T.dist r (P.bot i)

theorem isGreedyRootedPathPartition_def {T : SimpleGraph V} {r : V}
    (P : T.RootedPathPartition r) :
    IsGreedyRootedPathPartition P =
      ((∀ i : Fin P.numPaths, P.top i = r ∨
        ∃ j : Fin P.numPaths, j < i ∧ P.top i ∈ (P.path j).support) ∧
      ∀ {i j : Fin P.numPaths}, i ≤ j → T.dist r (P.bot j) ≤ T.dist r (P.bot i)) := by
  rw [IsGreedyRootedPathPartition]

theorem isGreedyRootedPathPartition_iff {T : SimpleGraph V} {r : V}
    (P : T.RootedPathPartition r) :
    IsGreedyRootedPathPartition P ↔
      ((∀ i : Fin P.numPaths, P.top i = r ∨
        ∃ j : Fin P.numPaths, j < i ∧ P.top i ∈ (P.path j).support) ∧
      ∀ {i j : Fin P.numPaths}, i ≤ j → T.dist r (P.bot j) ≤ T.dist r (P.bot i)) :=
  (isGreedyRootedPathPartition_def P).to_iff

/-- Component-maximality consequence of `IsGreedyRootedPathPartition`: any non-root vertex `v` below
`P.top i` that is absent from all earlier paths `P.path j` (`j < i`) has distance at most
`(P.path i).length` from `P.top i`. -/
theorem IsGreedyRootedPathPartition.dist_le_length_of_notMem_prefix {T : SimpleGraph V}
    (hT : T.IsTree) {r : V} {P : T.RootedPathPartition r} (hP : IsGreedyRootedPathPartition P)
    {i : Fin P.numPaths} {v : V} (hv_anc : hT.IsAncestor r (P.top i) v)
    (hv_ne : v ≠ r) (hv_fresh : ∀ j < i, v ∉ (P.path j).support) :
    T.dist (P.top i) v ≤ (P.path i).length := by
  obtain ⟨k, ⟨hvk_mem, hvk_top⟩, _⟩ := P.existsUnique_path_of_ne_root hT hv_ne
  have hik : i ≤ k := by by_contra hki; exact hv_fresh k (lt_of_not_ge hki) hvk_mem
  have htop_i_anc_v := hT.isAncestor_iff_dist_add_dist_eq.mp hv_anc
  have htop_k_anc_v := (P.mem_support_dist_eq hT hvk_mem).1
  have htop_le : T.dist r (P.top i) ≤ T.dist r (P.top k) := by
    classical
    by_contra hlt
    have hlt' : T.dist r (P.top k) < T.dist r (P.top i) := lt_of_not_ge hlt
    have htop_i_mem_k : P.top i ∈ (P.path k).support := by
      have h_i_on_v : P.top i ∈ (hT.uniquePath r v).support := hv_anc
      have hkv := (P.mem_support_isAncestor_top hT hvk_mem).1
      rw [← hT.uniquePath_append_of_mem_support hkv, Walk.mem_support_append_iff] at h_i_on_v
      rcases h_i_on_v with h_rk | h_kv
      · have hle := hT.vertexLength_le_of_isAncestor h_rk
        rw [vertexLength_def, vertexLength_def] at hle; omega
      · have hpk_eq := P.path_eq_uniquePath hT k
        have hv_sup : v ∈ (hT.uniquePath (P.top k) (P.bot k)).support := hpk_eq ▸ hvk_mem
        have hsub := Walk.support_takeUntil_subset_support
          (hT.uniquePath (P.top k) (P.bot k)) hv_sup
        have hkv_eq : hT.uniquePath (P.top k) v =
            (hT.uniquePath (P.top k) (P.bot k)).takeUntil v hv_sup :=
          (hT.uniquePath_eq_of_isPath ((hT.uniquePath_isPath (P.top k) (P.bot k)).takeUntil
            hv_sup)).symm
        rw [hpk_eq]; exact hsub (hkv_eq ▸ h_kv)
    have htop_i_ne_r : P.top i ≠ r := fun hr ↦ by rw [hr, dist_self] at hlt'; omega
    have htop_i_ne_k : P.top i ≠ P.top k := fun heq ↦ by rw [heq] at hlt'; omega
    have hstrict : ∀ (n : ℕ) (m : Fin P.numPaths), m.val = n → P.top m ≠ r →
        ∃ j : Fin P.numPaths, j < m ∧ P.top m ∈ (P.path j).support ∧ P.top m ≠ P.top j := by
      intro n; induction n using Nat.strongRecOn with
      | ind n ih =>
        intro m hm hmr
        rcases hP.1 m with hr | ⟨j, hjm, hjmem⟩
        · exact absurd hr hmr
        · by_cases hne : P.top m = P.top j
          · obtain ⟨j', hj'j, hj'mem, hj'ne⟩ := ih j.val (hm ▸ hjm) j rfl (hne ▸ hmr)
            exact ⟨j', hj'j.trans hjm, hne ▸ hj'mem, hne ▸ hj'ne⟩
          · exact ⟨j, hjm, hjmem, hne⟩
    obtain ⟨j, hji, hj_mem, hj_ne⟩ := hstrict i.val i rfl htop_i_ne_r
    obtain ⟨_, _, huniq⟩ := P.existsUnique_path_of_ne_root hT htop_i_ne_r
    have hjk : j = k := (huniq j ⟨hj_mem, hj_ne⟩).trans (huniq k ⟨htop_i_mem_k, htop_i_ne_k⟩).symm
    omega
  have hbot_le := hP.2 hik
  have hv_le_bot := (P.mem_support_dist_eq hT hvk_mem).2
  have hlen_i := P.dist_add_length i
  omega

private lemma isAncestor_of_isAncestor_le {T : SimpleGraph V} (hT : T.IsTree) {r x y z : V}
    (hx : hT.IsAncestor r x z) (hy : hT.IsAncestor r y z) (hle : T.dist r x ≤ T.dist r y) :
    hT.IsAncestor r x y := by
  classical
  have htake : (hT.uniquePath r z).takeUntil y hy = hT.uniquePath r y :=
    hT.uniquePath_eq_of_isPath ((hT.uniquePath_isPath r z).takeUntil hy)
  have hdrop : (hT.uniquePath r z).dropUntil y hy = hT.uniquePath y z :=
    hT.uniquePath_eq_of_isPath ((hT.uniquePath_isPath r z).dropUntil hy)
  have hx_mem : x ∈ (hT.uniquePath r z).support := hx
  rw [← Walk.take_spec (hT.uniquePath r z) hy, Walk.mem_support_append_iff, htake, hdrop] at hx_mem
  rcases hx_mem with hxy | hyx
  · exact hxy
  · have hyx_dist := hT.dist_add_dist_eq_of_mem_uniquePath_support hyx
    have h_yz := hT.isAncestor_iff_dist_add_dist_eq.mp hy
    have h_xz := hT.isAncestor_iff_dist_add_dist_eq.mp hx
    have h_eq : x = y := (hT.connected.dist_eq_zero_iff.mp (by omega)).symm
    exact h_eq ▸ hT.isAncestor_refl r x

private lemma upClosed_mem_uniquePath {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (S : Finset V) (hrS : r ∈ S) (hupS : ∀ v ∈ S, v ≠ r → hT.treeParent r v ∈ S) :
    ∀ d v, T.dist r v = d → v ∈ S → ∀ x ∈ (hT.uniquePath r v).support, x ∈ S := by
  intro d; induction d with
  | zero =>
    intro v hd hv x hx
    obtain rfl := (hT.connected.dist_eq_zero_iff.mp hd).symm
    simp only [hT.uniquePath_self, Walk.support_nil, List.mem_singleton] at hx
    exact hx ▸ hrS
  | succ d ih =>
    intro v hd hv x hx
    have hvr : v ≠ r := fun h ↦ by rw [h, dist_self] at hd; omega
    have hchild := hT.isChild_treeParent hvr
    have hconcat : hT.uniquePath r v = (hT.uniquePath r (hT.treeParent r v)).concat hchild.adj :=
      hT.isAcyclic.path_concat (hT.uniquePath_isPath r _) (hT.uniquePath_isPath r _)
        hchild.adj hchild.isAncestor
    rw [hconcat, Walk.support_concat, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx_par | rfl
    · have hlen := hT.vertexLength_treeParent_add_one hvr
      rw [vertexLength_def, vertexLength_def] at hlen
      exact ih (hT.treeParent r v) (by omega) (hupS v hv hvr) x hx_par
    · exact hv

private lemma exists_raw_extension [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    ∀ (k : ℕ) (S : Finset V), Fintype.card V - S.card = k →
      r ∈ S → (∀ v ∈ S, v ≠ r → hT.treeParent r v ∈ S) →
      ∃ (m : ℕ) (top bot : Fin m → V) (path : ∀ i, T.Walk (top i) (bot i)),
        (∀ i, (path i).IsPath) ∧ (∀ i, 1 ≤ (path i).length) ∧
        (∀ i, T.dist r (top i) + (path i).length = T.dist r (bot i)) ∧
        (Pairwise fun i j ↦ Disjoint (path i).edgeSet (path j).edgeSet) ∧
        (∀ i, top i ∈ S ∨ ∃ j < i, top i ∈ (path j).support ∧ top i ≠ top j) ∧
        (∀ i, ∀ x ∈ (path i).support, x ≠ top i → x ∉ S) ∧
        (∀ i j : Fin m, j < i → top i ∈ (path j).support ∧ top i ≠ top j →
          T.dist r (bot i) ≤ T.dist r (bot j)) ∧
        (∀ e ∈ T.edgeSet, (∃ u ∈ S, ∃ v ∈ S, e = s(u, v)) ∨ ∃ i, e ∈ (path i).edgeSet) := by
  classical
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
    intro S hk hrS hupS
    by_cases hrem : (Finset.univ \ S).Nonempty
    · have hanc_ne : ∀ v : V, (hT.ancestorFinset r v ∩ S).Nonempty := fun v ↦
        ⟨r, Finset.mem_inter.mpr ⟨(hT.mem_ancestorFinset_iff).mpr (hT.isAncestor_root r v), hrS⟩⟩
      choose anc hanc_mem hanc_max using fun v : V ↦
        Finset.exists_max_image (hT.ancestorFinset r v ∩ S) (T.dist r) (hanc_ne v)
      obtain ⟨b₀, hb₀_rem, hb₀_max⟩ := Finset.exists_max_image (Finset.univ \ S)
        (fun v ↦ T.dist r v - T.dist r (anc v)) hrem
      let a₀ : V := anc b₀
      have ha₀_inter := hanc_mem b₀
      rw [Finset.mem_inter, hT.mem_ancestorFinset_iff] at ha₀_inter
      have ha₀_anc : hT.IsAncestor r a₀ b₀ := ha₀_inter.1; have ha₀_S : a₀ ∈ S := ha₀_inter.2
      have hb₀_nS : b₀ ∉ S := (Finset.mem_sdiff.mp hb₀_rem).2
      let p₀ : T.Walk a₀ b₀ := hT.uniquePath a₀ b₀
      have hp₀_path : p₀.IsPath := hT.uniquePath_isPath a₀ b₀
      have hp₀_len : p₀.length = T.dist a₀ b₀ := hT.uniquePath_length_eq_dist a₀ b₀
      have hp₀_dist : T.dist r a₀ + p₀.length = T.dist r b₀ :=
        hp₀_len ▸ hT.isAncestor_iff_dist_add_dist_eq.mp ha₀_anc
      have hp₀_one : 1 ≤ p₀.length :=
        hp₀_len ▸ hT.connected.pos_dist_of_ne (fun h ↦ hb₀_nS (h ▸ ha₀_S))
      have hp₀_nS : ∀ x ∈ p₀.support, x ≠ a₀ → x ∉ S := fun x hx hxa hxS ↦ by
        have hx_rb₀ : x ∈ (hT.uniquePath r b₀).support :=
          (isAncestor_of_mem_uniquePath hT ha₀_anc hx).2
        have hle : T.dist r x ≤ T.dist r a₀ :=
          hanc_max b₀ x (Finset.mem_inter.mpr ⟨hT.mem_ancestorFinset_iff.mpr hx_rb₀, hxS⟩)
        have hdist_ax := hT.dist_add_dist_eq_of_mem_uniquePath_support hx
        have hdist_rb₀ := hT.isAncestor_iff_dist_add_dist_eq.mp ha₀_anc
        have hdist_rx := hT.dist_add_dist_eq_of_mem_uniquePath_support hx_rb₀
        have hpos : 0 < T.dist a₀ x := hT.connected.pos_dist_of_ne hxa.symm; omega
      let S' : Finset V := S ∪ p₀.support.toFinset
      have hrS' : r ∈ S' := Finset.mem_union_left _ hrS
      have hupS' : ∀ v ∈ S', v ≠ r → hT.treeParent r v ∈ S' := fun v hv hvr ↦ by
        rcases Finset.mem_union.mp hv with hvS | hvp
        · exact Finset.mem_union_left _ (hupS v hvS hvr)
        · by_cases hva : v = a₀
          · rw [hva]; exact Finset.mem_union_left _ (hupS a₀ ha₀_S (hva ▸ hvr))
          · have hedge := mem_uniquePath_edgeSet_of_ne hT ha₀_anc (List.mem_toFinset.mp hvp) hva
            exact Finset.mem_union_right _ (List.mem_toFinset.mpr
              (p₀.fst_mem_support_of_mem_edges (Walk.mem_edgeSet.mp hedge)))
      have hcard_lt : S.card < S'.card := Finset.card_lt_card ⟨Finset.subset_union_left,
        fun hsub ↦ hb₀_nS (hsub (Finset.mem_union_right _
          (List.mem_toFinset.mpr p₀.end_mem_support)))⟩
      have hcard_univ : S'.card ≤ Fintype.card V := Finset.card_le_univ S'
      obtain ⟨m', top', bot', path', hpath', hlen', hdist', hdisj', htop', hnS', hbot', hedge'⟩ :=
        ih (Fintype.card V - S'.card) (by omega) S' rfl hrS' hupS'
      let top : Fin (m' + 1) → V := Fin.cases a₀ top'
      let bot : Fin (m' + 1) → V := Fin.cases b₀ bot'
      let path : ∀ i : Fin (m' + 1), T.Walk (top i) (bot i) := Fin.cases p₀ path'
      have hp₀_disj : ∀ j : Fin m', Disjoint p₀.edgeSet (path' j).edgeSet := fun j ↦ by
        rw [Set.disjoint_left]; intro e he₀ hej; rw [Walk.mem_edgeSet] at he₀ hej
        induction e using Sym2.ind with | _ u v =>
        have huS' : u ∈ S' := Finset.mem_union_right _ (List.mem_toFinset.mpr
          (p₀.fst_mem_support_of_mem_edges he₀))
        have hvS' : v ∈ S' := Finset.mem_union_right _ (List.mem_toFinset.mpr
          (p₀.snd_mem_support_of_mem_edges he₀))
        have huv_ne : u ≠ v := (p₀.adj_of_mem_edges he₀).ne
        by_cases hut : u = top' j
        · exact hnS' j v ((path' j).snd_mem_support_of_mem_edges hej) (hut ▸ huv_ne.symm) hvS'
        · exact hnS' j u ((path' j).fst_mem_support_of_mem_edges hej) hut huS'
      have hp₀_edge_of_mem : ∀ {x y : V}, hT.IsChild r x y → x ∈ p₀.support → y ∈ p₀.support →
          s(x, y) ∈ p₀.edgeSet := fun {x y} hxy hx hy ↦ by
        have hy_ne : y ≠ a₀ := fun h ↦ by
          have hda :=
            hT.vertexLength_le_of_isAncestor (isAncestor_of_mem_uniquePath hT ha₀_anc hx).1
          have hdl := hxy.vertexLength_eq
          rw [vertexLength_def, vertexLength_def] at hda hdl; subst h; omega
        rw [← hT.isAncestor_treeParent_of_isChild hxy]
        exact mem_uniquePath_edgeSet_of_ne hT ha₀_anc hy hy_ne
      have hedge_p₀ : ∀ {u v : V}, T.Adj u v → u ∈ S' → v ∈ p₀.support → ¬ (u ∈ S ∧ v ∈ S) →
          s(u, v) ∈ p₀.edgeSet := fun {u v} hadj huS' hvp₀ hboth ↦ by
        rw [Finset.mem_union, List.mem_toFinset] at huS'
        rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with huv | hvu
        · rcases huS' with huS | hup₀
          · rw [← hT.isAncestor_treeParent_of_isChild huv]
            exact mem_uniquePath_edgeSet_of_ne hT ha₀_anc hvp₀ fun h ↦ hboth ⟨huS, h ▸ ha₀_S⟩
          · exact hp₀_edge_of_mem huv hup₀ hvp₀
        · rcases huS' with huS | hup₀
          · exact absurd ((hT.isAncestor_treeParent_of_isChild hvu).symm ▸
              hupS u huS hvu.ne_root) fun h ↦ hboth ⟨huS, h⟩
          · rw [Sym2.eq_swap]; exact hp₀_edge_of_mem hvu hvp₀ hup₀
      refine ⟨m' + 1, top, bot, path, Fin.cases hp₀_path hpath', Fin.cases hp₀_one hlen',
        Fin.cases hp₀_dist hdist', ?_, ?_, ?_, ?_, ?_⟩
      · intro i j hij
        cases i using Fin.cases with
        | zero => cases j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ j => exact hp₀_disj j
        | succ i => cases j using Fin.cases with
          | zero => exact (hp₀_disj i).symm
          | succ j => exact hdisj' fun h ↦ hij (congrArg Fin.succ h)
      · refine Fin.cases (Or.inl ha₀_S) fun i ↦ ?_
        rcases htop' i with htiS' | ⟨j, hji, hjmem, hjne⟩
        · rcases Finset.mem_union.mp htiS' with htiS | htip₀
          · exact Or.inl htiS
          · by_cases hta : top' i = a₀
            · exact Or.inl (by change top' i ∈ S; rw [hta]; exact ha₀_S)
            · exact Or.inr ⟨0, Fin.succ_pos i, List.mem_toFinset.mp htip₀, hta⟩
        · exact Or.inr ⟨j.succ, Fin.succ_lt_succ_iff.mpr hji, hjmem, hjne⟩
      · exact Fin.cases hp₀_nS fun i x hx hxt hxS ↦
          hnS' i x hx hxt (Finset.mem_union_left _ hxS)
      · intro i j hji hattach
        cases i using Fin.cases with
        | zero => exact absurd hji (Fin.not_lt_zero j)
        | succ i =>
          cases j using Fin.cases with
          | zero =>
            dsimp [top, bot, path] at hattach ⊢
            have hbot_nS' : bot' i ∉ S' := hnS' i (bot' i) (path' i).end_mem_support fun heq ↦ by
              have hd := hdist' i; have hl := hlen' i
              have heq' : T.dist r (bot' i) = T.dist r (top' i) := congrArg (T.dist r) heq
              omega
            have hmax := hb₀_max (bot' i) (Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ _, fun h ↦ hbot_nS' (Finset.mem_union_left _ h)⟩)
            let a' := anc (bot' i)
            have ha'_inter := hanc_mem (bot' i)
            rw [Finset.mem_inter, hT.mem_ancestorFinset_iff] at ha'_inter
            have hanc_top_bot : hT.IsAncestor r (top' i) (bot' i) := by
              rw [hT.isAncestor_iff_dist_add_dist_eq,
                ← hT.uniquePath_length_eq_dist (top' i) (bot' i),
                ← hT.uniquePath_eq_of_isPath (hpath' i)]
              exact hdist' i
            have ha'_lt_top : T.dist r a' < T.dist r (top' i) := by
              by_contra hle
              exact hp₀_nS (top' i) hattach.1 hattach.2 (upClosed_mem_uniquePath hT r S hrS hupS _
                a' rfl ha'_inter.2 _ (isAncestor_of_isAncestor_le hT hanc_top_bot ha'_inter.1
                  (le_of_not_gt hle)))
            have ha'_anc_top := isAncestor_of_isAncestor_le hT ha'_inter.1 hanc_top_bot
              ha'_lt_top.le
            have ha₀_anc_top := (isAncestor_of_mem_uniquePath hT ha₀_anc hattach.1).1
            have ha'_le_a₀ : T.dist r a' ≤ T.dist r a₀ := by
              by_contra hlt
              have hlt' : T.dist r a₀ < T.dist r a' := lt_of_not_ge hlt
              have ha'_on_t : a' ∈ (hT.uniquePath a₀ (top' i)).support := by
                have h_ra : a' ∈ (hT.uniquePath r (top' i)).support := ha'_anc_top
                rw [← hT.uniquePath_append_of_mem_support ha₀_anc_top,
                  Walk.mem_support_append_iff] at h_ra
                rcases h_ra with h_ra₀ | h_a₀t
                · have hle := hT.vertexLength_le_of_isAncestor h_ra₀
                  rw [vertexLength_def, vertexLength_def] at hle; omega
                · exact h_a₀t
              have ha'_on_p₀ : a' ∈ p₀.support :=
                Walk.support_takeUntil_subset_support p₀ hattach.1
                  ((hT.uniquePath_eq_of_isPath (hp₀_path.takeUntil hattach.1)).symm ▸ ha'_on_t)
              exact hp₀_nS a' ha'_on_p₀ (fun h ↦ by rw [h] at hlt'; omega) ha'_inter.2
            have ha'_le_bot := hT.vertexLength_le_of_isAncestor ha'_inter.1
            have ha₀_le_b₀ := hT.vertexLength_le_of_isAncestor ha₀_anc
            dsimp only [a₀, a', vertexLength_def] at hmax ha'_le_a₀ ha'_le_bot ha₀_le_b₀
            omega
          | succ j => exact hbot' i j (Fin.succ_lt_succ_iff.mp hji) hattach
      · intro e he
        rcases hedge' e he with ⟨u, huS', v, hvS', rfl⟩ | ⟨i, hei⟩
        · by_cases hboth : u ∈ S ∧ v ∈ S
          · exact Or.inl ⟨u, hboth.1, v, hboth.2, rfl⟩
          · refine Or.inr ⟨0, ?_⟩; dsimp [path]
            have hadj : T.Adj u v := (T.mem_edgeSet).mp he
            rcases Finset.mem_union.mp hvS' with hvS | hvp₀
            · rcases Finset.mem_union.mp huS' with huS | hup₀
              · exact absurd ⟨huS, hvS⟩ hboth
              · rw [Sym2.eq_swap]
                exact hedge_p₀ hadj.symm hvS' (List.mem_toFinset.mp hup₀)
                  (fun h ↦ hboth ⟨h.2, h.1⟩)
            · exact hedge_p₀ hadj huS' (List.mem_toFinset.mp hvp₀) hboth
        · exact Or.inr ⟨i.succ, hei⟩
    · have hS_univ : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦ by
        by_contra hx; exact hrem ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩
      subst hS_univ
      refine ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun e _ ↦ ?_⟩
      induction e using Sym2.ind with | _ u v =>
      exact Or.inl ⟨u, Finset.mem_univ u, v, Finset.mem_univ v, rfl⟩

/-- Every finite rooted tree `(T, r)` admits a greedy rooted path partition. -/
theorem exists_greedyRootedPathPartition [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    ∃ P : T.RootedPathPartition r, IsGreedyRootedPathPartition P := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨m, top_raw, bot_raw, path_raw, hpath, hlen, hdist, hdisj, htop, _, hbot, hedge⟩ :=
    exists_raw_extension hT r (Fintype.card V - ({r} : Finset V).card) {r} rfl
      (Finset.mem_singleton_self r) (fun v hv hvr ↦ absurd (Finset.mem_singleton.mp hv) hvr)
  have hiUnion : (⋃ i : Fin m, (path_raw i).edgeSet) = T.edgeSet := by
    ext e; constructor
    · rintro he; obtain ⟨i, hi⟩ := Set.mem_iUnion.mp he
      exact (path_raw i).edgeSet_subset_edgeSet hi
    · intro he; rw [Set.mem_iUnion]
      rcases hedge e he with ⟨u, hu, v, hv, rfl⟩ | ⟨i, hi⟩
      · rw [Finset.mem_singleton] at hu hv; rw [hu, hv] at he
        exact absurd ((T.mem_edgeSet).mp he) (T.loopless.irrefl r)
      · exact ⟨i, hi⟩
  by_cases hm : m = 0
  · subst hm
    exact ⟨⟨0, top_raw, bot_raw, path_raw, hpath, hlen, hdist, hdisj, hiUnion⟩,
      fun i ↦ Fin.elim0 i, fun {i} _ _ ↦ Fin.elim0 i⟩
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    let key : Fin m → ℕ := fun i ↦ m * (Fintype.card V - T.dist r (bot_raw i)) + i.val
    have hkey_inj : Function.Injective key := fun i j hij ↦ by
      have hi_mod : key i % m = i.val := by
        dsimp only [key]; rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt i.isLt]
      have hj_mod : key j % m = j.val := by
        dsimp only [key]; rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt j.isLt]
      exact Fin.ext (by rw [← hi_mod, ← hj_mod, hij])
    let img : Finset ℕ := Finset.univ.image key
    have himg_card : img.card = m := by
      rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_fin]
    let e : Fin m ≃o img := img.orderIsoOfFin himg_card
    let σFun : Fin m → Fin m := fun i ↦ Classical.choose (Finset.mem_image.mp (e i).property)
    have hσ_key : ∀ i, key (σFun i) = (e i).val := fun i ↦
      (Classical.choose_spec (Finset.mem_image.mp (e i).property)).2
    have hσ_inj : Function.Injective σFun := fun i j hij ↦
      e.injective (Subtype.ext (by rw [← hσ_key i, ← hσ_key j, hij]))
    let σ : Fin m ≃ Fin m := Equiv.ofBijective σFun
      ((Fintype.bijective_iff_injective_and_card σFun).mpr ⟨hσ_inj, rfl⟩)
    let P : T.RootedPathPartition r :=
      { numPaths := m, top := fun i ↦ top_raw (σ i), bot := fun i ↦ bot_raw (σ i)
        path := fun i ↦ path_raw (σ i), isPath := fun i ↦ hpath (σ i)
        one_le_length := fun i ↦ hlen (σ i), dist_add_length := fun i ↦ hdist (σ i)
        edgeSet_disjoint := fun i j hij ↦ hdisj (fun h ↦ hij (σ.injective h))
        iUnion_edgeSet := (σ.surjective.iUnion_comp fun k ↦ (path_raw k).edgeSet).trans hiUnion }
    refine ⟨P, fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
    · rcases htop (σ i) with htop_r | ⟨j, hji, hjmem, hjne⟩
      · exact Or.inl (Finset.mem_singleton.mp htop_r)
      · have hbot_le := hbot (σ i) j hji ⟨hjmem, hjne⟩
        have hlt_key : key j < key (σ i) := by
          dsimp only [key]
          have h1 : Fintype.card V - T.dist r (bot_raw j) ≤
              Fintype.card V - T.dist r (bot_raw (σ i)) := by omega
          have h2 := Nat.mul_le_mul_left m h1; have h3 : j.val < (σ i).val := hji; omega
        let j' : Fin m := σ.symm j
        have hσj' : σ j' = j := σ.apply_symm_apply j
        have hlt_e : e j' < e i := by
          rw [← Subtype.coe_lt_coe, ← hσ_key j', ← hσ_key i]
          change key (σ j') < key (σ i); rwa [hσj']
        exact Or.inr ⟨j', e.lt_iff_lt.mp hlt_e, by dsimp only [P]; rw [hσj']; exact hjmem⟩
    · have hle_key : key (σ i) ≤ key (σ j) := by
        change key (σFun i) ≤ key (σFun j); rw [hσ_key i, hσ_key j]
        exact Subtype.coe_le_coe.mpr (e.monotone hij)
      have hdiv_le : key (σ i) / m ≤ key (σ j) / m := Nat.div_le_div_right hle_key
      have hi_div : key (σ i) / m = Fintype.card V - T.dist r (bot_raw (σ i)) := by
        dsimp only [key]; rw [Nat.mul_add_div hm_pos, Nat.div_eq_of_lt (σ i).isLt, add_zero]
      have hj_div : key (σ j) / m = Fintype.card V - T.dist r (bot_raw (σ j)) := by
        dsimp only [key]; rw [Nat.mul_add_div hm_pos, Nat.div_eq_of_lt (σ j).isLt, add_zero]
      have hlt_i := dist_lt_card_of_isTree hT r (bot_raw (σ i))
      have hlt_j := dist_lt_card_of_isTree hT r (bot_raw (σ j))
      rw [hi_div, hj_div] at hdiv_le; dsimp only [P]; omega

private lemma sum_erase_two_pow_sub_dist [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {r a b : V} (p : T.Walk a b) (hp : p.IsPath) (hab : hT.IsAncestor r a b) (L₀ : ℕ)
    (hL₀ : T.dist r b ≤ L₀) :
    ∑ v ∈ p.support.toFinset.erase a, 2 ^ (L₀ - T.dist r v) =
      (2 ^ p.length - 1) * 2 ^ (L₀ - T.dist r b) := by
  have hp_len : p.length = T.dist a b :=
    hT.uniquePath_eq_of_isPath hp ▸ hT.uniquePath_length_eq_dist a b
  have h_rb : T.dist r a + p.length = T.dist r b :=
    hp_len ▸ hT.isAncestor_iff_dist_add_dist_eq.mp hab
  clear hp_len
  induction p with
  | nil => simp
  | @cons a a' b hadj tail ih =>
    have ha_nmem : a ∉ tail.support := by
      have hnd := hp.support_nodup; rw [Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1
    have hsup_eq : (Walk.cons hadj tail).support.toFinset.erase a = tail.support.toFinset := by
      ext x
      simp only [Walk.support_cons, List.toFinset_cons, Finset.mem_erase, Finset.mem_insert,
        List.mem_toFinset]
      constructor
      · rintro ⟨hxa, rfl | hx⟩
        · exact absurd rfl hxa
        · exact hx
      · exact fun hx ↦ ⟨fun h ↦ ha_nmem (h ▸ hx), Or.inr hx⟩
    have h_dt : tail.length = T.dist a' b :=
      (hT.uniquePath_eq_of_isPath hp.of_cons) ▸ hT.uniquePath_length_eq_dist a' b
    have ha'b : hT.IsAncestor r a' b := by
      have h_tri1 := tree_dist_triangle hT r a a'; have h_tri2 := tree_dist_triangle hT r a' b
      have h_aa' : T.dist a a' = 1 := dist_eq_one_iff_adj.mpr hadj
      rw [Walk.length_cons] at h_rb
      exact hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
    have ha'_dist : T.dist r a' + tail.length = T.dist r b :=
      h_dt ▸ hT.isAncestor_iff_dist_add_dist_eq.mp ha'b
    have hIH := ih hp.of_cons ha'b (by omega) ha'_dist
    have ha'_split : tail.support.toFinset = insert a' (tail.support.toFinset.erase a') :=
      (Finset.insert_erase (List.mem_toFinset.mpr tail.start_mem_support)).symm
    rw [hsup_eq, ha'_split, Finset.sum_insert (Finset.notMem_erase a' _), hIH, Walk.length_cons,
      show L₀ - T.dist r a' = tail.length + (L₀ - T.dist r b) by omega, pow_add, pow_succ']
    have hpow : 1 ≤ 2 ^ tail.length := Nat.one_le_two_pow; rw [← Nat.add_mul]; congr 1; omega

private lemma liftWalk_induce_len {T : SimpleGraph V} {s : Set V} :
    ∀ {a b : V} (p : T.Walk a b) (ha : a ∈ s) (hb : b ∈ s), (∀ x ∈ p.support, x ∈ s) →
      ∃ q : ((⊤ : T.Subgraph).induce s).coe.Walk ⟨a, ha⟩ ⟨b, hb⟩, q.length = p.length
  | _, _, .nil, _, _, _ => ⟨Walk.nil, rfl⟩
  | _, _, .cons (v := y) hadj tail, ha, hb, hp => by
    have hy : y ∈ s := hp y (by simp [Walk.support_cons])
    have hadj' : ((⊤ : T.Subgraph).induce s).coe.Adj ⟨_, ha⟩ ⟨y, hy⟩ :=
      Subgraph.Adj.coe ((Subgraph.induce_adj _ _ _ _).mpr ⟨ha, hy, Subgraph.top_adj.mpr hadj⟩)
    obtain ⟨q, hq⟩ := liftWalk_induce_len tail hy hb
      (fun w hw ↦ hp w (by simp [Walk.support_cons, hw]))
    exact ⟨Walk.cons hadj' q, by simp [hq]⟩

/-- **Chung's Rooted Tree Pebbling Theorem**: for any greedy rooted path partition `P` of a finite
rooted tree `(T, r)`,
`T.rootPebblingNumber r = ∑ i : Fin P.numPaths, (2 ^ (P.path i).length - 1) + 1`. -/
theorem rootPebblingNumber_tree_eq [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {r : V}
    {P : T.RootedPathPartition r} (hP : IsGreedyRootedPathPartition P) :
    T.rootPebblingNumber r =
      ((∑ i : Fin P.numPaths, (2 ^ (P.path i).length - 1) + 1 : ℕ) : ℕ∞) := by
  classical
  refine le_antisymm ?_ (sum_two_pow_sub_one_add_one_le_rootPebblingNumber hT P)
  by_cases hm : P.numPaths = 0
  · have hsum0 : ∑ i : Fin P.numPaths, (2 ^ (P.path i).length - 1) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ absurd i.isLt (by omega)
    rw [hsum0, zero_add, rootPebblingNumber_le_coe_iff, isRootPebblingUniversal_iff_forall]
    intro D hD
    have hV_sub : ∀ v : V, v = r := fun v ↦ by
      by_contra hvr
      have hedge : s(hT.treeParent r v, v) ∈ T.edgeSet :=
        (T.mem_edgeSet).mpr (hT.adj_treeParent hvr)
      rw [← P.iUnion_edgeSet, Set.mem_iUnion] at hedge
      obtain ⟨i, _⟩ := hedge
      exact absurd i.isLt (by omega)
    have hDr : pebblingSize D = D r := by
      rw [pebblingSize_def]
      exact Finset.sum_eq_single r (fun v _ hvr ↦ absurd (hV_sub v) hvr)
        (fun h ↦ absurd (Finset.mem_univ r) h)
    exact canReachTarget_of_le (by omega)
  · let _ : NeZero P.numPaths := ⟨hm⟩
    let L₀ : ℕ := T.dist r (P.bot 0)
    let SkVerts : Fin P.numPaths → Set V := fun k ↦
      {v : V | v = r ∨ ∃ i ≤ k, v ∈ (P.path i).support}
    let S : Fin P.numPaths → T.Subgraph := fun k ↦ (⊤ : T.Subgraph).induce (SkVerts k)
    have hrk : ∀ k : Fin P.numPaths, r ∈ (S k).verts := fun k ↦ Or.inl rfl
    have hup_Sk : ∀ (n : ℕ) (i : Fin P.numPaths), i.val = n → ∀ v ∈ (P.path i).support,
        ∀ x ∈ (hT.uniquePath r v).support, x ∈ SkVerts i := by
      intro n; induction n using Nat.strongRecOn with
      | ind n ih =>
        intro i hi v hv x hx
        have htop_sub : ∀ y ∈ (hT.uniquePath r (P.top i)).support, y ∈ SkVerts i := fun y hy ↦ by
          rcases hP.1 i with hr | ⟨j, hji, hjmem⟩
          · rw [hr, hT.uniquePath_self, Walk.support_nil, List.mem_singleton] at hy
            exact Or.inl hy
          · rcases ih j.val (hi ▸ hji) j rfl (P.top i) hjmem y hy with rfl | ⟨l, hlj, hlmem⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨l, hlj.trans hji.le, hlmem⟩
        have hv_bot : v ∈ (hT.uniquePath r (P.bot i)).support := by
          rw [← P.uniquePath_bot_eq_append hT i, Walk.mem_support_append_iff]; exact Or.inr hv
        have hx_bot : x ∈ (hT.uniquePath r (P.bot i)).support :=
          Walk.support_takeUntil_subset_support (hT.uniquePath r (P.bot i)) hv_bot
            (by rwa [hT.uniquePath_eq_of_isPath
              ((hT.uniquePath_isPath r (P.bot i)).takeUntil hv_bot)])
        rw [← P.uniquePath_bot_eq_append hT i, Walk.mem_support_append_iff] at hx_bot
        rcases hx_bot with hx_top | hx_path
        · exact htop_sub x hx_top
        · exact Or.inr ⟨i, le_rfl, hx_path⟩
    have hmem_path_s : ∀ (k : Fin P.numPaths) (u : (S k).verts),
        ∀ x ∈ (hT.uniquePath r u.val).support, x ∈ (S k).verts := fun k u x hx ↦ by
      rcases u.property with hur | ⟨i, hik, hui⟩
      · rw [hur, hT.uniquePath_self, Walk.support_nil, List.mem_singleton] at hx; exact hx ▸ hrk k
      · rcases hup_Sk i.val i rfl u.val hui x hx with rfl | ⟨j, hji, hj⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨j, hji.trans hik, hj⟩
    let inc : ∀ k : Fin P.numPaths, (S k).coe →g T := fun k ↦
      { toFun := Subtype.val
        map_rel' := fun h ↦ Subgraph.top_adj.mp ((Subgraph.induce_adj _ _ _ _).mp h).2.2 }
    have hSk_tree : ∀ k : Fin P.numPaths, (S k).coe.IsTree := fun k ↦ by
      have hreach : ∀ u : (S k).verts, (S k).coe.Reachable ⟨r, hrk k⟩ u := fun u ↦
        let ⟨q, _⟩ := liftWalk_induce_len (hT.uniquePath r u.val) (hrk k) u.property
          (hmem_path_s k u)
        ⟨q⟩
      have _ : Nonempty (S k).verts := ⟨⟨r, hrk k⟩⟩
      exact ⟨⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩,
        hT.isAcyclic.comap (inc k) Subtype.val_injective⟩
    have hSk_dist : ∀ (k : Fin P.numPaths) (u : (S k).verts),
        (S k).coe.dist ⟨r, hrk k⟩ u = T.dist r u.val := fun k u ↦ by
      have hlow : T.dist r u.val ≤ (S k).coe.dist ⟨r, hrk k⟩ u := by
        obtain ⟨q, hq⟩ := (hSk_tree k).connected.exists_walk_length_eq_dist ⟨r, hrk k⟩ u
        rw [← hq, ← Walk.length_map (inc k)]; exact dist_le (q.map (inc k))
      obtain ⟨q, hq⟩ := liftWalk_induce_len (hT.uniquePath r u.val) (hrk k) u.property
        (hmem_path_s k u)
      exact le_antisymm
        ((dist_le q).trans_eq (hq.trans (hT.uniquePath_length_eq_dist r u.val))) hlow
    have hSk_le_L₀ : ∀ (k : Fin P.numPaths) (u : (S k).verts),
        (S k).coe.dist ⟨r, hrk k⟩ u ≤ L₀ := fun k u ↦ by
      rw [hSk_dist k u]
      rcases u.property with hur | ⟨i, _, hui⟩
      · rw [hur, dist_self]; exact Nat.zero_le _
      · exact (P.mem_support_dist_eq hT hui).2.trans (hP.2 (Fin.zero_le i))
    let β : Fin P.numPaths → ℕ := fun k ↦
      2 ^ T.dist r (P.bot k) -
        if hk : k.val + 1 < P.numPaths then 2 ^ T.dist r (P.bot ⟨k.val + 1, hk⟩) else 0
    let w : Fin P.numPaths → V → ℕ := fun k v ↦
      β k * treeDepthStrategyWeight (S k) (hrk k) L₀ v
    have hw_strat : ∀ k : Fin P.numPaths, T.IsNatTreeStrategy (S k) r (w k) := fun k ↦
      (isNatTreeStrategy_treeDepthStrategyWeight (hrk k) (hSk_tree k) (hSk_le_L₀ k)).smul (β k)
    have htelesc : ∀ (d a : ℕ) (ha : a ≤ P.numPaths), P.numPaths - a = d →
        ∑ k : Fin P.numPaths, (if a ≤ k.val then β k else 0) =
          if h : a < P.numPaths then 2 ^ T.dist r (P.bot ⟨a, h⟩) else 0 := by
      intro d; induction d with
      | zero =>
        intro a ha _; obtain rfl : a = P.numPaths := by omega
        simp [show ∀ k : Fin P.numPaths, ¬ P.numPaths ≤ k.val from fun k ↦ not_le.mpr k.isLt]
      | succ d ih =>
        intro a ha _; have ha_lt : a < P.numPaths := by omega
        rw [dite_eq_left ha_lt]
        let a' : Fin P.numPaths := ⟨a, ha_lt⟩
        have hsplit : ∀ k : Fin P.numPaths, (if a ≤ k.val then β k else 0) =
            (if k = a' then β a' else 0) + (if a + 1 ≤ k.val then β k else 0) := fun k ↦ by
          by_cases hka : k = a'
          · subst hka; simp [a']
          · have hne : k.val ≠ a := fun h ↦ hka (Fin.ext h)
            by_cases hle : a + 1 ≤ k.val
            · simp [hka, hle, show a ≤ k.val by omega]
            · simp [hka, hle, show ¬ a ≤ k.val by omega]
        simp_rw [hsplit, Finset.sum_add_distrib]
        rw [Finset.sum_ite_eq' Finset.univ a' (fun _ ↦ β a'),
          ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ a') h),
          ih (a + 1) (by omega) (by omega)]
        dsimp only [β, a']
        split_ifs with hnext
        · have hle_dist := hP.2 (show (⟨a, ha_lt⟩ : Fin P.numPaths) ≤ ⟨a + 1, hnext⟩ from
            Nat.le_succ a)
          have hpow_le := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hle_dist; omega
        · simp
    have hsum_β : ∀ j : Fin P.numPaths,
        ∑ k : Fin P.numPaths, (if j ≤ k then β k else 0) = 2 ^ T.dist r (P.bot j) := fun j ↦ by
      have h := htelesc (P.numPaths - j.val) j.val j.isLt.le rfl
      have hj_eq : (⟨j.val, j.isLt⟩ : Fin P.numPaths) = j := Fin.ext rfl
      simp only [dite_eq_left j.isLt, hj_eq] at h; exact h
    have hmem_Sk_iff : ∀ {v : V} (hv : v ≠ r) {j : Fin P.numPaths},
        v ∈ (P.path j).support → v ≠ P.top j →
        ∀ k : Fin P.numPaths, v ∈ (S k).verts ↔ j ≤ k := fun {v} hv {j} hj_mem hj_top k ↦ by
      constructor
      · rintro (rfl | ⟨i, hik, hi_mem⟩)
        · exact absurd rfl hv
        · have h_le_i : ∀ (n : ℕ) (m : Fin P.numPaths), m.val = n →
              v ∈ (P.path m).support → j ≤ m := by
            intro n; induction n using Nat.strongRecOn with
            | ind n ih =>
              intro m hm hvm
              by_cases htm : v = P.top m
              · rcases hP.1 m with hmr | ⟨l, hlm, hlmem⟩
                · exact absurd (htm.trans hmr) hv
                · exact (ih l.val (hm ▸ hlm) l rfl (htm ▸ hlmem)).trans hlm.le
              · obtain ⟨_, _, huniq⟩ := P.existsUnique_path_of_ne_root hT hv
                exact ((huniq j ⟨hj_mem, hj_top⟩).trans (huniq m ⟨hvm, htm⟩).symm).le
          exact (h_le_i i.val i rfl hi_mem).trans hik
      · exact fun hjk ↦ Or.inr ⟨j, hjk, hj_mem⟩
    have hsum_w_eq : ∀ {v : V} (hv : v ≠ r) {j : Fin P.numPaths},
        v ∈ (P.path j).support → v ≠ P.top j →
        ∑ k : Fin P.numPaths, w k v = 2 ^ T.dist r (P.bot j) * 2 ^ (L₀ - T.dist r v) :=
      fun {v} hv {j} hj_mem hj_top ↦ by
        have hterm : ∀ k : Fin P.numPaths,
            w k v = (if j ≤ k then β k else 0) * 2 ^ (L₀ - T.dist r v) := fun k ↦ by
          dsimp only [w]
          by_cases hjk : j ≤ k
          · have hvk : v ∈ (S k).verts := (hmem_Sk_iff hv hj_mem hj_top k).mpr hjk
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjk h),
              treeDepthStrategyWeight_apply_mem (S k) (hrk k) L₀ hvk hv, hSk_dist k ⟨v, hvk⟩]
          · have hvk : v ∉ (S k).verts := fun h ↦ hjk ((hmem_Sk_iff hv hj_mem hj_top k).mp h)
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjk),
              treeDepthStrategyWeight_of_notMem (S k) (hrk k) L₀ hvk, zero_mul, mul_zero]
        simp_rw [hterm, ← Finset.sum_mul, hsum_β j]
    have hκ_pos : 0 < 2 ^ L₀ := Nat.one_le_two_pow
    have hcov : ∀ v : V, v ≠ r → 2 ^ L₀ ≤ ∑ k : Fin P.numPaths, w k v := fun v hv ↦ by
      obtain ⟨j, ⟨hj_mem, hj_top⟩, _⟩ := P.existsUnique_path_of_ne_root hT hv
      rw [hsum_w_eq hv hj_mem hj_top, ← pow_add]
      have h1 := (P.mem_support_dist_eq hT hj_mem).2
      have h2 : T.dist r (P.bot j) ≤ L₀ := hP.2 (Fin.zero_le j)
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hχ : ∑ k : Fin P.numPaths, ∑ v : V, w k v ≤
        2 ^ L₀ * ∑ i : Fin P.numPaths, (2 ^ (P.path i).length - 1) := by
      have hswap : ∑ k : Fin P.numPaths, ∑ v : V, w k v =
          ∑ v ∈ Finset.univ.erase r, ∑ k : Fin P.numPaths, w k v := by
        rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
        have h0 : (∑ k : Fin P.numPaths, w k r) = 0 := Finset.sum_eq_zero fun k _ ↦ by simp [w]
        rw [h0, zero_add]
      have hpart : ∀ v ∈ Finset.univ.erase r,
          ∑ k : Fin P.numPaths, w k v =
            ∑ i : Fin P.numPaths, if v ∈ (P.path i).support.toFinset.erase (P.top i) then
              2 ^ T.dist r (P.bot i) * 2 ^ (L₀ - T.dist r v) else 0 := fun v hv ↦ by
        have hv_ne : v ≠ r := Finset.ne_of_mem_erase hv
        obtain ⟨j, ⟨hj_mem, hj_top⟩, hj_uniq⟩ := P.existsUnique_path_of_ne_root hT hv_ne
        rw [hsum_w_eq hv_ne hj_mem hj_top, Finset.sum_eq_single j]
        · exact (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_erase.mpr
            ⟨hj_top, List.mem_toFinset.mpr hj_mem⟩) h).symm
        · intro i _ hij
          refine ite_eq_right_iff.mpr fun h ↦ absurd ?_ hij
          rw [Finset.mem_erase, List.mem_toFinset] at h; exact hj_uniq i ⟨h.2, h.1⟩
        · intro hno; exact absurd (Finset.mem_univ j) hno
      rw [hswap, Finset.sum_congr rfl hpart, Finset.sum_comm]
      have hpath_sum : ∀ i : Fin P.numPaths,
          (∑ v ∈ Finset.univ.erase r,
            if v ∈ (P.path i).support.toFinset.erase (P.top i) then
              2 ^ T.dist r (P.bot i) * 2 ^ (L₀ - T.dist r v) else 0) =
          2 ^ L₀ * (2 ^ (P.path i).length - 1) := fun i ↦ by
        have hsub : (P.path i).support.toFinset.erase (P.top i) ⊆ Finset.univ.erase r := by
          intro v hv; rw [Finset.mem_erase, List.mem_toFinset] at hv
          refine Finset.mem_erase.mpr ⟨fun hvr ↦ ?_, Finset.mem_univ v⟩
          have hdist := (P.mem_support_dist_eq hT hv.2).1; subst hvr; rw [dist_self] at hdist
          have hpos : 0 < T.dist (P.top i) v := hT.connected.pos_dist_of_ne hv.1.symm
          omega
        have hbot_le_L₀ : T.dist r (P.bot i) ≤ L₀ := hP.2 (Fin.zero_le i)
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
          ← Finset.mul_sum, sum_erase_two_pow_sub_dist hT (P.path i) (P.isPath i)
            (P.top_isAncestor_bot hT i) L₀ hbot_le_L₀]
        have hadd_dist : T.dist r (P.bot i) + (L₀ - T.dist r (P.bot i)) = L₀ := by omega
        rw [mul_left_comm, ← pow_add, hadd_dist, mul_comm]
      simp_rw [hpath_sum, ← Finset.mul_sum]; exact le_rfl
    have hbound := rootPebblingNumber_le_of_natStrategyFamily S w hw_strat hκ_pos hcov hχ
    rwa [Nat.mul_div_cancel_left _ hκ_pos] at hbound

/-! ## Broom-tree sharpness witness -/

/-- The 5-vertex broom tree on `Fin 5` with root `0`, stem `0 - 1`, handle `1 - 2 - 3`, and
twig `1 - 4`. -/
def broomTree : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1)
  symm := ⟨by intro u v h; rcases h with h | h | h | h | h | h | h | h <;> simp [h]⟩
  loopless := ⟨by intro u h; fin_cases u <;> simp at h⟩

@[simp]
theorem broomTree_adj (u v : Fin 5) :
    broomTree.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) := Iff.rfl

private lemma broomTree_edgeSet_eq :
    broomTree.edgeSet = ({s(0, 1), s(1, 2), s(2, 3), s(1, 4)} : Finset (Sym2 (Fin 5))) := by
  ext e; induction e using Sym2.ind with | _ a b =>
  simp only [SimpleGraph.mem_edgeSet, broomTree_adj, Finset.mem_coe, Finset.mem_insert,
    Finset.mem_singleton, Sym2.eq_iff]
  fin_cases a <;> fin_cases b <;> decide

/-- `broomTree` is a tree on `Fin 5`. -/
theorem broomTree_isTree : broomTree.IsTree := by
  rw [isTree_iff_connected_and_card]
  have h01 : broomTree.Reachable 0 1 := Adj.reachable (by simp)
  have h12 : broomTree.Reachable 1 2 := Adj.reachable (by simp)
  have hreach0 : ∀ v : Fin 5, broomTree.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact Reachable.refl 0
    · exact h01
    · exact h01.trans h12
    · exact (h01.trans h12).trans (Adj.reachable (by simp))
    · exact h01.trans (Adj.reachable (by simp))
  have hcardE : Nat.card broomTree.edgeSet = 4 := by
    rw [broomTree_edgeSet_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset]; decide
  exact ⟨⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩,
    by rw [hcardE, Nat.card_eq_fintype_card, Fintype.card_fin]⟩

private def broomDepth : Fin 5 → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 2

private lemma broomTree_dist_zero (v : Fin 5) : broomTree.dist 0 v = broomDepth v := by
  have hstep : ∀ x y : Fin 5, broomTree.Adj x y → broomDepth y ≤ broomDepth x + 1 := fun x y h ↦ by
    fin_cases x <;> fin_cases y <;> simp_all [broomDepth]
  have hwalk_le : ∀ {u w : Fin 5} (p : broomTree.Walk u w),
      broomDepth w ≤ broomDepth u + p.length := fun p ↦ by
    induction p with
    | nil => simp
    | @cons x y _ hxy _ ih => have := hstep x y hxy; rw [Walk.length_cons]; omega
  have hlow : broomDepth v ≤ broomTree.dist 0 v := by
    obtain ⟨p, hp⟩ := broomTree_isTree.connected.exists_walk_length_eq_dist 0 v
    have h0 := hwalk_le p; rw [hp] at h0; simpa [broomDepth] using h0
  have h01 : broomTree.Adj 0 1 := by simp
  have h12 : broomTree.Adj 1 2 := by simp
  have hup : broomTree.dist 0 v ≤ broomDepth v := by
    fin_cases v
    · exact (dist_le (Walk.nil : broomTree.Walk 0 0)).trans_eq rfl
    · exact (dist_le (Walk.cons h01 Walk.nil)).trans_eq rfl
    · exact (dist_le (Walk.cons h01 (Walk.cons h12 Walk.nil))).trans_eq rfl
    · exact (dist_le (Walk.cons h01 (Walk.cons h12 (Walk.cons (by simp) Walk.nil)))).trans_eq rfl
    · exact (dist_le (Walk.cons h01 (Walk.cons (by simp) Walk.nil))).trans_eq rfl
  exact le_antisymm hup hlow

/-- Sharpness witness on the 5-vertex broom tree: the non-greedy partition `(0-1-4, 1-2-3)` yields
only `7`, whereas the greedy partition `(0-1-2-3, 1-4)` achieves the exact rooted pebbling number
`broomTree.rootPebblingNumber 0 = 9`. -/
theorem broomTree_rootPebblingNumber_witness :
    ∃ (P_nonGreedy P_greedy : broomTree.RootedPathPartition 0),
      ¬ IsGreedyRootedPathPartition P_nonGreedy ∧
      IsGreedyRootedPathPartition P_greedy ∧
      (∑ i : Fin P_nonGreedy.numPaths, (2 ^ (P_nonGreedy.path i).length - 1) + 1) = 7 ∧
      (∑ i : Fin P_greedy.numPaths, (2 ^ (P_greedy.path i).length - 1) + 1) = 9 ∧
      broomTree.rootPebblingNumber 0 = 9 := by
  let p014 : broomTree.Walk 0 4 :=
    Walk.cons (by simp : broomTree.Adj 0 1) (Walk.cons (by simp : broomTree.Adj 1 4) Walk.nil)
  let p123 : broomTree.Walk 1 3 :=
    Walk.cons (by simp : broomTree.Adj 1 2) (Walk.cons (by simp : broomTree.Adj 2 3) Walk.nil)
  let p0123 : broomTree.Walk 0 3 := Walk.cons (by simp : broomTree.Adj 0 1) p123
  let p14 : broomTree.Walk 1 4 := Walk.cons (by simp : broomTree.Adj 1 4) Walk.nil
  have hp014_e : p014.edgeSet = {s(0, 1), s(1, 4)} := by ext e; simp [p014]
  have hp123_e : p123.edgeSet = {s(1, 2), s(2, 3)} := by ext e; simp [p123]
  have hp0123_e : p0123.edgeSet = {s(0, 1), s(1, 2), s(2, 3)} := by ext e; simp [p0123, p123]
  have hp14_e : p14.edgeSet = {s(1, 4)} := by ext e; simp [p14]
  let P_ng : broomTree.RootedPathPartition 0 :=
    { numPaths := 2, top := fun i ↦ if i = 0 then 0 else 1, bot := fun i ↦ if i = 0 then 4 else 3
      path := fun i ↦ match i with | 0 => p014 | 1 => p123
      isPath := fun i ↦ by fin_cases i <;> exact (Walk.isPath_def _).mpr (by decide)
      one_le_length := fun i ↦ by fin_cases i <;> decide
      dist_add_length := fun i ↦ by
        fin_cases i <;> simp [broomTree_dist_zero, broomDepth, p014, p123]
      edgeSet_disjoint := fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · rw [hp014_e, hp123_e, Set.disjoint_left]; rintro e (rfl | rfl) <;> simp
        · rw [hp123_e, hp014_e, Set.disjoint_left]; rintro e (rfl | rfl) <;> simp
        · exact absurd rfl hij
      iUnion_edgeSet := by
        rw [broomTree_edgeSet_eq]; ext e
        simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨i, hi⟩; fin_cases i
          · rw [hp014_e] at hi; rcases hi with rfl | rfl <;> simp
          · rw [hp123_e] at hi; rcases hi with rfl | rfl <;> simp
        · rintro (rfl | rfl | rfl | rfl) <;>
            [exact ⟨0, by rw [hp014_e]; simp⟩; exact ⟨1, by rw [hp123_e]; simp⟩;
             exact ⟨1, by rw [hp123_e]; simp⟩; exact ⟨0, by rw [hp014_e]; simp⟩] }
  let P_gr : broomTree.RootedPathPartition 0 :=
    { numPaths := 2, top := fun i ↦ if i = 0 then 0 else 1, bot := fun i ↦ if i = 0 then 3 else 4
      path := fun i ↦ match i with | 0 => p0123 | 1 => p14
      isPath := fun i ↦ by fin_cases i <;> exact (Walk.isPath_def _).mpr (by decide)
      one_le_length := fun i ↦ by fin_cases i <;> decide
      dist_add_length := fun i ↦ by
        fin_cases i <;> simp [broomTree_dist_zero, broomDepth, p0123, p123, p14]
      edgeSet_disjoint := fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · rw [hp0123_e, hp14_e, Set.disjoint_left]; rintro e (rfl | rfl | rfl) <;> simp
        · rw [hp14_e, hp0123_e, Set.disjoint_left]; rintro e rfl; simp
        · exact absurd rfl hij
      iUnion_edgeSet := by
        rw [broomTree_edgeSet_eq]; ext e
        simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨i, hi⟩; fin_cases i
          · rw [hp0123_e] at hi; rcases hi with rfl | rfl | rfl <;> simp
          · rw [hp14_e] at hi; rcases hi with rfl; simp
        · rintro (rfl | rfl | rfl | rfl) <;>
            [exact ⟨0, by rw [hp0123_e]; simp⟩; exact ⟨0, by rw [hp0123_e]; simp⟩;
             exact ⟨0, by rw [hp0123_e]; simp⟩; exact ⟨1, by rw [hp14_e]; simp⟩] }
  have hng_not : ¬ IsGreedyRootedPathPartition P_ng := fun h ↦ by
    have hle := h.2 (show (0 : Fin 2) ≤ 1 by decide)
    simp [P_ng, broomTree_dist_zero, broomDepth] at hle
  have hgr_is : IsGreedyRootedPathPartition P_gr := by
    refine ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
    · fin_cases i
      · exact Or.inl rfl
      · exact Or.inr ⟨0, Nat.zero_lt_one, by change (1 : Fin 5) ∈ p0123.support; simp [p0123]⟩
    · fin_cases i <;> fin_cases j <;> simp [P_gr, broomTree_dist_zero, broomDepth] at hij ⊢
  have huniv2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hsum_ng : (∑ i : Fin P_ng.numPaths, (2 ^ (P_ng.path i).length - 1) + 1) = 7 := by
    change (∑ i : Fin 2, (2 ^ (P_ng.path i).length - 1) + 1) = 7
    rw [huniv2, Finset.sum_pair h01]; simp [P_ng, p014, p123]
  have hsum_gr : (∑ i : Fin P_gr.numPaths, (2 ^ (P_gr.path i).length - 1) + 1) = 9 := by
    change (∑ i : Fin 2, (2 ^ (P_gr.path i).length - 1) + 1) = 9
    rw [huniv2, Finset.sum_pair h01]; simp [P_gr, p0123, p123, p14]
  have htree_eq := rootPebblingNumber_tree_eq broomTree_isTree hgr_is
  rw [hsum_gr] at htree_eq
  exact ⟨P_ng, P_gr, hng_not, hgr_is, hsum_ng, hsum_gr, htree_eq⟩

end SimpleGraph
