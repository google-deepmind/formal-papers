module

public import PaperLib.Combinatorics.RandomBipartite.Basic
public import PaperLib.Combinatorics.RandomBipartite.Threshold
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Combinatorics.RandomBipartite.SubcriticalOrientability
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Unweighted Local Search Allocation on Random Bipartite Graphs

Formalizes the deterministic unweighted Local Search Allocation ($\mathrm{LSA}$) matching algorithm
of Khosla (2013) and Khosla and Anand (2019) on finite bipartite graphs `G : SimpleGraph (U ⊕ V)`,
establishes its deterministic invariants, termination, worst-case and alternating-path move bounds,
and sharpness witnesses, and proves the subcritical linear-move theorem (`k ≥ 3`, `α < c*_k`)
together with its asymptotic corollaries under standard Lean axioms.

## Main declarations

- **Algorithm state and transition semantics (`SimpleGraph`)**:
  `SimpleGraph.leftNeighbors`, `SimpleGraph.mem_leftNeighbors`,
  `SimpleGraph.KLeftRegularConfig.leftNeighbors_toGraph`,
  `SimpleGraph.KLeftRegularConfig.leftNeighbors_toGraph_nonempty`,
  `SimpleGraph.LSAState`, `SimpleGraph.LSAState.init`, `SimpleGraph.minNeighbor`,
  `SimpleGraph.minNeighbor_mem`, `SimpleGraph.minNeighbor_le`, `SimpleGraph.lsaStep`,
  `SimpleGraph.lsaDefaultFuel`, `SimpleGraph.lsaRun`, `SimpleGraph.lsaMoves`,
  `SimpleGraph.lsaDiscarded`, `SimpleGraph.lsaMatching`,
  `SimpleGraph.mem_lsaMatching_verts_inl`, `SimpleGraph.mem_lsaMatching_verts_inr`,
  `SimpleGraph.lsaMatching_adj_inl_inr`, `SimpleGraph.lsaMatching_adj_inr_inl`.
- **Deterministic invariants, termination, and sharpness under standard Lean axioms**:
  `SimpleGraph.lsaRun_pending_eq_nil`, `SimpleGraph.lsaMoves_le_mul_succ`,
  `SimpleGraph.lsaMatching_isMatching`,
  `SimpleGraph.lsaMatching_isLeftPerfect_of_discarded_eq_zero`,
  `SimpleGraph.lsaHasLeftPerfectMatching`,
  `SimpleGraph.lsaDiscarded_eq_zero_of_exists_injective`,
  `SimpleGraph.lsaDiscarded_eq_zero_of_hasLeftPerfectMatching`,
  `SimpleGraph.lsa_exact_linear_of_pairwiseDisjoint`,
  `SimpleGraph.lsa_not_leftPerfect_of_card_lt`, `SimpleGraph.lsaMoves_ge_succ_of_card_lt`,
  `SimpleGraph.KLeftRegularConfig.lsa_supercritical_four_three_three`,
  `SimpleGraph.exists_lsa_bound_tight_zero`, `SimpleGraph.LSATraceStep`,
  `SimpleGraph.exists_lsa_cap_sharpness_fin_four`.
- **Subcritical random $k$-left-regular theorem and corollaries**:
  `SimpleGraph.KLeftRegularConfig.exists_lsa_linear_bound`,
  `SimpleGraph.KLeftRegularConfig.tendsto_lsa_linear_prob`,
  `SimpleGraph.KLeftRegularConfig.exists_lsa_expected_linear`,
  `SimpleGraph.KLeftRegularConfig.exists_lsa_whp_and_expected_linear`.

## References

* Megha Khosla, Avishek Anand, *Revisiting the Auction Algorithm for Weighted Bipartite Perfect
  Matchings*, arXiv:2101.07155 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology

namespace SimpleGraph

/-! ### 1. Local Search Allocation state and transition semantics -/

section AlgorithmDefs

/-- The finite set of right neighbors `v : V` of a left vertex `u : U` in
`G : SimpleGraph (U ⊕ V)`. -/
def leftNeighbors {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype V] [DecidableRel G.Adj]
    (u : U) : Finset V :=
  Finset.univ.filter fun v : V ↦ G.Adj (Sum.inl u) (Sum.inr v)

/-- Membership characterization for `SimpleGraph.leftNeighbors`. -/
@[simp, grind =]
theorem mem_leftNeighbors {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype V]
    [DecidableRel G.Adj] (u : U) (v : V) :
    v ∈ leftNeighbors G u ↔ G.Adj (Sum.inl u) (Sum.inr v) := by
  simp [leftNeighbors]

/-- In `ω.toGraph`, the right neighbor finset of `u : Fin m` equals `(ω u).val`. -/
@[simp]
theorem KLeftRegularConfig.leftNeighbors_toGraph {m n k : ℕ} (ω : KLeftRegularConfig m n k)
    (u : Fin m) :
    leftNeighbors ω.toGraph u = (ω u).val := by
  ext v; simp

/-- When `1 ≤ k`, every left vertex in `ω.toGraph` has a nonempty right neighborhood. -/
theorem KLeftRegularConfig.leftNeighbors_toGraph_nonempty {m n k : ℕ} (hk : 1 ≤ k)
    (ω : KLeftRegularConfig m n k) (u : Fin m) :
    (leftNeighbors ω.toGraph u).Nonempty := by
  rw [ω.leftNeighbors_toGraph, ← Finset.card_pos, (ω u).card_eq]
  exact hk

/-- State of the deterministic unweighted Local Search Allocation procedure on `U ⊕ V`,
maintaining right-vertex labels `label : V → ℕ`, partial right-to-left assignments
`partner : V → Option U`, the stack `pending : List U` of unassigned left vertices, and counters
`moves` and `discarded`. -/
@[ext]
structure LSAState (U V : Type*) where
  /-- Current integer label of each right vertex. -/
  label : V → ℕ
  /-- Current left vertex assigned to each right vertex, or `none` if free. -/
  partner : V → Option U
  /-- Stack of pending left vertices awaiting assignment. -/
  pending : List U
  /-- Number of move steps executed so far. -/
  moves : ℕ
  /-- Number of discard steps executed so far. -/
  discarded : ℕ

/-- Initial state of Local Search Allocation on `U ⊕ V`: all right labels are `0`, all right
vertices are free (`none`), the pending stack lists all left vertices `Finset.univ.toList`, and
both counters `moves` and `discarded` start at `0`. -/
noncomputable def LSAState.init (U V : Type*) [Fintype U] : LSAState U V where
  label := fun _ ↦ 0
  partner := fun _ ↦ none
  pending := Finset.univ.toList
  moves := 0
  discarded := 0

/-- Initial right-vertex labels are identically `0`. -/
@[simp]
theorem LSAState.init_label (U V : Type*) [Fintype U] (v : V) : (LSAState.init U V).label v = 0 :=
  rfl

/-- Initially every right vertex is unassigned (`none`). -/
@[simp]
theorem LSAState.init_partner (U V : Type*) [Fintype U] (v : V) :
    (LSAState.init U V).partner v = none := rfl

/-- Initial pending stack of left vertices. -/
@[simp]
theorem LSAState.init_pending (U V : Type*) [Fintype U] :
    (LSAState.init U V).pending = Finset.univ.toList := rfl

/-- Initial move counter is `0`. -/
@[simp]
theorem LSAState.init_moves (U V : Type*) [Fintype U] : (LSAState.init U V).moves = 0 := rfl

/-- Initial discard counter is `0`. -/
@[simp]
theorem LSAState.init_discarded (U V : Type*) [Fintype U] : (LSAState.init U V).discarded = 0 := rfl

/-- Selects a vertex in a nonempty finite set `S : Finset V` minimizing `f : V → ℕ`. -/
noncomputable def minNeighbor {V : Type*} (S : Finset V) (hS : S.Nonempty) (f : V → ℕ) : V :=
  (Finset.exists_min_image S f hS).choose

/-- `minNeighbor S hS f` belongs to `S`. -/
theorem minNeighbor_mem {V : Type*} (S : Finset V) (hS : S.Nonempty) (f : V → ℕ) :
    minNeighbor S hS f ∈ S := (Finset.exists_min_image S f hS).choose_spec.1

/-- `minNeighbor S hS f` attains the minimum of `f` over `S`. -/
theorem minNeighbor_le {V : Type*} (S : Finset V) (hS : S.Nonempty) (f : V → ℕ) {v : V}
    (hv : v ∈ S) : f (minNeighbor S hS f) ≤ f v :=
  (Finset.exists_min_image S f hS).choose_spec.2 v hv

/-- Single deterministic transition step of Local Search Allocation with label threshold `B`. -/
noncomputable def lsaStep {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (B : ℕ) (s : LSAState U V) : LSAState U V :=
  match s.pending with
  | [] => s
  | u :: rest =>
    if hN : (leftNeighbors G u).Nonempty then
      let v := minNeighbor (leftNeighbors G u) hN s.label
      if s.label v ≤ B then
        let N' := (leftNeighbors G u).erase v
        let newLabel :=
          if hN' : N'.Nonempty then (N'.image s.label).min' (hN'.image s.label) + 1
          else s.label v + 1
        { label := Function.update s.label v newLabel
          partner := Function.update s.partner v (some u)
          pending := match s.partner v with
            | none => rest
            | some y => y :: rest
          moves := s.moves + 1
          discarded := s.discarded }
      else
        { s with pending := rest, discarded := s.discarded + 1 }
    else
      { s with pending := rest, discarded := s.discarded + 1 }

/-- `lsaStep` leaves states with an empty pending stack unchanged. -/
@[simp]
theorem lsaStep_of_pending_eq_nil {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (B : ℕ) {s : LSAState U V} (h : s.pending = []) :
    lsaStep G B s = s := by simp [lsaStep, h]

/-- Sufficient iteration budget `|V| * (B + 1) + |U| + 1` for Local Search Allocation to
terminate on `U ⊕ V` with threshold `B`. -/
def lsaDefaultFuel (U V : Type*) [Fintype U] [Fintype V] (B : ℕ) : ℕ :=
  Fintype.card V * (B + 1) + Fintype.card U + 1

/-- Definitional unfolding of `SimpleGraph.lsaDefaultFuel`. -/
theorem lsaDefaultFuel_def (U V : Type*) [Fintype U] [Fintype V] (B : ℕ) :
    lsaDefaultFuel U V B = Fintype.card V * (B + 1) + Fintype.card U + 1 := rfl

/-- Terminal state obtained by running `lsaStep G B` for `lsaDefaultFuel U V B` steps from
`LSAState.init U V`. -/
noncomputable def lsaRun {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U] [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (B : ℕ) : LSAState U V :=
  (lsaStep G B)^[lsaDefaultFuel U V B] (LSAState.init U V)

/-- Definitional unfolding of `SimpleGraph.lsaRun`. -/
theorem lsaRun_def {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U] [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (B : ℕ) :
    lsaRun G B = (lsaStep G B)^[lsaDefaultFuel U V B] (LSAState.init U V) := rfl

/-- Total number of move steps executed by Local Search Allocation on `G` with threshold `B`. -/
noncomputable def lsaMoves {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U] [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (B : ℕ) : ℕ := (lsaRun G B).moves

/-- Definitional unfolding of `SimpleGraph.lsaMoves`. -/
theorem lsaMoves_def {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U] [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (B : ℕ) : lsaMoves G B = (lsaRun G B).moves := rfl

/-- Total number of left vertices discarded by Local Search Allocation on `G` with threshold `B`.
-/
noncomputable def lsaDiscarded {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U] [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (B : ℕ) : ℕ := (lsaRun G B).discarded

/-- Definitional unfolding of `SimpleGraph.lsaDiscarded`. -/
theorem lsaDiscarded_def {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U] [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (B : ℕ) : lsaDiscarded G B = (lsaRun G B).discarded := rfl

end AlgorithmDefs

/-! ### 2. Deterministic invariants, termination, and matching extraction -/

section DeterministicInvariants

/-- `lsaStep` discards `u` when `leftNeighbors G u` is empty. -/
theorem lsaStep_cons_of_not_nonempty {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (B : ℕ) {s : LSAState U V} {u : U} {rest : List U}
    (hpend : s.pending = u :: rest) (hN : ¬ (leftNeighbors G u).Nonempty) :
    lsaStep G B s = { s with pending := rest, discarded := s.discarded + 1 } := by
  rw [lsaStep, hpend]; dsimp only; split_ifs; rfl

/-- `lsaStep` discards `u` when the minimum neighbor label exceeds `B`. -/
theorem lsaStep_cons_of_gt {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (B : ℕ) {s : LSAState U V} {u : U} {rest : List U}
    (hpend : s.pending = u :: rest) (hN : (leftNeighbors G u).Nonempty)
    (hv_gt : B < s.label (minNeighbor (leftNeighbors G u) hN s.label)) :
    lsaStep G B s = { s with pending := rest, discarded := s.discarded + 1 } := by
  have hnot_le : ¬ s.label (minNeighbor (leftNeighbors G u) hN s.label) ≤ B := not_le.mpr hv_gt
  rw [lsaStep, hpend]; dsimp only; split_ifs; rfl

/-- `lsaStep` updates `label`, `partner`, and `pending` when the minimum neighbor label is `≤ B`.
-/
theorem lsaStep_cons_of_le {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (B : ℕ) {s : LSAState U V} {u : U} {rest : List U}
    (hpend : s.pending = u :: rest) (hN : (leftNeighbors G u).Nonempty)
    (hv_le : s.label (minNeighbor (leftNeighbors G u) hN s.label) ≤ B) :
    let v := minNeighbor (leftNeighbors G u) hN s.label
    let N' := (leftNeighbors G u).erase v
    let newLabel := if hN' : N'.Nonempty then
      (N'.image s.label).min' (hN'.image s.label) + 1 else s.label v + 1
    lsaStep G B s =
      { label := Function.update s.label v newLabel
        partner := Function.update s.partner v (some u)
        pending := match s.partner v with | none => rest | some y => y :: rest
        moves := s.moves + 1
        discarded := s.discarded } := by
  rw [lsaStep, hpend]; dsimp only; split_ifs with hN' <;> rfl

private lemma lsaStep_invariant {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (B : ℕ)
    (P : LSAState U V → Prop) (hinit : P (LSAState.init U V))
    (hmove : ∀ (s : LSAState U V) (u : U) (rest : List U)
      (_hpend : s.pending = u :: rest) (hN : (leftNeighbors G u).Nonempty)
      (_hv_le : s.label (minNeighbor (leftNeighbors G u) hN s.label) ≤ B),
      P s →
      let v := minNeighbor (leftNeighbors G u) hN s.label
      let N' := (leftNeighbors G u).erase v
      let newLabel := if hN' : N'.Nonempty then
        (N'.image s.label).min' (hN'.image s.label) + 1 else s.label v + 1
      P { label := Function.update s.label v newLabel
          partner := Function.update s.partner v (some u)
          pending := match s.partner v with | none => rest | some y => y :: rest
          moves := s.moves + 1
          discarded := s.discarded })
    (hdisc_gt : ∀ (s : LSAState U V) (u : U) (rest : List U)
      (_hpend : s.pending = u :: rest) (hN : (leftNeighbors G u).Nonempty)
      (_hv_gt : B < s.label (minNeighbor (leftNeighbors G u) hN s.label)),
      P s → P { s with pending := rest, discarded := s.discarded + 1 })
    (hdisc_emp : ∀ (s : LSAState U V) (u : U) (rest : List U)
      (_hpend : s.pending = u :: rest) (_hN : ¬ (leftNeighbors G u).Nonempty),
      P s → P { s with pending := rest, discarded := s.discarded + 1 }) :
    ∀ k : ℕ, P ((lsaStep G B)^[k] (LSAState.init U V))
  | 0 => hinit
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    set s := (lsaStep G B)^[k] (LSAState.init U V)
    have hs : P s := lsaStep_invariant G B P hinit hmove hdisc_gt hdisc_emp k
    cases hpend : s.pending with
    | nil => rw [lsaStep_of_pending_eq_nil G B hpend]; exact hs
    | cons u rest =>
      by_cases hN : (leftNeighbors G u).Nonempty
      · by_cases hv_le : s.label (minNeighbor (leftNeighbors G u) hN s.label) ≤ B
        · rw [lsaStep_cons_of_le G B hpend hN hv_le]; exact hmove s u rest hpend hN hv_le hs
        · have hv_gt := lt_of_not_ge hv_le
          rw [lsaStep_cons_of_gt G B hpend hN hv_gt]; exact hdisc_gt s u rest hpend hN hv_gt hs
      · rw [lsaStep_cons_of_not_nonempty G B hpend hN]; exact hdisc_emp s u rest hpend hN hs

private lemma sum_update_fn {V : Type*} [Fintype V] [DecidableEq V] (f : V → ℕ) (v : V) (c : ℕ) :
    (∑ w : V, Function.update f v c w) = c + ∑ w ∈ Finset.univ.erase v, f w := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  simp only [Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun w hw ↦ Function.update_of_ne (Finset.ne_of_mem_erase hw) c f

private def lsaPotential {U V : Type*} [Fintype V] (B : ℕ) (s : LSAState U V) : ℕ :=
  (∑ v : V, ((B + 1) - min (s.label v) (B + 1))) + s.pending.length

private lemma lsaStep_newLabel_ge {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (s : LSAState U V) (u : U)
    (hN : (leftNeighbors G u).Nonempty) :
    let v := minNeighbor (leftNeighbors G u) hN s.label
    let N' := (leftNeighbors G u).erase v
    let newLabel := if hN' : N'.Nonempty then
      (N'.image s.label).min' (hN'.image s.label) + 1 else s.label v + 1
    s.label v + 1 ≤ newLabel := by
  intro v N' newLabel
  dsimp only [newLabel]
  split_ifs with hN'
  · obtain ⟨v', hv', heq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hN'.image s.label))
    have hle : s.label v ≤ s.label v' :=
      minNeighbor_le (leftNeighbors G u) hN s.label (Finset.mem_of_mem_erase hv')
    omega
  · exact le_rfl

private lemma lsaPotential_step_lt {U V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (B : ℕ) (s : LSAState U V)
    (hne : s.pending ≠ []) :
    lsaPotential B (lsaStep G B s) + 1 ≤ lsaPotential B s := by
  cases hpend : s.pending with
  | nil => exact absurd hpend hne
  | cons u rest =>
    by_cases hN : (leftNeighbors G u).Nonempty
    · by_cases hv_le : s.label (minNeighbor (leftNeighbors G u) hN s.label) ≤ B
      · rw [lsaStep_cons_of_le G B hpend hN hv_le]
        set v := minNeighbor (leftNeighbors G u) hN s.label
        set N' := (leftNeighbors G u).erase v
        set newLabel := if hN' : N'.Nonempty then
          (N'.image s.label).min' (hN'.image s.label) + 1 else s.label v + 1
        have hge : s.label v + 1 ≤ newLabel := lsaStep_newLabel_ge G s u hN
        have hsum_new : (∑ w : V, ((B + 1) - min (Function.update s.label v newLabel w) (B + 1))) =
            ((B + 1) - min newLabel (B + 1)) +
              ∑ w ∈ Finset.univ.erase v, ((B + 1) - min (s.label w) (B + 1)) := by
          have hfn : (fun w : V ↦ (B + 1) - min (Function.update s.label v newLabel w) (B + 1)) =
              Function.update (fun w : V ↦ (B + 1) - min (s.label w) (B + 1)) v
                ((B + 1) - min newLabel (B + 1)) := by
            ext w; by_cases hw : w = v <;> simp [hw]
          rw [hfn, sum_update_fn]
        have hsum_old : (∑ w : V, ((B + 1) - min (s.label w) (B + 1))) =
            ((B + 1) - min (s.label v) (B + 1)) +
              ∑ w ∈ Finset.univ.erase v, ((B + 1) - min (s.label w) (B + 1)) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
        have hpend_len : (match s.partner v with | none => rest | some y => y :: rest).length ≤
            (u :: rest).length := by cases s.partner v <;> simp
        dsimp only [lsaPotential]
        rw [hsum_new, hsum_old, hpend]
        omega
      · rw [lsaStep_cons_of_gt G B hpend hN (lt_of_not_ge hv_le)]
        dsimp only [lsaPotential]; rw [hpend]; simp only [List.length_cons]; omega
    · rw [lsaStep_cons_of_not_nonempty G B hpend hN]
      dsimp only [lsaPotential]; rw [hpend]; simp only [List.length_cons]; omega

/-- Local Search Allocation always terminates with an empty pending stack within
`lsaDefaultFuel U V B` steps. -/
theorem lsaRun_pending_eq_nil {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (B : ℕ) :
    (lsaRun G B).pending = [] := by
  have hiter : ∀ k : ℕ, ((lsaStep G B)^[k] (LSAState.init U V)).pending = [] ∨
      lsaPotential B ((lsaStep G B)^[k] (LSAState.init U V)) + k ≤
        lsaPotential B (LSAState.init U V) := by
    intro k; induction k with
    | zero => exact Or.inr (by simp)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set s := (lsaStep G B)^[k] (LSAState.init U V)
      rcases ih with hnil | hpot
      · exact Or.inl (by rw [lsaStep_of_pending_eq_nil G B hnil, hnil])
      · by_cases hnil : s.pending = []
        · exact Or.inl (by rw [lsaStep_of_pending_eq_nil G B hnil, hnil])
        · have hdrop := lsaPotential_step_lt G B s hnil; exact Or.inr (by omega)
  have hinit_pot : lsaPotential B (LSAState.init U V) =
      Fintype.card V * (B + 1) + Fintype.card U := by
    simp [lsaPotential, LSAState.init, Finset.length_toList]
  rcases hiter (lsaDefaultFuel U V B) with hnil | hpot
  · exact hnil
  · by_contra hne
    have hpos : 1 ≤ (lsaRun G B).pending.length := List.length_pos_iff.mpr hne
    have hle : (lsaRun G B).pending.length ≤ lsaPotential B (lsaRun G B) := Nat.le_add_left _ _
    rw [← lsaRun_def, hinit_pot, lsaDefaultFuel_def] at hpot
    omega

private def matchedLeftSet {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    (s : LSAState U V) : Finset U :=
  Finset.univ.filter fun u : U ↦ ∃ v : V, s.partner v = some u

private def matchedRightSet {U V : Type*} [Fintype V]
    (s : LSAState U V) : Finset V :=
  Finset.univ.filter fun v : V ↦ s.partner v ≠ none

private structure LSAInv {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (B : ℕ) (s : LSAState U V) : Prop where
  partner_adj : ∀ v : V, ∀ u : U, s.partner v = some u → G.Adj (Sum.inl u) (Sum.inr v)
  partner_inj : ∀ v₁ v₂ : V, ∀ u : U, s.partner v₁ = some u → s.partner v₂ = some u → v₁ = v₂
  nodup_pending : s.pending.Nodup
  disjoint_pending : ∀ v : V, ∀ u : U, s.partner v = some u → u ∉ s.pending
  partner_none_iff : ∀ v : V, s.partner v = none ↔ s.label v = 0
  card_sum : (matchedLeftSet s).card + s.pending.length + s.discarded = Fintype.card U
  moves_le_sum_min : s.moves ≤ ∑ v : V, min (s.label v) (B + 1)
  label_le_moves : ∀ v : V, s.label v ≤ s.moves
  matched_label_le : ∀ v : V, ∀ u : U, s.partner v = some u →
    ∀ v' ∈ (leftNeighbors G u).erase v, s.label v ≤ s.label v' + 1

private lemma lsaInv_init {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (B : ℕ) :
    LSAInv G B (LSAState.init U V) where
  partner_adj _ _ h := by simp at h
  partner_inj _ _ _ h _ := by simp at h
  nodup_pending := Finset.nodup_toList _
  disjoint_pending _ _ h := by simp at h
  partner_none_iff _ := by simp
  card_sum := by
    have hemp : matchedLeftSet (LSAState.init U V) = ∅ := by ext u; simp [matchedLeftSet]
    simp [hemp, Finset.length_toList]
  moves_le_sum_min := by simp
  label_le_moves _ := by simp
  matched_label_le _ _ h := by simp at h

private lemma lsaInv_move {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (B : ℕ) (s : LSAState U V) (u : U)
    (rest : List U) (hpend : s.pending = u :: rest) (hN : (leftNeighbors G u).Nonempty)
    (hv_le : s.label (minNeighbor (leftNeighbors G u) hN s.label) ≤ B)
    (hinv : LSAInv G B s) :
    let v := minNeighbor (leftNeighbors G u) hN s.label
    let N' := (leftNeighbors G u).erase v
    let newLabel := if hN' : N'.Nonempty then
      (N'.image s.label).min' (hN'.image s.label) + 1 else s.label v + 1
    LSAInv G B
      { label := Function.update s.label v newLabel
        partner := Function.update s.partner v (some u)
        pending := match s.partner v with | none => rest | some y => y :: rest
        moves := s.moves + 1
        discarded := s.discarded } := by
  intro v N' newLabel
  let s' : LSAState U V :=
    { label := Function.update s.label v newLabel
      partner := Function.update s.partner v (some u)
      pending := match s.partner v with | none => rest | some y => y :: rest
      moves := s.moves + 1
      discarded := s.discarded }
  change LSAInv G B s'
  have hnew_ge : s.label v + 1 ≤ newLabel := lsaStep_newLabel_ge G s u hN
  have hnew_le_moves : newLabel ≤ s.moves + 1 := by
    dsimp only [newLabel]; split_ifs with hN'
    · obtain ⟨v', _, heq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hN'.image s.label))
      have hle := hinv.label_le_moves v'; omega
    · have hle := hinv.label_le_moves v; omega
  have hlabel_mono : ∀ w : V, s.label w ≤ s'.label w := by
    intro w; dsimp only [s']; by_cases hw : w = v
    · rw [hw]; simp only [Function.update_self]; omega
    · simp only [Function.update_of_ne hw, le_rfl]
  have hu_mem : u ∈ s.pending := by simp [hpend]
  have hu_not_matched : ∀ w : V, s.partner w ≠ some u := fun w hw ↦
    hinv.disjoint_pending w u hw hu_mem
  have hnodup_cons : u ∉ rest ∧ rest.Nodup := by
    have hn := hinv.nodup_pending; rw [hpend] at hn; exact List.nodup_cons.mp hn
  have hcs_old := hinv.card_sum
  refine
    { partner_adj := fun w u' hw ↦ ?_
      partner_inj := fun w₁ w₂ u' hw₁ hw₂ ↦ ?_
      nodup_pending := ?_
      disjoint_pending := fun w u' hw hu'_mem ↦ ?_
      partner_none_iff := fun w ↦ ?_
      card_sum := ?_
      moves_le_sum_min := ?_
      label_le_moves := fun w ↦ ?_
      matched_label_le := fun w u' hw v' hv' ↦ ?_ }
  · dsimp only [s'] at hw; by_cases hwv : w = v
    · rw [hwv, Function.update_self, Option.some.injEq] at hw
      rw [← hw, hwv]
      exact (mem_leftNeighbors G u v).mp (minNeighbor_mem (leftNeighbors G u) hN s.label)
    · rw [Function.update_of_ne hwv] at hw; exact hinv.partner_adj w u' hw
  · dsimp only [s'] at hw₁ hw₂; by_cases h₁ : w₁ = v <;> by_cases h₂ : w₂ = v
    · exact h₁.trans h₂.symm
    · rw [h₁, Function.update_self, Option.some.injEq] at hw₁
      rw [Function.update_of_ne h₂] at hw₂; exact absurd (hw₁ ▸ hw₂) (hu_not_matched w₂)
    · rw [Function.update_of_ne h₁] at hw₁
      rw [h₂, Function.update_self, Option.some.injEq] at hw₂
      exact absurd (hw₂ ▸ hw₁) (hu_not_matched w₁)
    · rw [Function.update_of_ne h₁] at hw₁; rw [Function.update_of_ne h₂] at hw₂
      exact hinv.partner_inj w₁ w₂ u' hw₁ hw₂
  · dsimp only [s']; cases hpv : s.partner v with
    | none => exact hnodup_cons.2
    | some y =>
      refine List.nodup_cons.mpr ⟨fun hy ↦ ?_, hnodup_cons.2⟩
      exact hinv.disjoint_pending v y hpv (by simp [hpend, hy])
  · dsimp only [s'] at hw hu'_mem
    have hu'_not_pend : u' ∉ rest := by
      by_cases hwv : w = v
      · rw [hwv, Function.update_self, Option.some.injEq] at hw; rw [← hw]; exact hnodup_cons.1
      · rw [Function.update_of_ne hwv] at hw
        exact fun hmem ↦ hinv.disjoint_pending w u' hw (by simp [hpend, hmem])
    cases hpv : s.partner v with
    | none => rw [hpv] at hu'_mem; exact hu'_not_pend hu'_mem
    | some y =>
      rw [hpv] at hu'_mem
      rcases List.mem_cons.mp hu'_mem with rfl | hmem
      · by_cases hwv : w = v
        · rw [hwv, Function.update_self, Option.some.injEq] at hw
          rw [← hw] at hpv; exact hinv.disjoint_pending v u hpv hu_mem
        · rw [Function.update_of_ne hwv] at hw; exact hwv (hinv.partner_inj w v u' hw hpv)
      · exact hu'_not_pend hmem
  · dsimp only [s']; by_cases hwv : w = v
    · rw [hwv]; simp only [Function.update_self, reduceCtorEq, false_iff]; omega
    · rw [Function.update_of_ne hwv, Function.update_of_ne hwv]; exact hinv.partner_none_iff w
  · have hu_not_M : u ∉ matchedLeftSet s := by
      simp only [matchedLeftSet, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
      exact hu_not_matched
    cases hpv : s.partner v with
    | none =>
      have hset : matchedLeftSet s' = insert u (matchedLeftSet s) := by
        ext u'; simp only [matchedLeftSet, s', Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert]
        constructor
        · rintro ⟨w, hw⟩; by_cases hwv : w = v
          · rw [hwv, Function.update_self, Option.some.injEq] at hw; exact Or.inl hw.symm
          · rw [Function.update_of_ne hwv] at hw; exact Or.inr ⟨w, hw⟩
        · rintro (hu'_eq | ⟨w, hw⟩)
          · rw [hu'_eq]; exact ⟨v, Function.update_self v (some u) s.partner⟩
          · by_cases hwv : w = v
            · rw [hwv, hpv] at hw; cases hw
            · exact ⟨w, by rw [Function.update_of_ne hwv]; exact hw⟩
      have hlen : s'.pending.length = rest.length := by simp [s', hpv]
      have hlen_old : s.pending.length = rest.length + 1 := by simp [hpend]
      have hdisc : s'.discarded = s.discarded := rfl
      rw [hset, Finset.card_insert_of_notMem hu_not_M, hlen, hdisc]; omega
    | some y =>
      have hy_M : y ∈ matchedLeftSet s := by
        simp only [matchedLeftSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨v, hpv⟩
      have hset : matchedLeftSet s' = insert u ((matchedLeftSet s).erase y) := by
        ext u'; simp only [matchedLeftSet, s', Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨w, hw⟩; by_cases hwv : w = v
          · rw [hwv, Function.update_self, Option.some.injEq] at hw; exact Or.inl hw.symm
          · rw [Function.update_of_ne hwv] at hw
            refine Or.inr ⟨fun h ↦ hwv (hinv.partner_inj w v u' hw (h ▸ hpv)), w, hw⟩
        · rintro (hu'_eq | ⟨hu'y, w, hw⟩)
          · rw [hu'_eq]; exact ⟨v, Function.update_self v (some u) s.partner⟩
          · by_cases hwv : w = v
            · rw [hwv, hpv, Option.some.injEq] at hw; exact absurd hw.symm hu'y
            · exact ⟨w, by rw [Function.update_of_ne hwv]; exact hw⟩
      have hu_not_erase : u ∉ (matchedLeftSet s).erase y :=
        fun h ↦ hu_not_M (Finset.mem_of_mem_erase h)
      have hlen : s'.pending.length = s.pending.length := by simp [s', hpend, hpv]
      have hdisc : s'.discarded = s.discarded := rfl
      have hpos : 1 ≤ (matchedLeftSet s).card := Finset.card_pos.mpr ⟨y, hy_M⟩
      rw [hset, Finset.card_insert_of_notMem hu_not_erase, Finset.card_erase_of_mem hy_M,
        hlen, hdisc]; omega
  · have hfn : (fun w : V ↦ min (s'.label w) (B + 1)) =
        Function.update (fun w : V ↦ min (s.label w) (B + 1)) v (min newLabel (B + 1)) := by
      ext w; dsimp only [s']; by_cases hw : w = v <;> simp [hw]
    have hsum_old : (∑ w : V, min (s.label w) (B + 1)) =
        min (s.label v) (B + 1) + ∑ w ∈ Finset.univ.erase v, min (s.label w) (B + 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    have hv_le' : s.label v ≤ B := hv_le
    have hmin_old : min (s.label v) (B + 1) = s.label v := Nat.min_eq_left (by omega)
    have hprev := hinv.moves_le_sum_min
    rw [hsum_old, hmin_old] at hprev
    dsimp only [s']; rw [hfn, sum_update_fn]
    by_cases hleB : newLabel ≤ B + 1
    · rw [Nat.min_eq_left hleB]; omega
    · rw [Nat.min_eq_right (by omega)]; omega
  · dsimp only [s']; by_cases hwv : w = v
    · rw [hwv]; simp only [Function.update_self]; exact hnew_le_moves
    · rw [Function.update_of_ne hwv]; exact (hinv.label_le_moves w).trans (Nat.le_succ _)
  · by_cases hwv : w = v
    · rw [hwv] at hw hv'
      dsimp only [s'] at hw
      simp only [Function.update_self, Option.some.injEq] at hw
      rw [← hw] at hv'
      have hN' : N'.Nonempty := ⟨v', hv'⟩
      have hmin_le : (N'.image s.label).min' (hN'.image s.label) ≤ s.label v' :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ hv')
      have hnl : newLabel ≤ s.label v' + 1 := by
        dsimp only [newLabel]; split_ifs; omega
      have hsw : s'.label w = newLabel := by dsimp only [s']; rw [hwv, Function.update_self]
      rw [hsw]
      exact hnl.trans (Nat.add_le_add_right (hlabel_mono v') 1)
    · dsimp only [s'] at hw ⊢
      rw [Function.update_of_ne hwv] at hw ⊢
      exact (hinv.matched_label_le w u' hw v' hv').trans (Nat.add_le_add_right (hlabel_mono v') 1)

private lemma lsaInv_discard {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (B : ℕ) (s : LSAState U V) (u : U)
    (rest : List U) (hpend : s.pending = u :: rest) (hinv : LSAInv G B s) :
    LSAInv G B { s with pending := rest, discarded := s.discarded + 1 } where
  partner_adj := hinv.partner_adj
  partner_inj := hinv.partner_inj
  nodup_pending := (List.nodup_cons.mp (hpend ▸ hinv.nodup_pending)).2
  disjoint_pending w u' hw hmem := hinv.disjoint_pending w u' hw (by simp [hpend, hmem])
  partner_none_iff := hinv.partner_none_iff
  card_sum := by
    have hlen : s.pending.length = rest.length + 1 := by simp [hpend]
    have hcs := hinv.card_sum; dsimp only
    change (matchedLeftSet s).card + rest.length + (s.discarded + 1) = Fintype.card U; omega
  moves_le_sum_min := hinv.moves_le_sum_min
  label_le_moves := hinv.label_le_moves
  matched_label_le := hinv.matched_label_le

private lemma lsaInv_run {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (B : ℕ) :
    LSAInv G B (lsaRun G B) := by
  rw [lsaRun_def]
  exact lsaStep_invariant G B (LSAInv G B) (lsaInv_init G B)
    (lsaInv_move G B) (fun s u rest hpend _ _ ↦ lsaInv_discard G B s u rest hpend)
    (fun s u rest hpend _ ↦ lsaInv_discard G B s u rest hpend) _

/-- Worst-case move bound: Local Search Allocation executes at most `Fintype.card V * (B + 1)`
moves on any graph `G : SimpleGraph (U ⊕ V)`. -/
theorem lsaMoves_le_mul_succ {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (B : ℕ) :
    lsaMoves G B ≤ Fintype.card V * (B + 1) := by
  classical
  have hinv := lsaInv_run G B
  calc
    lsaMoves G B = (lsaRun G B).moves := rfl
    _ ≤ ∑ v : V, min ((lsaRun G B).label v) (B + 1) := hinv.moves_le_sum_min
    _ ≤ ∑ _v : V, (B + 1) := Finset.sum_le_sum fun v _ ↦ Nat.min_le_right _ _
    _ = Fintype.card V * (B + 1) := by simp

/-- Matching subgraph of `G` extracted from the terminal assignment `(lsaRun G B).partner`. -/
noncomputable def lsaMatching {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U] [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (B : ℕ) : G.Subgraph where
  verts := {x | match x with
    | Sum.inl u => ∃ v, (lsaRun G B).partner v = some u
    | Sum.inr v => (lsaRun G B).partner v ≠ none}
  Adj x y := (∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (lsaRun G B).partner v = some u) ∨
    (∃ u v, y = Sum.inl u ∧ x = Sum.inr v ∧ (lsaRun G B).partner v = some u)
  adj_sub := by
    classical
    have hinv := lsaInv_run G B
    rintro x y (⟨u, v, rfl, rfl, hp⟩ | ⟨u, v, rfl, rfl, hp⟩)
    · exact hinv.partner_adj v u hp
    · exact (hinv.partner_adj v u hp).symm
  edge_vert := by
    rintro x y (⟨u, v, rfl, _, hp⟩ | ⟨u, v, _, rfl, hp⟩)
    · exact ⟨v, hp⟩
    · simp [hp]
  symm := ⟨fun _ _ h ↦ h.symm⟩

/-- Left-vertex membership characterization for `SimpleGraph.lsaMatching`. -/
@[simp, grind =]
theorem mem_lsaMatching_verts_inl {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (B : ℕ) (u : U) :
    Sum.inl u ∈ (lsaMatching G B).verts ↔ ∃ v, (lsaRun G B).partner v = some u :=
  Iff.rfl

/-- Right-vertex membership characterization for `SimpleGraph.lsaMatching`. -/
@[simp, grind =]
theorem mem_lsaMatching_verts_inr {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (B : ℕ) (v : V) :
    Sum.inr v ∈ (lsaMatching G B).verts ↔ (lsaRun G B).partner v ≠ none :=
  Iff.rfl

/-- Left-to-right adjacency characterization for `SimpleGraph.lsaMatching`. -/
@[simp, grind =]
theorem lsaMatching_adj_inl_inr {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (B : ℕ) (u : U) (v : V) :
    (lsaMatching G B).Adj (Sum.inl u) (Sum.inr v) ↔ (lsaRun G B).partner v = some u := by
  constructor
  · rintro (⟨u', v', hu, hv, hp⟩ | ⟨_, _, h, _, _⟩)
    · cases Sum.inl.inj hu; cases Sum.inr.inj hv; exact hp
    · cases h
  · intro hp; exact Or.inl ⟨u, v, rfl, rfl, hp⟩

/-- Right-to-left adjacency characterization for `SimpleGraph.lsaMatching`. -/
@[simp, grind =]
theorem lsaMatching_adj_inr_inl {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (B : ℕ) (v : V) (u : U) :
    (lsaMatching G B).Adj (Sum.inr v) (Sum.inl u) ↔ (lsaRun G B).partner v = some u := by
  constructor
  · rintro (⟨_, _, h, _, _⟩ | ⟨u', v', hu, hv, hp⟩)
    · cases h
    · cases Sum.inl.inj hu; cases Sum.inr.inj hv; exact hp
  · intro hp; exact Or.inr ⟨u, v, rfl, rfl, hp⟩

/-- General adjacency characterization for `SimpleGraph.lsaMatching`. -/
theorem lsaMatching_adj_iff {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (B : ℕ) (x y : U ⊕ V) :
    (lsaMatching G B).Adj x y ↔
      (∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (lsaRun G B).partner v = some u) ∨
      (∃ u v, y = Sum.inl u ∧ x = Sum.inr v ∧ (lsaRun G B).partner v = some u) :=
  Iff.rfl

/-- `lsaMatching G B` is always a valid matching subgraph of `G`. -/
theorem lsaMatching_isMatching {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (B : ℕ) :
    (lsaMatching G B).IsMatching := by
  classical
  have hinv := lsaInv_run G B
  rintro (u | v) hx
  · obtain ⟨v, hv⟩ := (mem_lsaMatching_verts_inl G B u).mp hx
    refine ⟨Sum.inr v, (lsaMatching_adj_inl_inr G B u v).mpr hv, ?_⟩
    rintro (u' | v') hadj
    · rcases hadj with ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> cases h
    · rw [lsaMatching_adj_inl_inr] at hadj
      exact congrArg Sum.inr (hinv.partner_inj v' v u hadj hv)
  · have hne : (lsaRun G B).partner v ≠ none := (mem_lsaMatching_verts_inr G B v).mp hx
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hne
    refine ⟨Sum.inl u, (lsaMatching_adj_inr_inl G B v u).mpr hu, ?_⟩
    rintro (u' | v') hadj
    · rw [lsaMatching_adj_inr_inl] at hadj
      rw [hu, Option.some.injEq] at hadj
      exact congrArg Sum.inl hadj.symm
    · rcases hadj with ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ <;> cases h

/-- If Local Search Allocation terminates with zero discarded vertices, then every left vertex
is covered by `lsaMatching G B`. -/
theorem lsaMatching_isLeftPerfect_of_discarded_eq_zero {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (B : ℕ)
    (h : lsaDiscarded G B = 0) :
    ∀ u : U, Sum.inl u ∈ (lsaMatching G B).verts := by
  classical
  have hinv := lsaInv_run G B
  have hnil : (lsaRun G B).pending = [] := lsaRun_pending_eq_nil G B
  have hcs := hinv.card_sum
  rw [hnil, List.length_nil, ← lsaDiscarded_def, h] at hcs
  have heq : matchedLeftSet (lsaRun G B) = Finset.univ :=
    Finset.eq_univ_of_card _ (by omega)
  intro u
  have hu : u ∈ matchedLeftSet (lsaRun G B) := heq ▸ Finset.mem_univ u
  simpa [matchedLeftSet] using hu

/-- If Local Search Allocation terminates with zero discarded vertices, then `G` admits a
left-perfect matching. -/
theorem lsaHasLeftPerfectMatching {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (B : ℕ)
    (h : lsaDiscarded G B = 0) :
    G.HasLeftPerfectMatching :=
  ⟨lsaMatching G B, lsaMatching_isMatching G B,
    lsaMatching_isLeftPerfect_of_discarded_eq_zero G B h⟩

end DeterministicInvariants

/-! ### 3. Exact linear behavior, alternating-path threshold, and sharpness witnesses -/

section BaseCaseAndSharpness

/-- When the right neighborhoods `{leftNeighbors G u}` are nonempty and pairwise disjoint, Local
Search Allocation discards `0` vertices, produces a left-perfect matching, and executes
exactly `Fintype.card U` moves for every threshold `B`. -/
theorem lsa_exact_linear_of_pairwiseDisjoint {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (B : ℕ)
    (hne : ∀ u : U, (leftNeighbors G u).Nonempty)
    (hdisj : Pairwise (fun u₁ u₂ : U ↦ Disjoint (leftNeighbors G u₁) (leftNeighbors G u₂))) :
    lsaDiscarded G B = 0 ∧
      (∀ u : U, Sum.inl u ∈ (lsaMatching G B).verts) ∧
      lsaMoves G B = Fintype.card U := by
  classical
  let P : LSAState U V → Prop := fun s ↦
    LSAInv G B s ∧
    s.discarded = 0 ∧
    s.moves + s.pending.length = Fintype.card U ∧
    (∀ u ∈ s.pending, ∀ v ∈ leftNeighbors G u, s.label v = 0)
  have hP : ∀ k : ℕ, P ((lsaStep G B)^[k] (LSAState.init U V)) := by
    refine lsaStep_invariant G B P ?_ ?_ ?_ ?_
    · refine ⟨lsaInv_init G B, rfl, ?_, fun _ _ v _ ↦ rfl⟩
      simp [Finset.length_toList]
    · rintro s u rest hpend hN hv_le ⟨hinv, hdisc, hsum, hfree⟩
      dsimp only
      set v := minNeighbor (leftNeighbors G u) hN s.label
      have hv_mem : v ∈ leftNeighbors G u := minNeighbor_mem (leftNeighbors G u) hN s.label
      have hv_zero : s.label v = 0 := hfree u (by simp [hpend]) v hv_mem
      have hpv_none : s.partner v = none := (hinv.partner_none_iff v).mpr hv_zero
      have hnodup : u ∉ rest := by
        have hn := hinv.nodup_pending; rw [hpend] at hn; exact (List.nodup_cons.mp hn).1
      refine ⟨lsaInv_move G B s u rest hpend hN hv_le hinv, hdisc, ?_, ?_⟩
      · rw [hpv_none]; dsimp only
        have hlen : s.pending.length = rest.length + 1 := by simp [hpend]
        omega
      · rw [hpv_none]; dsimp only
        intro u' hu' w hw
        have hu'_ne : u' ≠ u := fun h ↦ hnodup (h ▸ hu')
        have hw_ne : w ≠ v := fun h ↦ Finset.disjoint_left.mp (hdisj hu'_ne) hw (h ▸ hv_mem)
        rw [Function.update_of_ne hw_ne]
        exact hfree u' (by simp [hpend, hu']) w hw
    · rintro s u rest hpend hN hv_gt ⟨_, _, _, hfree⟩
      have hv_zero : s.label (minNeighbor (leftNeighbors G u) hN s.label) = 0 :=
        hfree u (by simp [hpend]) _ (minNeighbor_mem (leftNeighbors G u) hN s.label)
      omega
    · rintro _ u _ _ hN _
      exact absurd (hne u) hN
  obtain ⟨_, hdisc, hsum, _⟩ := hP (lsaDefaultFuel U V B)
  rw [← lsaRun_def] at hdisc hsum
  have hnil : (lsaRun G B).pending = [] := lsaRun_pending_eq_nil G B
  rw [hnil, List.length_nil, add_zero] at hsum
  exact ⟨hdisc, lsaMatching_isLeftPerfect_of_discarded_eq_zero G B hdisc, hsum⟩

private def altStep {U V : Type*} (s : LSAState U V) (π : U → V) (v : V) : V :=
  match s.partner v with
  | none => v
  | some u => π u

private def altSeq {U V : Type*} (s : LSAState U V) (π : U → V) (u : U) : ℕ → V
  | 0 => π u
  | j + 1 => altStep s π (altSeq s π u j)

private lemma altSeq_inj {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (B : ℕ) (s : LSAState U V)
    (hinv : LSAInv G B s) (π : U → V) (hπ_inj : Function.Injective π) (u : U)
    (hu : u ∈ s.pending) :
    ∀ i d : ℕ, (∀ m ≤ i + d, s.partner (altSeq s π u m) ≠ none) →
      altSeq s π u i = altSeq s π u (i + d) → d = 0 := by
  intro i
  induction i with
  | zero =>
    intro d hmatched heq
    cases d with
    | zero => rfl
    | succ d' =>
      obtain ⟨u', hu'⟩ := Option.ne_none_iff_exists'.mp (hmatched d' (by omega))
      have hstep : altSeq s π u (d' + 1) = π u' := by rw [altSeq, altStep, hu']
      rw [zero_add, hstep] at heq
      have hu_eq : u = u' := hπ_inj heq
      rw [← hu_eq] at hu'
      exact absurd hu (hinv.disjoint_pending _ u hu')
  | succ i ih =>
    intro d hmatched heq
    cases d with
    | zero => rfl
    | succ d' =>
      obtain ⟨u₁, hu₁⟩ := Option.ne_none_iff_exists'.mp (hmatched i (by omega))
      obtain ⟨u₂, hu₂⟩ := Option.ne_none_iff_exists'.mp (hmatched (i + d' + 1) (by omega))
      have hs₁ : altSeq s π u (i + 1) = π u₁ := by rw [altSeq, altStep, hu₁]
      have hidx : i + 1 + (d' + 1) = (i + d' + 1) + 1 := by omega
      have hs₂ : altSeq s π u (i + 1 + (d' + 1)) = π u₂ := by
        rw [hidx, altSeq, altStep, hu₂]
      rw [hs₁, hs₂] at heq
      have hu_eq : u₁ = u₂ := hπ_inj heq
      rw [← hu_eq] at hu₂
      have hv_eq : altSeq s π u i = altSeq s π u (i + (d' + 1)) :=
        hinv.partner_inj _ _ u₁ hu₁ hu₂
      have hd_zero := ih (d' + 1) (fun m hm ↦ hmatched m (by omega)) hv_eq
      omega

private lemma alternating_path_label_le {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (B : ℕ)
    (s : LSAState U V) (hinv : LSAInv G B s) (π : U → V) (hπ_inj : Function.Injective π)
    (hπ_adj : ∀ u : U, G.Adj (Sum.inl u) (Sum.inr (π u))) (u : U) (hu : u ∈ s.pending) :
    s.label (π u) ≤ Fintype.card V - 1 := by
  let M_V := matchedRightSet s
  have hMV_card : M_V.card ≤ Fintype.card V - 1 := by
    let f : V → U := fun v ↦ match s.partner v with | some u' => u' | none => u
    have hle : M_V.card ≤ (Finset.univ.erase u).card := by
      refine Finset.card_le_card_of_injOn f (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_)
      · have hv' : s.partner v ≠ none := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
        obtain ⟨u', hu'⟩ := Option.ne_none_iff_exists'.mp hv'
        refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩
        have hfu : f v = u := h
        dsimp only [f] at hfu; rw [hu'] at hfu; dsimp only at hfu
        rw [hfu] at hu'
        exact hinv.disjoint_pending v u hu' hu
      · have hv₁' : s.partner v₁ ≠ none := (Finset.mem_filter.mp (Finset.mem_coe.mp hv₁)).2
        have hv₂' : s.partner v₂ ≠ none := (Finset.mem_filter.mp (Finset.mem_coe.mp hv₂)).2
        obtain ⟨u₁, hu₁⟩ := Option.ne_none_iff_exists'.mp hv₁'
        obtain ⟨u₂, hu₂⟩ := Option.ne_none_iff_exists'.mp hv₂'
        dsimp only [f] at heq; rw [hu₁, hu₂] at heq; dsimp only at heq
        rw [← heq] at hu₂
        exact hinv.partner_inj v₁ v₂ u₁ hu₁ hu₂
    have hcard_UV : Fintype.card U ≤ Fintype.card V := Fintype.card_le_of_injective π hπ_inj
    have hcard_U : 1 ≤ Fintype.card U := Fintype.card_pos_iff.mpr ⟨u⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at hle
    omega
  have hex_free : ∃ r ≤ M_V.card, s.partner (altSeq s π u r) = none := by
    by_contra! hall
    have hinj : Set.InjOn (altSeq s π u) (Finset.range (M_V.card + 1) : Set ℕ) := by
      intro a ha b hb heq
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      rcases le_or_gt a b with hab | hba
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        have hd := altSeq_inj G B s hinv π hπ_inj u hu a d (fun m hm ↦ hall m (by omega)) heq
        omega
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba.le
        have hd := altSeq_inj G B s hinv π hπ_inj u hu b d
          (fun m hm ↦ hall m (by omega)) heq.symm
        omega
    have hsub : (Finset.range (M_V.card + 1)).image (altSeq s π u) ⊆ M_V := by
      intro v hv
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv
      rw [Finset.mem_range] at hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall m (by omega)⟩
    have hcard_img := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard_img
    omega
  classical
  let r := Nat.find hex_free
  have hr_spec : r ≤ M_V.card ∧ s.partner (altSeq s π u r) = none := Nat.find_spec hex_free
  have hr_min : ∀ j < r, s.partner (altSeq s π u j) ≠ none := by
    intro j hj; have hnot := Nat.find_min hex_free hj; push Not at hnot
    exact hnot (hj.le.trans hr_spec.1)
  have hback : ∀ t ≤ r, s.label (altSeq s π u (r - t)) ≤ t := by
    intro t
    induction t with
    | zero => intro _; rw [Nat.sub_zero, (hinv.partner_none_iff _).mp hr_spec.2]
    | succ t ih =>
      intro ht
      set j := r - (t + 1)
      have hj_lt : j < r := by omega
      have hj_succ : j + 1 = r - t := by omega
      obtain ⟨u_j, hu_j⟩ := Option.ne_none_iff_exists'.mp (hr_min j hj_lt)
      have hseq_succ : altSeq s π u (j + 1) = π u_j := by rw [altSeq, altStep, hu_j]
      have hne_step : altSeq s π u (j + 1) ≠ altSeq s π u j := by
        by_cases hjr : j + 1 = r
        · intro heq; rw [hjr] at heq; exact hr_min j hj_lt (heq ▸ hr_spec.2)
        · intro heq
          have hd := altSeq_inj G B s hinv π hπ_inj u hu j 1
            (fun m hm ↦ hr_min m (by omega)) heq.symm
          omega
      have hmem_erase : altSeq s π u (j + 1) ∈ (leftNeighbors G u_j).erase (altSeq s π u j) := by
        refine Finset.mem_erase.mpr ⟨hne_step, ?_⟩
        rw [hseq_succ, mem_leftNeighbors]; exact hπ_adj u_j
      have hstep_le := hinv.matched_label_le (altSeq s π u j) u_j hu_j _ hmem_erase
      have ih_t := ih (by omega); rw [← hj_succ] at ih_t; omega
  have h0 := hback r le_rfl; rw [Nat.sub_self] at h0
  exact h0.trans (hr_spec.1.trans hMV_card)

/-- Alternating-path completeness theorem: if `G` admits an injective left-to-right matching
`π : U → V` and the label cap satisfies `Fintype.card V ≤ B + 1` (in particular for `B ≥ |V|`),
then Local Search Allocation discards zero vertices and recovers a left-perfect matching. -/
theorem lsaDiscarded_eq_zero_of_exists_injective {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (B : ℕ)
    (hmatch : ∃ π : U → V, Function.Injective π ∧ ∀ u : U, G.Adj (Sum.inl u) (Sum.inr (π u)))
    (hcap : Fintype.card V ≤ B + 1) :
    lsaDiscarded G B = 0 ∧ ∀ u : U, Sum.inl u ∈ (lsaMatching G B).verts := by
  classical
  obtain ⟨π, hπ_inj, hπ_adj⟩ := hmatch
  have hP : ∀ k : ℕ,
      LSAInv G B ((lsaStep G B)^[k] (LSAState.init U V)) ∧
      ((lsaStep G B)^[k] (LSAState.init U V)).discarded = 0 := by
    refine lsaStep_invariant G B (fun s ↦ LSAInv G B s ∧ s.discarded = 0)
      ⟨lsaInv_init G B, rfl⟩ ?_ ?_ ?_
    · rintro s u rest hpend hN hv_le ⟨hinv, hdisc⟩
      exact ⟨lsaInv_move G B s u rest hpend hN hv_le hinv, hdisc⟩
    · rintro s u rest hpend hN hv_gt ⟨hinv, _⟩
      have hle_π := alternating_path_label_le G B s hinv π hπ_inj hπ_adj u (by simp [hpend])
      have hmin_le := minNeighbor_le (leftNeighbors G u) hN s.label
        ((mem_leftNeighbors G u (π u)).mpr (hπ_adj u))
      omega
    · rintro _ u _ _ hN _
      exact absurd ⟨π u, (mem_leftNeighbors G u (π u)).mpr (hπ_adj u)⟩ hN
  have hdisc : lsaDiscarded G B = 0 := (hP (lsaDefaultFuel U V B)).2
  exact ⟨hdisc, lsaMatching_isLeftPerfect_of_discarded_eq_zero G B hdisc⟩

/-- Alternating-path completeness for bipartite graphs: if `G` is bipartite and admits a
left-perfect matching and `Fintype.card V ≤ B + 1`, then `lsaDiscarded G B = 0` and
`lsaMatching G B` covers all of `U`. -/
theorem lsaDiscarded_eq_zero_of_hasLeftPerfectMatching {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (B : ℕ)
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hmatch : G.HasLeftPerfectMatching) (hcap : Fintype.card V ≤ B + 1) :
    lsaDiscarded G B = 0 ∧ ∀ u : U, Sum.inl u ∈ (lsaMatching G B).verts :=
  lsaDiscarded_eq_zero_of_exists_injective G B
    ((hasLeftPerfectMatching_iff_exists_injective G hbip).mp hmatch) hcap

/-- When `Fintype.card V < Fintype.card U`, Local Search Allocation discards at least one left
vertex for every threshold `B`. -/
theorem lsa_not_leftPerfect_of_card_lt {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (B : ℕ)
    (hlt : Fintype.card V < Fintype.card U) :
    1 ≤ lsaDiscarded G B := by
  classical
  have hinv := lsaInv_run G B
  have hcs := hinv.card_sum
  rw [lsaRun_pending_eq_nil G B, List.length_nil, ← lsaDiscarded_def] at hcs
  have hsub : matchedLeftSet (lsaRun G B) ⊆ (Finset.univ : Finset V).biUnion fun v ↦
      Finset.univ.filter fun u ↦ (lsaRun G B).partner v = some u := fun u hu ↦ by
    obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hu).2
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  have hcard_le : (matchedLeftSet (lsaRun G B)).card ≤ Fintype.card V := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using Finset.sum_le_sum
      (s := (Finset.univ : Finset V)) fun v _ ↦ Finset.card_le_one.mpr fun u₁ h₁ u₂ h₂ ↦
        Option.some.inj ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  omega

/-- When `Fintype.card V < Fintype.card U` and every left vertex has at least one neighbor,
Local Search Allocation performs at least `B + 1` moves before discarding a vertex. -/
theorem lsaMoves_ge_succ_of_card_lt {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (B : ℕ)
    (hlt : Fintype.card V < Fintype.card U)
    (hne : ∀ u : U, (leftNeighbors G u).Nonempty) :
    B + 1 ≤ lsaMoves G B := by
  classical
  have hdisc_pos : 1 ≤ lsaDiscarded G B := lsa_not_leftPerfect_of_card_lt G B hlt
  have hP := lsaStep_invariant G B
    (fun s ↦ LSAInv G B s ∧ (s.discarded = 0 ∨ B + 1 ≤ s.moves))
    ⟨lsaInv_init G B, Or.inl rfl⟩
    (fun s u rest hpend hN hv_le ⟨hinv, hdisj⟩ ↦ ⟨lsaInv_move G B s u rest hpend hN hv_le hinv,
      hdisj.elim Or.inl fun hm ↦ Or.inr (by dsimp only; omega)⟩)
    (fun s u rest hpend hN hv_gt ⟨hinv, _⟩ ↦ ⟨lsaInv_discard G B s u rest hpend hinv, Or.inr (by
      have := hinv.label_le_moves (minNeighbor (leftNeighbors G u) hN s.label); dsimp only; omega)⟩)
    (fun _ u _ _ hN _ ↦ absurd (hne u) hN) (lsaDefaultFuel U V B)
  rcases hP.2 with hd | hm
  · rw [← lsaRun_def, ← lsaDiscarded_def] at hd; omega
  · exact hm

/-- Supercritical counterexample: on any `3`-left-regular configuration
`ω : KLeftRegularConfig 4 3 3` (`m = 4 > n = 3`), Local Search Allocation discards at least one
vertex and performs at least `B + 1` moves for every threshold `B`. -/
theorem KLeftRegularConfig.lsa_supercritical_four_three_three (ω : KLeftRegularConfig 4 3 3)
    (B : ℕ) :
    1 ≤ lsaDiscarded ω.toGraph B ∧ B + 1 ≤ lsaMoves ω.toGraph B := by
  have hlt : Fintype.card (Fin 3) < Fintype.card (Fin 4) := by simp
  exact ⟨lsa_not_leftPerfect_of_card_lt ω.toGraph B hlt,
    lsaMoves_ge_succ_of_card_lt ω.toGraph B hlt (ω.leftNeighbors_toGraph_nonempty (by decide))⟩

/-- Tightness of the worst-case move bound at `B = 0`: on `K_{2, 2}`, Local Search Allocation
with threshold `B = 0` finds a left-perfect matching in `2 = Fintype.card (Fin 2) * (0 + 1)`
moves with zero discards. -/
theorem exists_lsa_bound_tight_zero :
    ∃ G : SimpleGraph (Fin 2 ⊕ Fin 2), ∃ _ : DecidableRel G.Adj,
      G.HasLeftPerfectMatching ∧ lsaDiscarded G 0 = 0 ∧
        lsaMoves G 0 = Fintype.card (Fin 2) * (0 + 1) := by
  let ω : KLeftRegularConfig 2 2 2 := fun _ ↦ ⟨Finset.univ, by decide⟩
  have hmatch : ω.toGraph.HasLeftPerfectMatching := by
    rw [ω.toGraph_hasLeftPerfectMatching_iff_exists_injective]
    exact ⟨id, Function.injective_id, fun u ↦ Finset.mem_univ (id u)⟩
  set l := (LSAState.init (Fin 2) (Fin 2)).pending
  have hpend0 : l.length = 2 := by simp [l, Finset.length_toList]
  have hnodup0 : l.Nodup := by simp [l, Finset.nodup_toList]
  have hex_list : ∃ u₀ u₁ : Fin 2, u₀ ≠ u₁ ∧ l = [u₀, u₁] := by
    rcases h : l with _ | ⟨u₀, _ | ⟨u₁, _ | ⟨_, _⟩⟩⟩ <;> simp_all
  obtain ⟨u₀, u₁, _, hlist⟩ := hex_list
  have hN₀ : (leftNeighbors ω.toGraph u₀).Nonempty :=
    ω.leftNeighbors_toGraph_nonempty (by decide) u₀
  have hN₁ : (leftNeighbors ω.toGraph u₁).Nonempty :=
    ω.leftNeighbors_toGraph_nonempty (by decide) u₁
  set s₀ := LSAState.init (Fin 2) (Fin 2)
  set s₁ := lsaStep ω.toGraph 0 s₀
  set v₀ := minNeighbor (leftNeighbors ω.toGraph u₀) hN₀ s₀.label
  let v₁ : Fin 2 := if v₀ = 0 then 1 else 0
  have hv₁_ne : v₁ ≠ v₀ := by
    dsimp only [v₁]; split_ifs with hv <;> [exact hv ▸ (by decide); exact Ne.symm hv]
  have hN' : ((leftNeighbors ω.toGraph u₀).erase v₀).Nonempty :=
    ⟨v₁, Finset.mem_erase.mpr ⟨hv₁_ne, by rw [ω.leftNeighbors_toGraph]; exact Finset.mem_univ v₁⟩⟩
  have hmin0 : (((leftNeighbors ω.toGraph u₀).erase v₀).image s₀.label).min'
      (hN'.image s₀.label) = 0 := by
    obtain ⟨_, _, heq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hN'.image s₀.label))
    exact heq.symm
  have hs₁_eq : s₁ = ⟨Function.update s₀.label v₀ 1,
      Function.update s₀.partner v₀ (some u₀), [u₁], 1, 0⟩ := by
    dsimp only [s₁]
    rw [lsaStep_cons_of_le ω.toGraph 0 hlist hN₀ (by simp)]
    split_ifs with hN_b
    · refine LSAState.ext (funext fun w ↦ ?_) rfl rfl rfl rfl
      dsimp only; by_cases hw : w = v₀
      · rw [hw, Function.update_self, Function.update_self]; exact congrArg (· + 1) hmin0
      · rw [Function.update_of_ne hw, Function.update_of_ne hw]
    · exact absurd hN' hN_b
  have hv_min : minNeighbor (leftNeighbors ω.toGraph u₁) hN₁ s₁.label = v₁ := by
    have hle := minNeighbor_le (leftNeighbors ω.toGraph u₁) hN₁ s₁.label
      (v := v₁) (by rw [ω.leftNeighbors_toGraph]; exact Finset.mem_univ v₁)
    rw [hs₁_eq] at hle ⊢
    change minNeighbor (leftNeighbors ω.toGraph u₁) hN₁
      (Function.update s₀.label v₀ 1) = v₁
    set w := minNeighbor (leftNeighbors ω.toGraph u₁) hN₁ (Function.update s₀.label v₀ 1)
    have hlw : Function.update s₀.label v₀ 1 w = 0 := by
      have h0 : Function.update s₀.label v₀ 1 v₁ = 0 := by
        rw [Function.update_of_ne hv₁_ne]; rfl
      change Function.update s₀.label v₀ 1 w ≤ Function.update s₀.label v₀ 1 v₁ at hle; omega
    have hw_ne : w ≠ v₀ := fun heq ↦ by rw [heq, Function.update_self] at hlw; omega
    have hw_lt : w.val < 2 := w.isLt
    have hv₀_lt : v₀.val < 2 := v₀.isLt
    dsimp only [v₁]; split_ifs with hv
    · ext; have : v₀.val = 0 := congrArg Fin.val hv
      have : w.val ≠ 0 := fun h ↦ hw_ne (Fin.ext (by omega)); omega
    · ext; have : v₀.val ≠ 0 := fun h ↦ hv (Fin.ext h)
      have : w.val ≠ v₀.val := fun h ↦ hw_ne (Fin.ext h); omega
  have hs₂_props : (lsaStep ω.toGraph 0 s₁).pending = [] ∧
      (lsaStep ω.toGraph 0 s₁).moves = 2 ∧ (lsaStep ω.toGraph 0 s₁).discarded = 0 := by
    have hp₁ : s₁.pending = [u₁] := by rw [hs₁_eq]
    have hl₁ : s₁.label (minNeighbor (leftNeighbors ω.toGraph u₁) hN₁ s₁.label) ≤ 0 := by
      rw [hv_min, hs₁_eq]; simp [Function.update_of_ne hv₁_ne, s₀]
    rw [lsaStep_cons_of_le ω.toGraph 0 hp₁ hN₁ hl₁]
    dsimp only; rw [hv_min]
    simp [hs₁_eq, Function.update_of_ne hv₁_ne, s₀]
  have hfix : ∀ k : ℕ, (lsaStep ω.toGraph 0)^[k + 2] s₀ = lsaStep ω.toGraph 0 s₁ := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, lsaStep_of_pending_eq_nil _ _ hs₂_props.1]
  have hfuel : lsaDefaultFuel (Fin 2) (Fin 2) 0 = 3 + 2 := by simp [lsaDefaultFuel]
  refine ⟨ω.toGraph, ω.instDecidableRelToGraphAdj, hmatch, ?_, ?_⟩
  · rw [lsaDiscarded_def, lsaRun_def, hfuel, hfix 3]; exact hs₂_props.2.2
  · rw [lsaMoves_def, lsaRun_def, hfuel, hfix 3, hs₂_props.2.1]; simp

/-- Single-step nondeterministic transition relation of Local Search Allocation allowing any
minimum-label neighbor choice in `leftNeighbors G u`. -/
def LSATraceStep {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (B : ℕ) (s s' : LSAState U V) : Prop :=
  match s.pending with
  | [] => s' = s
  | u :: rest =>
    if (leftNeighbors G u).Nonempty then
      ∃ v ∈ leftNeighbors G u, (∀ w ∈ leftNeighbors G u, s.label v ≤ s.label w) ∧
        if s.label v ≤ B then
          let N' := (leftNeighbors G u).erase v
          let newLabel :=
            if hN' : N'.Nonempty then (N'.image s.label).min' (hN'.image s.label) + 1
            else s.label v + 1
          s' = { label := Function.update s.label v newLabel
                 partner := Function.update s.partner v (some u)
                 pending := match s.partner v with | none => rest | some y => y :: rest
                 moves := s.moves + 1
                 discarded := s.discarded }
        else
          s' = { s with pending := rest, discarded := s.discarded + 1 }
    else
      s' = { s with pending := rest, discarded := s.discarded + 1 }

private def bipartiteFin4Graph (r : Fin 4 → Finset (Fin 4)) : SimpleGraph (Fin 4 ⊕ Fin 4) where
  Adj
    | Sum.inl u, Sum.inr v => v ∈ r u
    | Sum.inr v, Sum.inl u => v ∈ r u
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

private instance instDecidableRelBipartiteFin4Graph (r : Fin 4 → Finset (Fin 4)) :
    DecidableRel (bipartiteFin4Graph r).Adj
  | Sum.inl u, Sum.inr v => inferInstanceAs (Decidable (v ∈ r u))
  | Sum.inr v, Sum.inl u => inferInstanceAs (Decidable (v ∈ r u))
  | Sum.inl _, Sum.inl _ => isFalse not_false
  | Sum.inr _, Sum.inr _ => isFalse not_false

private lemma bipartiteFin4Graph_isBipartiteWith (r : Fin 4 → Finset (Fin 4)) :
    (bipartiteFin4Graph r).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := by rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨v, h⟩; cases h
  mem_of_adj := by
    rintro (u | v) (u' | v') hadj
    · exact False.elim hadj
    · exact Or.inl ⟨⟨u, rfl⟩, ⟨v', rfl⟩⟩
    · exact Or.inr ⟨⟨v, rfl⟩, ⟨u', rfl⟩⟩
    · exact False.elim hadj

private lemma leftNeighbors_bipartiteFin4Graph (r : Fin 4 → Finset (Fin 4)) (u : Fin 4) :
    leftNeighbors (bipartiteFin4Graph r) u = r u := by
  ext v; simp only [mem_leftNeighbors]; rfl

private lemma lsaTraceStep_fin4 (r : Fin 4 → Finset (Fin 4)) (B : ℕ)
    {s s' : LSAState (Fin 4) (Fin 4)} (u : Fin 4) (rest : List (Fin 4)) (v : Fin 4) (m : ℕ)
    (hN' : ((r u).erase v).Nonempty)
    (hpend : s.pending = u :: rest := by rfl) (hv_mem : v ∈ r u := by decide)
    (hv_min : ∀ w ∈ r u, s.label v ≤ s.label w := by decide)
    (hv_le : s.label v ≤ B := by decide)
    (hmin : (((r u).erase v).image s.label).min' (hN'.image s.label) = m := by decide)
    (hlabel : ∀ w : Fin 4, s'.label w = Function.update s.label v (m + 1) w := by decide)
    (hpartner : ∀ w : Fin 4, s'.partner w = Function.update s.partner v (some u) w := by
      decide)
    (hpending : s'.pending = match s.partner v with | none => rest | some y => y :: rest := by
      rfl)
    (hmoves : s'.moves = s.moves + 1 := by rfl)
    (hdiscarded : s'.discarded = s.discarded := by rfl) :
    LSATraceStep (bipartiteFin4Graph r) B s s' := by
  rw [LSATraceStep, hpend]; dsimp only
  have hN_eq := leftNeighbors_bipartiteFin4Graph r u
  have hv_mem' : v ∈ leftNeighbors (bipartiteFin4Graph r) u := hN_eq ▸ hv_mem
  split_ifs with hN
  · refine ⟨v, hv_mem', fun w hw ↦ hv_min w (hN_eq ▸ hw), ?_⟩
    split_ifs with hN''
    · have hmin' : (((leftNeighbors (bipartiteFin4Graph r) u).erase v).image s.label).min'
          (hN''.image s.label) = m := by simp only [hN_eq]; exact hmin
      rw [hmin']
      refine LSAState.ext (funext hlabel) (funext hpartner) ?_ hmoves hdiscarded
      dsimp only; rw [hpending]; cases s.partner v <;> rfl
    · exact absurd (hN_eq ▸ hN') hN''
  · exact absurd ⟨v, hv_mem'⟩ hN

private lemma lsaTraceStep_fin4_discard (r : Fin 4 → Finset (Fin 4)) (B : ℕ)
    (s s' : LSAState (Fin 4) (Fin 4)) (u : Fin 4) (rest : List (Fin 4)) (v : Fin 4)
    (hpend : s.pending = u :: rest) (hv_mem : v ∈ r u)
    (hv_min : ∀ w ∈ r u, s.label v ≤ s.label w) (hv_gt : B < s.label v)
    (hs' : s' = { s with pending := rest, discarded := s.discarded + 1 }) :
    LSATraceStep (bipartiteFin4Graph r) B s s' := by
  rw [LSATraceStep, hpend]; dsimp only
  have hN_eq := leftNeighbors_bipartiteFin4Graph r u
  have hv_mem' : v ∈ leftNeighbors (bipartiteFin4Graph r) u := hN_eq ▸ hv_mem
  have hnot_le : ¬ s.label v ≤ B := not_le.mpr hv_gt
  split_ifs with hN
  · refine ⟨v, hv_mem', fun w hw ↦ hv_min w (hN_eq ▸ hw), ?_⟩
    split_ifs; exact hs'
  · exact absurd ⟨v, hv_mem'⟩ hN

/-- Concrete `Fin 4 ⊕ Fin 4` cap-sharpness and quadratic-label benchmark:
1. On `G` with `N(u₀) = {v₀, v₁}, N(u₁) = {v₁, v₂}, N(u₂) = N(u₃) = {v₂, v₃}`, `G` admits a
   left-perfect matching, `lsaDiscarded G 6 = 0` with `lsaMatching G 6` covering all of `Fin 4`,
   and there is a `6`-step valid `LSATraceStep` execution attaining label `6 = 2 * 4 - 2`.
2. On `G'` with `N(u₀) = {v₀}, N(u₁) = {v₀, v₁}, N(u₂) = {v₁, v₂}, N(u₃) = {v₂, v₃}`, `G'` admits
   a left-perfect matching, with cap `B = 2` (`< 4 - 1 = 3`) a valid `LSATraceStep` execution
   discards a left vertex (`1 ≤ s.discarded`), whereas with cap `B = 6` (`≥ 3`),
   `lsaDiscarded G' 6 = 0` and `lsaMatching G' 6` covers all of `Fin 4`. -/
theorem exists_lsa_cap_sharpness_fin_four :
    (∃ G : SimpleGraph (Fin 4 ⊕ Fin 4), ∃ _ : DecidableRel G.Adj,
      G.HasLeftPerfectMatching ∧
      lsaDiscarded G 6 = 0 ∧
      (∀ u : Fin 4, Sum.inl u ∈ (lsaMatching G 6).verts) ∧
      ∃ s₀ s₁ s₂ s₃ s₄ s₅ s₆ : LSAState (Fin 4) (Fin 4),
        s₀ = { label := fun _ ↦ 0, partner := fun _ ↦ none, pending := [0, 1, 2, 3],
               moves := 0, discarded := 0 } ∧
        LSATraceStep G 6 s₀ s₁ ∧ LSATraceStep G 6 s₁ s₂ ∧ LSATraceStep G 6 s₂ s₃ ∧
        LSATraceStep G 6 s₃ s₄ ∧ LSATraceStep G 6 s₄ s₅ ∧ LSATraceStep G 6 s₅ s₆ ∧
        s₆.pending = [] ∧ s₆.discarded = 0 ∧ s₆.moves = 6 ∧ s₆.label 0 = 6) ∧
    (∃ G' : SimpleGraph (Fin 4 ⊕ Fin 4), ∃ _ : DecidableRel G'.Adj,
      G'.HasLeftPerfectMatching ∧
      (∃ s₀ s₁ s₂ s₃ s₄ : LSAState (Fin 4) (Fin 4),
        s₀ = { label := fun _ ↦ 0, partner := fun _ ↦ none, pending := [3, 2, 1, 0],
               moves := 0, discarded := 0 } ∧
        LSATraceStep G' 2 s₀ s₁ ∧ LSATraceStep G' 2 s₁ s₂ ∧ LSATraceStep G' 2 s₂ s₃ ∧
        LSATraceStep G' 2 s₃ s₄ ∧ s₄.pending = [] ∧ 1 ≤ s₄.discarded) ∧
      lsaDiscarded G' 6 = 0 ∧
      (∀ u : Fin 4, Sum.inl u ∈ (lsaMatching G' 6).verts)) := by
  let r : Fin 4 → Finset (Fin 4) := ![{0, 1}, {1, 2}, {2, 3}, {2, 3}]
  let G := bipartiteFin4Graph r
  have hmatchG : G.HasLeftPerfectMatching := by
    rw [hasLeftPerfectMatching_iff_exists_injective G (bipartiteFin4Graph_isBipartiteWith r)]
    exact ⟨id, Function.injective_id, fun u ↦ by fin_cases u <;> decide⟩
  let r' : Fin 4 → Finset (Fin 4) := ![{0}, {0, 1}, {1, 2}, {2, 3}]
  let G' := bipartiteFin4Graph r'
  have hmatchG' : G'.HasLeftPerfectMatching := by
    rw [hasLeftPerfectMatching_iff_exists_injective G' (bipartiteFin4Graph_isBipartiteWith r')]
    exact ⟨id, Function.injective_id, fun u ↦ by fin_cases u <;> decide⟩
  let mkS := @LSAState.mk (Fin 4) (Fin 4)
  let s₀ := mkS (fun _ ↦ 0) (fun _ ↦ none) [0, 1, 2, 3] 0 0
  let s₁ := mkS ![0, 1, 0, 0] ![none, some 0, none, none] [1, 2, 3] 1 0
  let s₂ := mkS ![0, 1, 2, 0] ![none, some 0, some 1, none] [2, 3] 2 0
  let s₃ := mkS ![0, 1, 2, 3] ![none, some 0, some 1, some 2] [3] 3 0
  let s₄ := mkS ![0, 1, 4, 3] ![none, some 0, some 3, some 2] [1] 4 0
  let s₅ := mkS ![0, 5, 4, 3] ![none, some 1, some 3, some 2] [0] 5 0
  let s₆ := mkS ![6, 5, 4, 3] ![some 0, some 1, some 3, some 2] [] 6 0
  let t₀ := mkS (fun _ ↦ 0) (fun _ ↦ none) [3, 2, 1, 0] 0 0
  let t₁ := mkS ![0, 0, 1, 0] ![none, none, some 3, none] [2, 1, 0] 1 0
  let t₂ := mkS ![0, 2, 1, 0] ![none, some 2, some 3, none] [1, 0] 2 0
  let t₃ := mkS ![3, 2, 1, 0] ![some 1, some 2, some 3, none] [0] 3 0
  let t₄ := mkS ![3, 2, 1, 0] ![some 1, some 2, some 3, none] [] 3 1
  have hrunG := lsaDiscarded_eq_zero_of_hasLeftPerfectMatching G 6
    (bipartiteFin4Graph_isBipartiteWith r) hmatchG (by simp)
  have hrunG' := lsaDiscarded_eq_zero_of_hasLeftPerfectMatching G' 6
    (bipartiteFin4Graph_isBipartiteWith r') hmatchG' (by simp)
  refine ⟨⟨G, instDecidableRelBipartiteFin4Graph r, hmatchG, hrunG.1, hrunG.2,
      s₀, s₁, s₂, s₃, s₄, s₅, s₆, rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩,
    ⟨G', instDecidableRelBipartiteFin4Graph r', hmatchG',
      ⟨t₀, t₁, t₂, t₃, t₄, rfl, ?_, ?_, ?_, ?_, rfl, le_rfl⟩, hrunG'.1, hrunG'.2⟩⟩
  · exact lsaTraceStep_fin4 r 6 0 [1, 2, 3] 1 0 ⟨0, by decide⟩
  · exact lsaTraceStep_fin4 r 6 1 [2, 3] 2 1 ⟨1, by decide⟩
  · exact lsaTraceStep_fin4 r 6 2 [3] 3 2 ⟨2, by decide⟩
  · exact lsaTraceStep_fin4 r 6 3 [] 2 3 ⟨3, by decide⟩
  · exact lsaTraceStep_fin4 r 6 1 [] 1 4 ⟨2, by decide⟩
  · exact lsaTraceStep_fin4 r 6 0 [] 0 5 ⟨1, by decide⟩
  · exact lsaTraceStep_fin4 r' 2 3 [2, 1, 0] 2 0 ⟨3, by decide⟩
  · exact lsaTraceStep_fin4 r' 2 2 [1, 0] 1 1 ⟨2, by decide⟩
  · exact lsaTraceStep_fin4 r' 2 1 [0] 0 2 ⟨1, by decide⟩
  · exact lsaTraceStep_fin4_discard r' 2 t₃ t₄ 0 [] 0 rfl (by decide) (by decide) (by decide) rfl

end BaseCaseAndSharpness

/-! ### 4. Subcritical Khosla–Anand linear-move theorem and corollaries -/

section SubcriticalPillar

private lemma lsaMoves_le_of_expansion {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (B : ℕ) {η : ℝ} (hη : 0 < η)
    (hexp : ∀ S : Finset U, (1 + η) * (S.card : ℝ) ≤
      ((S.biUnion fun u ↦ leftNeighbors G u).card : ℝ)) :
    (lsaMoves G B : ℝ) ≤ ((1 + η) / η) * (Fintype.card V : ℝ) := by
  classical
  set s := lsaRun G B; have hinv : LSAInv G B s := lsaInv_run G B
  let R : ℕ → Finset V := fun ℓ ↦ Finset.univ.filter fun v : V ↦ ℓ ≤ s.label v
  have hlayer : (∑ v : V, s.label v) = ∑ j ∈ Finset.range s.moves, (R (j + 1)).card := by
    simp only [R, Finset.card_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hsub : (Finset.range s.moves).filter (fun j ↦ j + 1 ≤ s.label v) =
        Finset.range (s.label v) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; have := hinv.label_le_moves v; omega
    rw [← Finset.card_filter, hsub, Finset.card_range]
  have hdecay : ∀ ℓ : ℕ, 1 ≤ ℓ → (1 + η) * ((R (ℓ + 1)).card : ℝ) ≤ ((R ℓ).card : ℝ) := by
    intro ℓ hℓ
    let L : Finset U := Finset.univ.filter fun u : U ↦ ∃ v ∈ R (ℓ + 1), s.partner v = some u
    have hRL : (R (ℓ + 1)).card ≤ L.card := by
      have hsub : R (ℓ + 1) ⊆ L.biUnion fun u ↦ Finset.univ.filter fun v ↦ s.partner v = some u :=
        fun v hv ↦ by
          have hvR : ℓ + 1 ≤ s.label v := (Finset.mem_filter.mp hv).2
          obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp fun h ↦ by
            have := (hinv.partner_none_iff v).mp h; omega
          exact Finset.mem_biUnion.mpr ⟨u, by
            simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨v, hv, hu⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
      simpa only [Finset.sum_const, smul_eq_mul, mul_one] using Finset.sum_le_sum (s := L)
        fun u _ ↦ Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦
          hinv.partner_inj v₁ v₂ u (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2
    have hbi : L.biUnion (fun u ↦ leftNeighbors G u) ⊆ R ℓ := fun w hw ↦ by
      obtain ⟨u, huL, hwu⟩ := Finset.mem_biUnion.mp hw
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at huL
      obtain ⟨v, hvR, hpv⟩ := huL
      have hv_ge : ℓ + 1 ≤ s.label v := (Finset.mem_filter.mp hvR).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_cases hwv : w = v
      · rw [hwv]; omega
      · have := hinv.matched_label_le v u hpv w (Finset.mem_erase.mpr ⟨hwv, hwu⟩); omega
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hRL) (by linarith)).trans
      ((hexp L).trans (by exact_mod_cast Finset.card_le_card hbi))
  have htele : η * (∑ j ∈ Finset.range s.moves, ((R (j + 2)).card : ℝ)) ≤ ((R 1).card : ℝ) := by
    rw [Finset.mul_sum]
    have h1 : ∑ j ∈ Finset.range s.moves, η * ((R (j + 2)).card : ℝ) ≤
        ∑ j ∈ Finset.range s.moves, (((R (j + 1)).card : ℝ) - ((R (j + 2)).card : ℝ)) :=
      Finset.sum_le_sum fun j _ ↦ by linarith [hdecay (j + 1) (by omega)]
    rw [Finset.sum_range_sub' (fun j ↦ ((R (j + 1)).card : ℝ)) s.moves] at h1
    linarith [Nat.cast_nonneg (α := ℝ) (R (s.moves + 1)).card]
  have hshift : (∑ j ∈ Finset.range s.moves, ((R (j + 1)).card : ℝ)) ≤
      ((R 1).card : ℝ) + ∑ j ∈ Finset.range s.moves, ((R (j + 2)).card : ℝ) := by
    cases hm : s.moves with
    | zero => simp
    | succ M =>
      rw [Finset.sum_range_succ' (fun j ↦ ((R (j + 1)).card : ℝ)) M,
        Finset.sum_range_succ (fun j ↦ ((R (j + 2)).card : ℝ)) M]
      linarith [Nat.cast_nonneg (α := ℝ) (R (M + 2)).card]
  have hmoves_le : (lsaMoves G B : ℝ) ≤ ∑ j ∈ Finset.range s.moves, ((R (j + 1)).card : ℝ) := by
    have hnat : lsaMoves G B ≤ ∑ v : V, s.label v :=
      hinv.moves_le_sum_min.trans (Finset.sum_le_sum fun v _ ↦ Nat.min_le_left _ _)
    rw [hlayer] at hnat; exact_mod_cast hnat
  have hR1 : ((R 1).card : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast (Finset.card_le_univ (R 1)).trans_eq Finset.card_univ
  rw [show ((1 + η) / η) * (Fintype.card V : ℝ) = ((1 + η) * (Fintype.card V : ℝ)) / η by ring,
    le_div_iff₀ hη]; nlinarith

/-- **Khosla (2013) & Khosla–Anand (2019)**: On a uniform random $k$-left-regular bipartite
graph with $k \ge 3$ and $m(n) \le \alpha n$ for a fixed density $\alpha < c^*_k$, unweighted
Local Search Allocation with threshold $n \le B(n) \le C_B n$ finds a left-perfect matching
in $O(n)$ moves with probability $1 - O(n^{-\delta})$ and takes $O(n)$ expected moves. -/
theorem KLeftRegularConfig.exists_lsa_linear_bound
    {k : ℕ} (hk : 3 ≤ k) {α : ℝ} (hα_nonneg : 0 ≤ α) (hα_lt : α < cuckooThreshold k)
    {m : ℕ → ℕ} (hm : ∀ᶠ n in Filter.atTop, (m n : ℝ) ≤ α * (n : ℝ))
    {B : ℕ → ℕ} (hB_lower : ∀ᶠ n in Filter.atTop, n ≤ B n)
    (hB_upper : ∃ C_B : ℕ, ∀ᶠ n in Filter.atTop, B n ≤ C_B * n) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in Filter.atTop, ∀ (hkn : k ≤ n),
        (ProbabilityTheory.kLeftRegularMeasure (m n) n k hkn).real
          {ω | ω.toGraph.HasLeftPerfectMatching ∧
            (∀ u : Fin (m n), Sum.inl u ∈ (lsaMatching ω.toGraph (B n)).verts) ∧
            (lsaMoves ω.toGraph (B n) : ℝ) ≤ C * (n : ℝ)} ≥
          1 - (n : ℝ) ^ (-δ) ∧
        (∫ ω, (lsaMoves ω.toGraph (B n) : ℝ)
          ∂ProbabilityTheory.kLeftRegularMeasure (m n) n k hkn) ≤ C * (n : ℝ) := by
  exact KLeftRegularConfig.exists_linear_bound_of_subcritical_expansion hk hα_nonneg hα_lt hm
    hB_lower hB_upper (fun n ω ↦ ∀ u : Fin (m n), Sum.inl u ∈ (lsaMatching ω.toGraph (B n)).verts)
    (fun n ω ↦ lsaMoves ω.toGraph (B n))
    (fun n ω hBn hlpm ↦ (lsaDiscarded_eq_zero_of_hasLeftPerfectMatching ω.toGraph (B n)
      ω.toGraph_isBipartiteWith hlpm (by simp; omega)).2)
    (fun η hη n ω hexp ↦ by
      have hexp' : ∀ S : Finset (Fin (m n)), (1 + η) * (S.card : ℝ) ≤
          ((S.biUnion fun u ↦ leftNeighbors ω.toGraph u).card : ℝ) := fun S ↦ by
        simpa only [KLeftRegularConfig.leftNeighbors_toGraph] using hexp S
      simpa only [Fintype.card_fin] using lsaMoves_le_of_expansion ω.toGraph (B n) hη hexp')
    (fun n ω ↦ by simpa only [Fintype.card_fin] using lsaMoves_le_mul_succ ω.toGraph (B n))

private lemma tendsto_prob_one_of_eventually_ge_one_sub_rpow {k : ℕ} (m B : ℕ → ℕ) {C δ : ℝ}
    (hδ : 0 < δ) (hbound : ∀ᶠ n in Filter.atTop, ∀ (hkn : k ≤ n),
      (ProbabilityTheory.kLeftRegularMeasure (m n) n k hkn).real
        {ω | ω.toGraph.HasLeftPerfectMatching ∧
          (∀ u : Fin (m n), Sum.inl u ∈ (lsaMatching ω.toGraph (B n)).verts) ∧
          (lsaMoves ω.toGraph (B n) : ℝ) ≤ C * (n : ℝ)} ≥ 1 - (n : ℝ) ^ (-δ)) :
    Filter.Tendsto (fun n : ℕ ↦ if hkn : k ≤ n then
        (ProbabilityTheory.kLeftRegularMeasure (m n) n k hkn).real
          {ω | ω.toGraph.HasLeftPerfectMatching ∧
            (∀ u : Fin (m n), Sum.inl u ∈ (lsaMatching ω.toGraph (B n)).verts) ∧
            (lsaMoves ω.toGraph (B n) : ℝ) ≤ C * (n : ℝ)} else 0)
      Filter.atTop (nhds 1) := by
  have hlow : Filter.Tendsto (fun n : ℕ ↦ 1 - (n : ℝ) ^ (-δ)) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop k, hbound] with n hkn hn
    split_ifs with h_if
    · exact hn hkn
    · exact absurd hkn h_if
  · filter_upwards [Filter.eventually_ge_atTop k] with n hkn
    split_ifs with h_if
    · rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
    · exact absurd hkn h_if

/-- Asymptotic almost-sure recovery in $O(n)$ moves: for `k ≥ 3`, `0 ≤ α < c^*_k`,
`m(n) ≤ α n`, and `n ≤ B(n) ≤ C_B n`, Local Search Allocation finds a left-perfect matching in at
most `C n` moves with probability tending to `1` as `n → ∞`. -/
theorem KLeftRegularConfig.tendsto_lsa_linear_prob
    {k : ℕ} (hk : 3 ≤ k) {α : ℝ} (hα_nonneg : 0 ≤ α) (hα_lt : α < cuckooThreshold k)
    {m : ℕ → ℕ} (hm : ∀ᶠ n in Filter.atTop, (m n : ℝ) ≤ α * (n : ℝ))
    {B : ℕ → ℕ} (hB_lower : ∀ᶠ n in Filter.atTop, n ≤ B n)
    (hB_upper : ∃ C_B : ℕ, ∀ᶠ n in Filter.atTop, B n ≤ C_B * n) :
    ∃ C : ℝ, 0 < C ∧
      Filter.Tendsto
        (fun n : ℕ ↦ if hkn : k ≤ n then
          (ProbabilityTheory.kLeftRegularMeasure (m n) n k hkn).real
            {ω | ω.toGraph.HasLeftPerfectMatching ∧
              (∀ u : Fin (m n), Sum.inl u ∈ (lsaMatching ω.toGraph (B n)).verts) ∧
              (lsaMoves ω.toGraph (B n) : ℝ) ≤ C * (n : ℝ)}
          else 0)
        Filter.atTop (nhds 1) := by
  obtain ⟨C, hC, δ, hδ, hbound⟩ :=
    KLeftRegularConfig.exists_lsa_linear_bound hk hα_nonneg hα_lt hm hB_lower hB_upper
  exact ⟨C, hC, tendsto_prob_one_of_eventually_ge_one_sub_rpow m B hδ
    (hbound.mono fun n hn hkn ↦ (hn hkn).1)⟩

/-- Linear expected move count under the canonical threshold `B(n) = n` for `k ≥ 3` and
`0 ≤ α < c^*_k`. -/
theorem KLeftRegularConfig.exists_lsa_expected_linear
    {k : ℕ} (hk : 3 ≤ k) {α : ℝ} (hα_nonneg : 0 ≤ α) (hα_lt : α < cuckooThreshold k)
    {m : ℕ → ℕ} (hm : ∀ᶠ n in Filter.atTop, (m n : ℝ) ≤ α * (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n in Filter.atTop, ∀ (hkn : k ≤ n),
        (∫ ω, (lsaMoves ω.toGraph n : ℝ)
          ∂ProbabilityTheory.kLeftRegularMeasure (m n) n k hkn) ≤ C * (n : ℝ) := by
  obtain ⟨C, hC, _, _, hbound⟩ :=
    KLeftRegularConfig.exists_lsa_linear_bound hk hα_nonneg hα_lt hm (B := fun n ↦ n)
      (Filter.Eventually.of_forall fun _ ↦ le_rfl)
      ⟨1, Filter.Eventually.of_forall fun n ↦ by omega⟩
  exact ⟨C, hC, hbound.mono fun n hn hkn ↦ (hn hkn).2⟩

/-- Combined asymptotic almost-sure linear-move recovery and linear expected move count under the
canonical threshold `B(n) = n` for `k ≥ 3` and `0 ≤ α < c^*_k`. -/
theorem KLeftRegularConfig.exists_lsa_whp_and_expected_linear
    {k : ℕ} (hk : 3 ≤ k) {α : ℝ} (hα_nonneg : 0 ≤ α) (hα_lt : α < cuckooThreshold k)
    {m : ℕ → ℕ} (hm : ∀ᶠ n in Filter.atTop, (m n : ℝ) ≤ α * (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      Filter.Tendsto
        (fun n : ℕ ↦ if hkn : k ≤ n then
          (ProbabilityTheory.kLeftRegularMeasure (m n) n k hkn).real
            {ω | ω.toGraph.HasLeftPerfectMatching ∧
              (∀ u : Fin (m n), Sum.inl u ∈ (lsaMatching ω.toGraph n).verts) ∧
              (lsaMoves ω.toGraph n : ℝ) ≤ C * (n : ℝ)}
          else 0)
        Filter.atTop (nhds 1) ∧
      (∀ᶠ n in Filter.atTop, ∀ (hkn : k ≤ n),
        (∫ ω, (lsaMoves ω.toGraph n : ℝ)
          ∂ProbabilityTheory.kLeftRegularMeasure (m n) n k hkn) ≤ C * (n : ℝ)) := by
  obtain ⟨C, hC, δ, hδ, hbound⟩ :=
    KLeftRegularConfig.exists_lsa_linear_bound hk hα_nonneg hα_lt hm (B := fun n ↦ n)
      (Filter.Eventually.of_forall fun _ ↦ le_rfl)
      ⟨1, Filter.Eventually.of_forall fun n ↦ by omega⟩
  exact ⟨C, hC, tendsto_prob_one_of_eventually_ge_one_sub_rpow m (fun n ↦ n) hδ
      (hbound.mono fun n hn hkn ↦ (hn hkn).1),
    hbound.mono fun n hn hkn ↦ (hn hkn).2⟩

end SubcriticalPillar

end SimpleGraph
