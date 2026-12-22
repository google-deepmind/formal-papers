module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Greedy Weighted Independent Set (GWMIN)

This module formalizes the greedy weighted maximum independent set algorithm (GWMIN) of Sakai,
Togasaki, and Yamazaki (2003) on finite vertex subsets of a simple graph `G : SimpleGraph V`
equipped with real vertex weights `w : V → ℝ`, and derives the weighted and unweighted Caro–Wei
bounds under standard Lean axioms.

Given a finite active vertex subset `S : Finset V`, when `S` is nonempty the algorithm selects a
vertex `v₀ ∈ S` maximizing the local weight-to-closed-degree ratio
`w v / (1 + d_S(v))`, where `d_S(v) = |(S.filter (G.Adj v))|` is the residual degree of `v` inside
`S`, adds `v₀` to the output set, deletes the closed neighborhood `N_S[v₀]`, and recurses on the
remaining vertices.

## Main declarations

- `SimpleGraph.greedyWeightedIndepOn`, `SimpleGraph.greedyWeightedIndepOn_empty`,
  `SimpleGraph.greedyWeightedIndepOn_subset`, `SimpleGraph.isIndepSet_greedyWeightedIndepOn`.
- `SimpleGraph.sum_div_one_add_indeg_le_greedyWeightedIndepOn`,
  `SimpleGraph.sum_div_one_add_degree_le_of_degree_le`.
- `SimpleGraph.greedyWeightedIndep`, `SimpleGraph.greedyWeightedIndep_def`,
  `SimpleGraph.isIndepSet_greedyWeightedIndep`,
  `SimpleGraph.sum_div_one_add_degree_le_greedyWeightedIndep`,
  `SimpleGraph.exists_isIndepSet_sum_div_one_add_degree_le`,
  `SimpleGraph.sum_inv_one_add_degree_le_card_greedyWeightedIndep`,
  `SimpleGraph.sum_inv_one_add_degree_le_indepNum`.
- `SimpleGraph.greedyWeightedIndep_witness_completeGraph_fin_three`,
  `SimpleGraph.greedyWeightedIndep_witness_pathGraph_three`,
  `SimpleGraph.greedyWeightedIndep_witness_starGraph_fin_four`.

## References

* Ivan Ilin, Peter Richtárik, *Local Work, Global Progress: A Convergence Theory of AI Agent
  Collaboration*, arXiv:2610.28286 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Subset GWMIN Algorithm and Basic Invariants -/

section SubsetGWMIN

private noncomputable def greedyScore {V : Type*} (G : SimpleGraph V) (w : V → ℝ)
    (S : Finset V) (v : V) : ℝ := by
  classical
  exact w v / (1 + ((S.filter (fun u ↦ G.Adj v u)).card : ℝ))

private lemma greedyScore_eq {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (S : Finset V) (v : V) :
    greedyScore G w S v = w v / (1 + ((S.filter (fun u ↦ G.Adj v u)).card : ℝ)) := by
  rw [greedyScore]
  congr 4
  ext u
  simp

private noncomputable def greedyPivot {V : Type*} (G : SimpleGraph V) (w : V → ℝ)
    (S : Finset V) (hS : S.Nonempty) : V :=
  (S.exists_max_image (greedyScore G w S) hS).choose

private lemma greedyPivot_mem {V : Type*} (G : SimpleGraph V) (w : V → ℝ)
    {S : Finset V} (hS : S.Nonempty) : greedyPivot G w S hS ∈ S :=
  (S.exists_max_image (greedyScore G w S) hS).choose_spec.1

private lemma greedyScore_le_greedyPivot {V : Type*} (G : SimpleGraph V) (w : V → ℝ)
    {S : Finset V} (hS : S.Nonempty) {v : V} (hv : v ∈ S) :
    greedyScore G w S v ≤ greedyScore G w S (greedyPivot G w S hS) :=
  (S.exists_max_image (greedyScore G w S) hS).choose_spec.2 v hv

private noncomputable def greedyClosedNbr {V : Type*} (G : SimpleGraph V)
    (S : Finset V) (v : V) : Finset V := by
  classical
  exact S.filter (fun u ↦ u = v ∨ G.Adj v u)

private lemma mem_greedyClosedNbr_self {V : Type*} (G : SimpleGraph V)
    {S : Finset V} {v : V} (hv : v ∈ S) : v ∈ greedyClosedNbr G S v := by
  classical
  exact Finset.mem_filter.mpr ⟨hv, Or.inl rfl⟩

private lemma greedyClosedNbr_subset {V : Type*} (G : SimpleGraph V) (S : Finset V) (v : V) :
    greedyClosedNbr G S v ⊆ S := by
  classical
  exact Finset.filter_subset _ S

private lemma mem_greedyClosedNbr_iff {V : Type*} (G : SimpleGraph V) {S : Finset V}
    {v u : V} : u ∈ greedyClosedNbr G S v ↔ u ∈ S ∧ (u = v ∨ G.Adj v u) := by
  classical
  exact Finset.mem_filter

private lemma greedyClosedNbr_card_eq {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {v : V} (hv : v ∈ S) :
    (greedyClosedNbr G S v).card = 1 + (S.filter (fun u ↦ G.Adj v u)).card := by
  have hnotmem : v ∉ S.filter (fun u ↦ G.Adj v u) := by
    simp only [Finset.mem_filter, not_and]
    exact fun _ hadj ↦ G.loopless.irrefl v hadj
  have hsplit : greedyClosedNbr G S v = Finset.cons v (S.filter (fun u ↦ G.Adj v u)) hnotmem := by
    ext u
    simp only [mem_greedyClosedNbr_iff, Finset.mem_cons, Finset.mem_filter]
    exact ⟨fun ⟨huS, h⟩ ↦ h.elim Or.inl (fun hadj ↦ Or.inr ⟨huS, hadj⟩),
      fun h ↦ h.elim (fun heq ↦ ⟨heq ▸ hv, Or.inl heq⟩) fun ⟨huS, hadj⟩ ↦ ⟨huS, Or.inr hadj⟩⟩
  rw [hsplit, Finset.card_cons]
  omega

private noncomputable def greedyDiff {V : Type*} (S T : Finset V) : Finset V := by
  classical
  exact S \ T

private lemma greedyDiff_eq_sdiff {V : Type*} [DecidableEq V] (S T : Finset V) :
    greedyDiff S T = S \ T := by
  classical
  ext u
  simp [greedyDiff, Finset.mem_sdiff]

private noncomputable def greedyInsert {V : Type*} (x : V) (S : Finset V) : Finset V := by
  classical
  exact insert x S

private lemma greedyInsert_eq_insert {V : Type*} [DecidableEq V] (x : V) (S : Finset V) :
    greedyInsert x S = insert x S := by
  classical
  ext u
  simp [greedyInsert, Finset.mem_insert]

private lemma greedyResidual_card_lt {V : Type*} (G : SimpleGraph V) (w : V → ℝ)
    {S : Finset V} (hS : S.Nonempty) :
    (greedyDiff S (greedyClosedNbr G S (greedyPivot G w S hS))).card < S.card := by
  classical
  rw [greedyDiff_eq_sdiff]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩)
  intro heq
  have hvS : greedyPivot G w S hS ∈ S := greedyPivot_mem G w hS
  have hvin : greedyPivot G w S hS ∈ S \ greedyClosedNbr G S (greedyPivot G w S hS) :=
    heq.symm ▸ hvS
  exact (Finset.mem_sdiff.mp hvin).2 (mem_greedyClosedNbr_self G hvS)

/-- Greedy weighted independent set extracted from a finite vertex subset `S` of `G` with
vertex weights `w` via Sakai–Togasaki–Yamazaki's GWMIN recursion. -/
noncomputable def greedyWeightedIndepOn {V : Type*} (G : SimpleGraph V) (w : V → ℝ)
    (S : Finset V) : Finset V :=
  if hS : S.Nonempty then
    let v₀ := greedyPivot G w S hS
    greedyInsert v₀ (greedyWeightedIndepOn G w (greedyDiff S (greedyClosedNbr G S v₀)))
  else ∅
termination_by S.card
decreasing_by exact greedyResidual_card_lt G w hS

private lemma greedyWeightedIndepOn_of_nonempty {V : Type*} (G : SimpleGraph V)
    [DecidableEq V] (w : V → ℝ) {S : Finset V} (hS : S.Nonempty) :
    greedyWeightedIndepOn G w S =
      insert (greedyPivot G w S hS)
        (greedyWeightedIndepOn G w (S \ greedyClosedNbr G S (greedyPivot G w S hS))) := by
  rw [greedyWeightedIndepOn]
  simp only [hS, ↓reduceDIte, greedyInsert_eq_insert, greedyDiff_eq_sdiff]

/-- On the empty vertex subset, `SimpleGraph.greedyWeightedIndepOn` returns `∅`. -/
@[simp] theorem greedyWeightedIndepOn_empty {V : Type*} (G : SimpleGraph V) (w : V → ℝ) :
    greedyWeightedIndepOn G w ∅ = ∅ := by
  rw [greedyWeightedIndepOn]
  simp

/-- Every vertex output by `SimpleGraph.greedyWeightedIndepOn` belongs to the input subset `S`. -/
theorem greedyWeightedIndepOn_subset {V : Type*} (G : SimpleGraph V) (w : V → ℝ)
    (S : Finset V) : greedyWeightedIndepOn G w S ⊆ S := by
  classical
  induction S using Finset.strongInduction with | H S ih =>
  by_cases hS : S.Nonempty
  · rw [greedyWeightedIndepOn_of_nonempty G w hS]
    refine Finset.insert_subset_iff.mpr ⟨greedyPivot_mem G w hS, ?_⟩
    have hlt := greedyResidual_card_lt G w hS
    rw [greedyDiff_eq_sdiff] at hlt
    have hsub := ih _ (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.sdiff_subset, fun h ↦ by rw [h] at hlt; exact Nat.lt_irrefl _ hlt⟩)
    exact hsub.trans Finset.sdiff_subset
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, greedyWeightedIndepOn_empty]

/-- The vertex subset returned by `SimpleGraph.greedyWeightedIndepOn` is an independent set
in `G`. -/
theorem isIndepSet_greedyWeightedIndepOn {V : Type*} (G : SimpleGraph V) (w : V → ℝ)
    (S : Finset V) : G.IsIndepSet (greedyWeightedIndepOn G w S : Set V) := by
  classical
  induction S using Finset.strongInduction with | H S ih =>
  by_cases hS : S.Nonempty
  · rw [greedyWeightedIndepOn_of_nonempty G w hS]
    set v₀ := greedyPivot G w S hS
    set S' := S \ greedyClosedNbr G S v₀
    have hss : S' ⊂ S := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun h ↦ ?_⟩
      have hlt := greedyResidual_card_lt G w hS
      rw [greedyDiff_eq_sdiff] at hlt
      change S'.card < S.card at hlt
      rw [h] at hlt
      exact Nat.lt_irrefl _ hlt
    have hind' : G.IsIndepSet (greedyWeightedIndepOn G w S' : Set V) := ih S' hss
    have hsub' : greedyWeightedIndepOn G w S' ⊆ S' := greedyWeightedIndepOn_subset G w S'
    intro a ha b hb hab
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
    rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
    · exact absurd rfl hab
    · intro hadj
      have hbS' := Finset.mem_sdiff.mp (hsub' hb')
      exact hbS'.2 ((mem_greedyClosedNbr_iff G).mpr ⟨hbS'.1, Or.inr hadj⟩)
    · intro hadj
      have haS' := Finset.mem_sdiff.mp (hsub' ha')
      exact haS'.2 ((mem_greedyClosedNbr_iff G).mpr ⟨haS'.1, Or.inr hadj.symm⟩)
    · exact hind' ha' hb' hab
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, greedyWeightedIndepOn_empty]
    simp [IsIndepSet]

/-- **Subset GWMIN Theorem (Sakai–Togasaki–Yamazaki)**: for any finite vertex subset `S` on which
`w` is nonnegative, `SimpleGraph.greedyWeightedIndepOn G w S` has total weight at least
`∑ v ∈ S, w v / (1 + d_S(v))`, where `d_S(v)` is the number of neighbors of `v` in `S`. -/
theorem sum_div_one_add_indeg_le_greedyWeightedIndepOn {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : V → ℝ} {S : Finset V} (hw : ∀ v ∈ S, 0 ≤ w v) :
    ∑ v ∈ S, w v / (1 + ((S.filter (fun u ↦ G.Adj v u)).card : ℝ)) ≤
      ∑ v ∈ greedyWeightedIndepOn G w S, w v := by
  classical
  have hcongr_sum : ∀ T : Finset V,
      ∑ v ∈ T, w v / (1 + ((T.filter (fun u ↦ G.Adj v u)).card : ℝ)) =
        ∑ v ∈ T, greedyScore G w T v := fun T ↦
    Finset.sum_congr rfl fun v _ ↦ (greedyScore_eq G w T v).symm
  rw [hcongr_sum S]
  clear hcongr_sum
  induction S using Finset.strongInduction with | H S ih =>
  by_cases hS : S.Nonempty
  · set v₀ := greedyPivot G w S hS
    set N₀ := greedyClosedNbr G S v₀
    set S' := S \ N₀
    have hss : S' ⊂ S := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun h ↦ ?_⟩
      have hlt := greedyResidual_card_lt G w hS
      rw [greedyDiff_eq_sdiff] at hlt
      change S'.card < S.card at hlt
      rw [h] at hlt
      exact Nat.lt_irrefl _ hlt
    have hv₀S : v₀ ∈ S := greedyPivot_mem G w hS
    have hN₀_sub : N₀ ⊆ S := greedyClosedNbr_subset G S v₀
    have hsplit : ∑ v ∈ S, greedyScore G w S v =
        (∑ v ∈ N₀, greedyScore G w S v) + ∑ v ∈ S', greedyScore G w S v := by
      rw [← Finset.sum_sdiff hN₀_sub, add_comm]
    have hN₀_bound : ∑ v ∈ N₀, greedyScore G w S v ≤ w v₀ := by
      calc ∑ v ∈ N₀, greedyScore G w S v
          ≤ ∑ _v ∈ N₀, greedyScore G w S v₀ :=
            Finset.sum_le_sum fun v hv ↦ greedyScore_le_greedyPivot G w hS (hN₀_sub hv)
        _ = (N₀.card : ℝ) * greedyScore G w S v₀ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (1 + ((S.filter (fun u ↦ G.Adj v₀ u)).card : ℝ)) *
              (w v₀ / (1 + ((S.filter (fun u ↦ G.Adj v₀ u)).card : ℝ))) := by
            rw [greedyClosedNbr_card_eq G hv₀S, greedyScore_eq G w S v₀,
              Nat.cast_add, Nat.cast_one]
        _ = w v₀ := by
            have hpos : (0 : ℝ) < 1 + ((S.filter (fun u ↦ G.Adj v₀ u)).card : ℝ) := by positivity
            field_simp [hpos.ne']
    have hS'_mono : ∑ v ∈ S', greedyScore G w S v ≤ ∑ v ∈ S', greedyScore G w S' v := by
      refine Finset.sum_le_sum fun v hv ↦ ?_
      rw [greedyScore_eq G w S v, greedyScore_eq G w S' v]
      have hcard : (S'.filter (fun u ↦ G.Adj v u)).card ≤
          (S.filter (fun u ↦ G.Adj v u)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
      have hden_le : 1 + ((S'.filter (fun u ↦ G.Adj v u)).card : ℝ) ≤
          1 + ((S.filter (fun u ↦ G.Adj v u)).card : ℝ) := by gcongr
      have hden_pos : (0 : ℝ) < 1 + ((S'.filter (fun u ↦ G.Adj v u)).card : ℝ) := by positivity
      exact div_le_div_of_nonneg_left (hw v (Finset.sdiff_subset hv)) hden_pos hden_le
    have hIH : ∑ v ∈ S', greedyScore G w S' v ≤
        ∑ v ∈ greedyWeightedIndepOn G w S', w v :=
      ih S' hss (fun v hv ↦ hw v (Finset.sdiff_subset hv))
    have hv₀_notMem : v₀ ∉ greedyWeightedIndepOn G w S' := fun hmem ↦
      (Finset.mem_sdiff.mp (greedyWeightedIndepOn_subset G w S' hmem)).2
        (mem_greedyClosedNbr_self G hv₀S)
    rw [greedyWeightedIndepOn_of_nonempty G w hS, Finset.sum_insert hv₀_notMem]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, greedyWeightedIndepOn_empty]
    simp

/-- Degree-bounded variant of the subset GWMIN theorem: if every vertex in `S` has at most `d`
neighbors in `S` and `w` is nonnegative on `S`, then `SimpleGraph.greedyWeightedIndepOn G w S`
achieves weight at least `(∑ v ∈ S, w v) / (1 + d)`. -/
theorem sum_div_one_add_degree_le_of_degree_le {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : V → ℝ} {S : Finset V} {d : ℕ}
    (hd : ∀ v ∈ S, (S.filter (G.Adj v)).card ≤ d) (hw : ∀ v ∈ S, 0 ≤ w v) :
    (∑ v ∈ S, w v) / (1 + (d : ℝ)) ≤ ∑ v ∈ greedyWeightedIndepOn G w S, w v := by
  have h1 : (∑ v ∈ S, w v) / (1 + (d : ℝ)) = ∑ v ∈ S, w v / (1 + (d : ℝ)) := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  have h2 : ∑ v ∈ S, w v / (1 + (d : ℝ)) ≤
      ∑ v ∈ S, w v / (1 + ((S.filter (fun u ↦ G.Adj v u)).card : ℝ)) := by
    refine Finset.sum_le_sum fun v hv ↦ ?_
    have hcard : ((S.filter (fun u ↦ G.Adj v u)).card : ℝ) ≤ (d : ℝ) :=
      Nat.cast_le.mpr (hd v hv)
    have hpos : (0 : ℝ) < 1 + ((S.filter (fun u ↦ G.Adj v u)).card : ℝ) := by positivity
    exact div_le_div_of_nonneg_left (hw v hv) hpos (by linarith)
  exact le_trans (h1 ▸ h2) (sum_div_one_add_indeg_le_greedyWeightedIndepOn G hw)

end SubsetGWMIN

/-! ### 2. Full-Graph GWMIN and Caro–Wei Bounds -/

section FullGraphGWMIN

/-- Greedy weighted independent set of a finite simple graph `G` with vertex weights `w`, defined
by running `SimpleGraph.greedyWeightedIndepOn` on the full vertex set `Finset.univ`. -/
noncomputable def greedyWeightedIndep {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) : Finset V :=
  greedyWeightedIndepOn G w Finset.univ

/-- Definitional expansion of `SimpleGraph.greedyWeightedIndep`. -/
theorem greedyWeightedIndep_def {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) :
    greedyWeightedIndep G w = greedyWeightedIndepOn G w Finset.univ := by
  rw [greedyWeightedIndep]

/-- The vertex subset produced by `SimpleGraph.greedyWeightedIndep` is an independent set
in `G`. -/
theorem isIndepSet_greedyWeightedIndep {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) : G.IsIndepSet (greedyWeightedIndep G w : Set V) := by
  rw [greedyWeightedIndep_def]
  exact isIndepSet_greedyWeightedIndepOn G w Finset.univ

/-- **Full-Graph GWMIN Theorem (Sakai–Togasaki–Yamazaki)**: for any finite simple graph `G`
and nonnegative vertex weights `w : V → ℝ`, `SimpleGraph.greedyWeightedIndep G w` has total
weight at least `∑ v : V, w v / (1 + G.degree v)`. -/
theorem sum_div_one_add_degree_le_greedyWeightedIndep {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∑ v : V, w v / (1 + (G.degree v : ℝ)) ≤ ∑ v ∈ greedyWeightedIndep G w, w v := by
  have hfilt : ∀ v : V, (Finset.univ.filter (fun u ↦ G.Adj v u)).card = G.degree v := by
    intro v
    rw [← G.card_neighborFinset_eq_degree]
    congr 1
    ext u
    simp [mem_neighborFinset]
  have hsum : ∑ v : V, w v / (1 + (G.degree v : ℝ)) =
      ∑ v ∈ Finset.univ, w v / (1 + ((Finset.univ.filter (fun u ↦ G.Adj v u)).card : ℝ)) :=
    Finset.sum_congr rfl fun v _ ↦ by rw [hfilt v]
  rw [hsum, greedyWeightedIndep_def]
  exact sum_div_one_add_indeg_le_greedyWeightedIndepOn G (fun v _ ↦ hw v)

/-- Weighted Caro–Wei existence theorem: every finite simple graph `G` with nonnegative vertex
weights `w` admits an independent set `I` of total weight at least
`∑ v : V, w v / (1 + G.degree v)`. -/
theorem exists_isIndepSet_sum_div_one_add_degree_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧
      ∑ v : V, w v / (1 + (G.degree v : ℝ)) ≤ ∑ v ∈ I, w v :=
  ⟨greedyWeightedIndep G w, isIndepSet_greedyWeightedIndep G w,
    sum_div_one_add_degree_le_greedyWeightedIndep G hw⟩

/-- **Caro–Wei Bound via GWMIN**: taking unit vertex weights, the cardinality of
`SimpleGraph.greedyWeightedIndep G (fun _ ↦ 1)` is at least `∑ v : V, 1 / (1 + G.degree v)`. -/
theorem sum_inv_one_add_degree_le_card_greedyWeightedIndep {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v : V, (1 : ℝ) / (1 + (G.degree v : ℝ)) ≤
      ((greedyWeightedIndep G (fun _ ↦ 1)).card : ℝ) := by
  have h := sum_div_one_add_degree_le_greedyWeightedIndep G (w := fun _ ↦ (1 : ℝ))
    (fun _ ↦ zero_le_one)
  simpa using h

/-- **Caro–Wei Theorem**: the independence number `G.indepNum` of any finite simple graph `G`
is at least `∑ v : V, 1 / (1 + G.degree v)`. -/
theorem sum_inv_one_add_degree_le_indepNum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v : V, (1 : ℝ) / (1 + (G.degree v : ℝ)) ≤ (G.indepNum : ℝ) := by
  have hcard : (greedyWeightedIndep G (fun _ ↦ (1 : ℝ))).card ≤ G.indepNum :=
    (isIndepSet_greedyWeightedIndep G (fun _ ↦ 1)).card_le_indepNum
  exact le_trans (sum_inv_one_add_degree_le_card_greedyWeightedIndep G) (Nat.cast_le.mpr hcard)

end FullGraphGWMIN

/-! ### 3. Concrete Non-Degenerate Witnesses -/

section Witnesses

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

/-- Concrete witness on `K_3` (`completeGraph (Fin 3)`) with weights `![1, 2, 5]`: GWMIN
selects the unique maximum-weight singleton `{2}` of total weight `5 ≥ 8 / 3`. -/
theorem greedyWeightedIndep_witness_completeGraph_fin_three :
    (completeGraph (Fin 3)).IsIndepSet
        (greedyWeightedIndep (completeGraph (Fin 3)) ![1, 2, 5] : Set (Fin 3)) ∧
      greedyWeightedIndep (completeGraph (Fin 3)) ![1, 2, 5] = {2} ∧
      ∑ v ∈ greedyWeightedIndep (completeGraph (Fin 3)) ![1, 2, 5],
        (![1, 2, 5] : Fin 3 → ℝ) v = 5 ∧
      ∑ v : Fin 3, (![1, 2, 5] : Fin 3 → ℝ) v / (1 + ((completeGraph (Fin 3)).degree v : ℝ)) =
        8 / 3 := by
  let G := completeGraph (Fin 3)
  let w : Fin 3 → ℝ := ![1, 2, 5]
  have hne : (Finset.univ : Finset (Fin 3)).Nonempty := Finset.univ_nonempty
  set v₀ := greedyPivot G w Finset.univ hne
  have hscore : ∀ v : Fin 3, greedyScore G w Finset.univ v = w v / 3 := fun v ↦ by
    have hcard : (Finset.univ.filter (fun u ↦ G.Adj v u)).card = 2 := by
      fin_cases v <;> decide
    rw [greedyScore_eq, hcard]; norm_num
  have hv₀_max : w 2 / 3 ≤ w v₀ / 3 := by
    simpa [hscore] using greedyScore_le_greedyPivot G w hne (Finset.mem_univ (2 : Fin 3))
  have hv₀_eq : v₀ = 2 := by
    rcases fin3_cases v₀ with h | h | h
    · rw [h] at hv₀_max; norm_num [w] at hv₀_max
    · rw [h] at hv₀_max; norm_num [w] at hv₀_max
    · exact h
  have hnbr :
      Finset.univ \ greedyClosedNbr G Finset.univ (greedyPivot G w Finset.univ hne) = ∅ := by
    change Finset.univ \ greedyClosedNbr G Finset.univ v₀ = ∅
    rw [hv₀_eq]; ext u
    simp only [Finset.mem_sdiff, Finset.mem_univ, mem_greedyClosedNbr_iff,
      Finset.notMem_empty, iff_false, not_not, true_and]
    rcases fin3_cases u with rfl | rfl | rfl
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)
    · exact Or.inl rfl
  have hres : greedyWeightedIndep G w = {2} := by
    rw [greedyWeightedIndep_def, greedyWeightedIndepOn_of_nonempty G w hne, hnbr,
      greedyWeightedIndepOn_empty]
    change insert v₀ ∅ = {2}; rw [hv₀_eq]; rfl
  refine ⟨isIndepSet_greedyWeightedIndep G w, hres, ?_, ?_⟩
  · rw [hres, Finset.sum_singleton]; norm_num [w]
  · have hd : ∀ v : Fin 3, (completeGraph (Fin 3)).degree v = 2 := fun v ↦ by
      fin_cases v <;> decide
    simp only [Fin.sum_univ_three, hd, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num

/-- Concrete witness on `P_3` (`pathGraph 3`) with weights `![2, 1, 2]`: regardless of tie
breaking between endpoints `0` and `2`, GWMIN outputs `{0, 2}` of total weight `4 ≥ 7 / 3`. -/
theorem greedyWeightedIndep_witness_pathGraph_three :
    (pathGraph 3).IsIndepSet
        (greedyWeightedIndep (pathGraph 3) ![2, 1, 2] : Set (Fin 3)) ∧
      greedyWeightedIndep (pathGraph 3) ![2, 1, 2] = {0, 2} ∧
      ∑ v ∈ greedyWeightedIndep (pathGraph 3) ![2, 1, 2], (![2, 1, 2] : Fin 3 → ℝ) v = 4 ∧
      ∑ v : Fin 3, (![2, 1, 2] : Fin 3 → ℝ) v / (1 + ((pathGraph 3).degree v : ℝ)) = 7 / 3 := by
  let G := pathGraph 3
  let w : Fin 3 → ℝ := ![2, 1, 2]
  have hne : (Finset.univ : Finset (Fin 3)).Nonempty := Finset.univ_nonempty
  set v₀ := greedyPivot G w Finset.univ hne
  have hscore0 : greedyScore G w Finset.univ 0 = 1 := by
    have hf : Finset.univ.filter (fun u : Fin 3 ↦ G.Adj 0 u) = {1} := by
      ext u; fin_cases u <;> simp [G, pathGraph_adj]
    rw [greedyScore_eq, hf]; norm_num [w]
  have hscore1 : greedyScore G w Finset.univ 1 = 1 / 3 := by
    have hf : Finset.univ.filter (fun u : Fin 3 ↦ G.Adj 1 u) = {0, 2} := by
      ext u; fin_cases u <;> simp [G, pathGraph_adj]
    rw [greedyScore_eq, hf]; norm_num [w]
  have hv₀_cases : v₀ = 0 ∨ v₀ = 2 := by
    have hle := greedyScore_le_greedyPivot G w hne (Finset.mem_univ (0 : Fin 3))
    change greedyScore G w Finset.univ 0 ≤ greedyScore G w Finset.univ v₀ at hle
    rcases fin3_cases v₀ with h | h | h
    · exact Or.inl h
    · rw [h, hscore0, hscore1] at hle; linarith
    · exact Or.inr h
  have hstep_singleton : ∀ a : Fin 3,
      greedyWeightedIndepOn G w ({a} : Finset (Fin 3)) = {a} := fun a ↦ by
    have hnea : ({a} : Finset (Fin 3)).Nonempty := Finset.singleton_nonempty a
    rw [greedyWeightedIndepOn_of_nonempty G w hnea]
    have hpiv : greedyPivot G w ({a} : Finset (Fin 3)) hnea = a :=
      Finset.mem_singleton.mp (greedyPivot_mem G w hnea)
    have hsdiff : ({a} : Finset (Fin 3)) \
        greedyClosedNbr G {a} (greedyPivot G w ({a} : Finset (Fin 3)) hnea) = ∅ := by
      rw [hpiv]; ext u
      simp only [mem_greedyClosedNbr_iff, Finset.mem_sdiff, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro rfl hnot; exact hnot rfl (Or.inl rfl)
    rw [hsdiff, greedyWeightedIndepOn_empty, hpiv]; rfl
  have hres : greedyWeightedIndep G w = {0, 2} := by
    rw [greedyWeightedIndep_def, greedyWeightedIndepOn_of_nonempty G w hne]
    rcases hv₀_cases with h0 | h2
    · have hsdiff : Finset.univ \
          greedyClosedNbr G Finset.univ (greedyPivot G w Finset.univ hne) = {2} := by
        change Finset.univ \ greedyClosedNbr G Finset.univ v₀ = {2}
        rw [h0]; ext u; fin_cases u <;> simp [mem_greedyClosedNbr_iff, G, pathGraph_adj]
      rw [hsdiff, hstep_singleton 2]; change insert v₀ {2} = {0, 2}; rw [h0]
    · have hsdiff : Finset.univ \
          greedyClosedNbr G Finset.univ (greedyPivot G w Finset.univ hne) = {0} := by
        change Finset.univ \ greedyClosedNbr G Finset.univ v₀ = {0}
        rw [h2]; ext u; fin_cases u <;> simp [mem_greedyClosedNbr_iff, G, pathGraph_adj]
      rw [hsdiff, hstep_singleton 0]; change insert v₀ {0} = {0, 2}; rw [h2]
      ext u; simp [or_comm]
  refine ⟨isIndepSet_greedyWeightedIndep G w, hres, ?_, ?_⟩
  · rw [hres, Finset.sum_pair (by decide)]; norm_num [w]
  · have hdeg : ∀ (v : Fin 3) (S : Finset (Fin 3)),
        (pathGraph 3).neighborFinset v = S → (pathGraph 3).degree v = S.card := fun v S h ↦ by
      rw [← (pathGraph 3).card_neighborFinset_eq_degree, h]
    have hd0 := hdeg 0 {1} (by ext u; fin_cases u <;> simp [pathGraph_adj])
    have hd1 := hdeg 1 {0, 2} (by ext u; fin_cases u <;> simp [pathGraph_adj])
    have hd2 := hdeg 2 {1} (by ext u; fin_cases u <;> simp [pathGraph_adj])
    simp only [Fin.sum_univ_three, hd0, hd1, hd2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num

/-- Concrete witness on the 3-leaf star `K_{1,3}` (`starGraph (0 : Fin 4)`) with center weight
`5` and leaf weights `2`: GWMIN selects `{0}` of weight `5 ≥ 5 / 4 + 3 * (2 / 2) = 17 / 4`, even
though the leaf independent set `{1, 2, 3}` has strictly larger total weight `6`. -/
theorem greedyWeightedIndep_witness_starGraph_fin_four :
    (starGraph (0 : Fin 4)).IsIndepSet
        (greedyWeightedIndep (starGraph (0 : Fin 4)) ![5, 2, 2, 2] : Set (Fin 4)) ∧
      greedyWeightedIndep (starGraph (0 : Fin 4)) ![5, 2, 2, 2] = {0} ∧
      ∑ v ∈ greedyWeightedIndep (starGraph (0 : Fin 4)) ![5, 2, 2, 2],
        (![5, 2, 2, 2] : Fin 4 → ℝ) v = 5 ∧
      ∑ v : Fin 4, (![5, 2, 2, 2] : Fin 4 → ℝ) v /
        (1 + ((starGraph (0 : Fin 4)).degree v : ℝ)) = 17 / 4 ∧
      (starGraph (0 : Fin 4)).IsIndepSet ({1, 2, 3} : Set (Fin 4)) ∧
      ∑ v ∈ ({1, 2, 3} : Finset (Fin 4)), (![5, 2, 2, 2] : Fin 4 → ℝ) v = 6 := by
  let G := starGraph (0 : Fin 4)
  let w : Fin 4 → ℝ := ![5, 2, 2, 2]
  have hne : (Finset.univ : Finset (Fin 4)).Nonempty := Finset.univ_nonempty
  set v₀ := greedyPivot G w Finset.univ hne
  have hscore0 : greedyScore G w Finset.univ 0 = 5 / 4 := by
    have hf : Finset.univ.filter (fun u : Fin 4 ↦ G.Adj 0 u) = {1, 2, 3} := by
      ext u; fin_cases u <;> simp [G, starGraph_adj]
    rw [greedyScore_eq, hf]; norm_num [w]
  have hscore_leaf : ∀ i : Fin 4, i ≠ 0 → greedyScore G w Finset.univ i = 1 := fun i hi ↦ by
    have hf : Finset.univ.filter (fun u : Fin 4 ↦ G.Adj i u) = {0} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, G,
        starGraph_adj]
      exact ⟨fun ⟨_, h0⟩ ↦ h0.elim (fun h ↦ absurd h hi) id, fun h ↦ ⟨h ▸ hi, Or.inr h⟩⟩
    have hwi : w i = 2 := by fin_cases i <;> first | exact absurd rfl hi | simp [w]
    rw [greedyScore_eq, hf, Finset.card_singleton, hwi]; norm_num
  have hv₀_eq : v₀ = 0 := by
    by_contra hne0
    have hle := greedyScore_le_greedyPivot G w hne (Finset.mem_univ (0 : Fin 4))
    change greedyScore G w Finset.univ 0 ≤ greedyScore G w Finset.univ v₀ at hle
    rw [hscore0, hscore_leaf v₀ hne0] at hle; linarith
  have hnbr : Finset.univ \
      greedyClosedNbr G Finset.univ (greedyPivot G w Finset.univ hne) = ∅ := by
    change Finset.univ \ greedyClosedNbr G Finset.univ v₀ = ∅
    rw [hv₀_eq]; ext u; fin_cases u <;> simp [mem_greedyClosedNbr_iff, G, starGraph_adj]
  have hres : greedyWeightedIndep G w = {0} := by
    rw [greedyWeightedIndep_def, greedyWeightedIndepOn_of_nonempty G w hne, hnbr,
      greedyWeightedIndepOn_empty]
    change insert v₀ ∅ = {0}; rw [hv₀_eq]; rfl
  refine ⟨isIndepSet_greedyWeightedIndep G w, hres, ?_, ?_, ?_, ?_⟩
  · rw [hres, Finset.sum_singleton]; norm_num [w]
  · have hd0 : (starGraph (0 : Fin 4)).degree 0 = 3 := by
      rw [degree_starGraph_center]; norm_num
    have hd1 : (starGraph (0 : Fin 4)).degree 1 = 1 := degree_starGraph_of_ne_center (by decide)
    have hd2 : (starGraph (0 : Fin 4)).degree 2 = 1 := degree_starGraph_of_ne_center (by decide)
    have hd3 : (starGraph (0 : Fin 4)).degree 3 = 1 := degree_starGraph_of_ne_center (by decide)
    simp only [Fin.sum_univ_four, hd0, hd1, hd2, hd3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
  · intro a ha b hb _ hadj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rw [starGraph_adj] at hadj
    rcases hadj.2 with rfl | rfl
    · rcases ha with h | h | h <;> simp at h
    · rcases hb with h | h | h <;> simp at h
  · rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; norm_num [w]

end Witnesses

end SimpleGraph
