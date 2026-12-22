module

public import PaperLib.Combinatorics.ExtremalGraphTheory.BondySimonovits
public import PaperLib.Combinatorics.ExtremalGraphTheory.FourCycleExtremal
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Data.Set.Card

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

/-!
# Codegree Threshold Graphs in Even-Cycle-Free Hosts

Given a simple graph `G` and a threshold `t : ℕ`, the **codegree threshold graph**
`SimpleGraph.codegreeGraph G t` joins two distinct vertices `u ≠ v` precisely when they have at
least `t` common neighbors in `G`.

When the host graph `G` is finite and `C_8`-free (`(cycleGraph 8).Free G`) and the threshold
satisfies `8 ≤ t`, greedy vertex-avoiding extensions in `G` show that:
1. `G.codegreeGraph t` is `C_4`-free (`SimpleGraph.free_cycleGraph_four_codegreeGraph`).
2. Inside the `G`-neighborhood of every vertex `w`, `G.codegreeGraph t` is `P_4`-free
   (`SimpleGraph.free_pathGraph_four_induce_neighborSet_codegreeGraph`).
3. Consequently, by the Erdős–Gallai path bound at `r = 4` (`BondySimonovits`), each local
   induced codegree graph `(G.codegreeGraph t).induce (G.neighborFinset w)` has at most
   `G.degree w` edges, yielding the linear codegree budget `t * |E(G^{(t)})| ≤ 2 * |E(G)|`.

In addition, any four pairwise distinct vertices in a finite `C_8`-free graph share at most `3`
common neighbors (`SimpleGraph.card_commonNeighbors_four_le_three_of_free_cycleGraph_eight`).

## Main declarations

* `SimpleGraph.codegreeGraph`, `SimpleGraph.codegreeGraph_def`, `SimpleGraph.codegreeGraph_adj`:
  codegree threshold graph at threshold `t` and its definitional/simplification API.
* `SimpleGraph.codegreeGraph_le_codegreeGraph`, `SimpleGraph.codegreeGraph_zero`,
  `SimpleGraph.codegreeGraph_bot`, `SimpleGraph.codegreeGraph_mono`:
  antitonicity in `t`, boundary values at `t = 0` and on `⊥`, and monotonicity in the host `G`.
* `SimpleGraph.ncard_commonNeighbors_eq_card_neighborFinset_inter`,
  `SimpleGraph.instDecidableRelCodegreeGraphAdj`: finite cardinality bridge and decidability.
* `SimpleGraph.card_commonNeighbors_four_le_three_of_free_cycleGraph_eight`:
  four distinct vertices in a finite `C_8`-free graph have at most `3` common neighbors.
* `SimpleGraph.free_cycleGraph_four_codegreeGraph`,
  `SimpleGraph.ncard_commonNeighbors_codegreeGraph_le_one`:
  `C_4`-freeness of `G.codegreeGraph t` for `8 ≤ t` and pairwise codegree `≤ 1` inside it.
* `SimpleGraph.free_pathGraph_four_induce_neighborSet_codegreeGraph`:
  `P_4`-freeness of `(G.codegreeGraph t).induce (G.neighborSet w)` for `8 ≤ t`.
* `SimpleGraph.card_edgeFinset_induce_neighborSet_codegreeGraph_le`,
  `SimpleGraph.sum_codegree_codegreeGraph_le`,
  `SimpleGraph.mul_card_edgeFinset_codegreeGraph_le`,
  `SimpleGraph.card_edgeFinset_codegreeGraph_le_reiman`:
  neighborhood-induced edge bound, total codegree sum bound, linear edge-budget inequality, and
  Reiman upper bound.
* `SimpleGraph.codegreeGraph_completeBipartiteGraph_three`,
  `SimpleGraph.not_free_cycleGraph_four_codegreeGraph_top_fin_four`:
  concrete nontrivial positive and threshold-sharpness witnesses.

## References

* Zian Chen, Jinghua Deng, *The exact generalized Turán number for \(C_6\) in \(C_8\)-free
  graphs*, arXiv:2607.03856 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Definition and Basic API of Codegree Threshold Graphs -/

section Basic

/-- The **codegree threshold graph** `G.codegreeGraph t` on the same vertex set as `G`:
two distinct vertices `u ≠ v` are adjacent iff they have at least `t` common neighbors in `G`. -/
def codegreeGraph {V : Type*} (G : SimpleGraph V) (t : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ t ≤ (G.commonNeighbors u v).ncard
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [G.commonNeighbors_symm] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `SimpleGraph.codegreeGraph`. -/
theorem codegreeGraph_def {V : Type*} (G : SimpleGraph V) (t : ℕ) :
    G.codegreeGraph t =
      { Adj := fun u v ↦ u ≠ v ∧ t ≤ (G.commonNeighbors u v).ncard
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [G.commonNeighbors_symm] using h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization for `SimpleGraph.codegreeGraph`. -/
@[simp, grind =]
theorem codegreeGraph_adj {V : Type*} {G : SimpleGraph V} {t : ℕ} {u v : V} :
    (G.codegreeGraph t).Adj u v ↔ u ≠ v ∧ t ≤ (G.commonNeighbors u v).ncard := Iff.rfl

/-- `G.codegreeGraph t` is antitone in the threshold `t`: raising `t` yields a subgraph. -/
theorem codegreeGraph_le_codegreeGraph {V : Type*} {G : SimpleGraph V} {t₁ t₂ : ℕ}
    (h : t₁ ≤ t₂) : G.codegreeGraph t₂ ≤ G.codegreeGraph t₁ :=
  fun _ _ hadj ↦ ⟨hadj.1, h.trans hadj.2⟩

/-- At threshold `t = 0`, `G.codegreeGraph 0` is the complete graph `⊤`. -/
theorem codegreeGraph_zero {V : Type*} (G : SimpleGraph V) :
    G.codegreeGraph 0 = ⊤ := by
  ext u v
  simp

/-- At any positive threshold `1 ≤ t`, the codegree graph of the empty graph `⊥` is `⊥`. -/
theorem codegreeGraph_bot {V : Type*} {t : ℕ} (ht : 1 ≤ t) :
    (⊥ : SimpleGraph V).codegreeGraph t = ⊥ := by
  ext u v
  simp only [codegreeGraph_adj, commonNeighbors_bot_eq, Set.ncard_empty, bot_adj, iff_false,
    not_and]
  intro _
  omega

/-- On a finite vertex type, `G.codegreeGraph t` is monotone in the host graph `G`. -/
theorem codegreeGraph_mono {V : Type*} [Finite V] {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂)
    (t : ℕ) : G₁.codegreeGraph t ≤ G₂.codegreeGraph t := by
  intro u v ⟨hne, ht⟩
  refine ⟨hne, ht.trans (Set.ncard_le_ncard (fun w hw ↦ ?_) (Set.toFinite _))⟩
  rw [mem_commonNeighbors] at hw ⊢
  exact ⟨h hw.1, h hw.2⟩

/-- On finite graphs, `(G.commonNeighbors u v).ncard` equals the finset cardinality
`#(G.neighborFinset u ∩ G.neighborFinset v)`. -/
theorem ncard_commonNeighbors_eq_card_neighborFinset_inter {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (G.commonNeighbors u v).ncard = #(G.neighborFinset u ∩ G.neighborFinset v) := by
  have hcoe : ((G.neighborFinset u ∩ G.neighborFinset v : Finset V) : Set V) =
      G.commonNeighbors u v := by
    rw [Finset.coe_inter, G.coe_neighborFinset, G.coe_neighborFinset, G.commonNeighbors_eq]
  rw [← hcoe, Set.ncard_coe_finset]

/-- Decidable adjacency instance for `G.codegreeGraph t` on finite decidable graphs. -/
instance instDecidableRelCodegreeGraphAdj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    DecidableRel (G.codegreeGraph t).Adj := fun u v ↦
  decidable_of_iff (u ≠ v ∧ t ≤ #(G.neighborFinset u ∩ G.neighborFinset v)) <| by
    simp [codegreeGraph_adj, ncard_commonNeighbors_eq_card_neighborFinset_inter]

end Basic

/-! ### 2. Common-Neighbor Bounds and Cycle/Path Freeness in `C_8`-Free Hosts -/

section CycleAndPathFreeness

private lemma injective_vec4 {V : Type*} {x₁ x₂ x₃ x₄ : V}
    (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₁₄ : x₁ ≠ x₄)
    (h₂₃ : x₂ ≠ x₃) (h₂₄ : x₂ ≠ x₄) (h₃₄ : x₃ ≠ x₄) :
    Function.Injective ![x₁, x₂, x₃, x₄] := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> dsimp at hij <;>
    first
    | rfl
    | exact absurd hij ‹_›
    | exact absurd hij.symm ‹_›

private lemma not_free_cycleGraph_eight_of_complete_bipartite {V : Type*} {G : SimpleGraph V}
    {x y : Fin 4 → V} (hx : Function.Injective x) (hy : Function.Injective y)
    (hadj : ∀ i j : Fin 4, G.Adj (x i) (y j)) : ¬ (cycleGraph 8).Free G := by
  let f : Fin 8 → V := fun k ↦
    if k.val % 2 = 0 then x ⟨k.val / 2, by omega⟩ else y ⟨k.val / 2, by omega⟩
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    dsimp only [f] at hab
    by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0
    · simp only [ha, hb, ↓reduceIte] at hab
      have hdiv : a.val / 2 = b.val / 2 := congrArg Fin.val (hx hab)
      exact Fin.ext (by omega)
    · simp only [ha, hb, ↓reduceIte] at hab
      exact False.elim (G.ne_of_adj (hadj _ _) hab)
    · simp only [ha, hb, ↓reduceIte] at hab
      exact False.elim ((G.ne_of_adj (hadj _ _)).symm hab)
    · simp only [ha, hb, ↓reduceIte] at hab
      have hdiv : a.val / 2 = b.val / 2 := congrArg Fin.val (hy hab)
      exact Fin.ext (by omega)
  have hf_adj : ∀ {a b : Fin 8}, (cycleGraph 8).Adj a b → G.Adj (f a) (f b) := by
    intro a b hab
    have hpar : a.val % 2 ≠ b.val % 2 := by
      rcases cycleGraph_adj.mp hab with h | h
      · have ha : a = 1 + b := sub_eq_iff_eq_add.mp h
        have hval : a.val = (1 + b.val) % 8 := by rw [ha]; simp [Fin.val_add]
        omega
      · have hb : b = 1 + a := sub_eq_iff_eq_add.mp h
        have hval : b.val = (1 + a.val) % 8 := by rw [hb]; simp [Fin.val_add]
        omega
    dsimp only [f]
    by_cases ha : a.val % 2 = 0
    · have hb : b.val % 2 ≠ 0 := by omega
      simp only [ha, hb, ↓reduceIte]
      exact hadj _ _
    · have hb : b.val % 2 = 0 := by omega
      simp only [ha, hb, ↓reduceIte]
      exact (hadj _ _).symm
  exact fun hfree ↦ hfree ⟨⟨f, hf_adj⟩, hf_inj⟩

/-- In a finite `cycleGraph 8`-free simple graph `G`, any four pairwise distinct vertices
`x₁, x₂, x₃, x₄` have at most `3` common neighbors. -/
theorem card_commonNeighbors_four_le_three_of_free_cycleGraph_eight {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : (cycleGraph 8).Free G) {x₁ x₂ x₃ x₄ : V}
    (hx₁₂ : x₁ ≠ x₂) (hx₁₃ : x₁ ≠ x₃) (hx₁₄ : x₁ ≠ x₄)
    (hx₂₃ : x₂ ≠ x₃) (hx₂₄ : x₂ ≠ x₄) (hx₃₄ : x₃ ≠ x₄) :
    #(G.neighborFinset x₁ ∩ G.neighborFinset x₂ ∩
      G.neighborFinset x₃ ∩ G.neighborFinset x₄) ≤ 3 := by
  by_contra! hgt
  set S : Finset V :=
    G.neighborFinset x₁ ∩ G.neighborFinset x₂ ∩ G.neighborFinset x₃ ∩ G.neighborFinset x₄
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (show 4 ≤ #S by omega)
  obtain ⟨y₁, y₂, y₃, y₄, hy₁₂, hy₁₃, hy₁₄, hy₂₃, hy₂₄, hy₃₄, hT_eq⟩ :=
    Finset.card_eq_four.mp hTcard
  let x : Fin 4 → V := ![x₁, x₂, x₃, x₄]
  let y : Fin 4 → V := ![y₁, y₂, y₃, y₄]
  have hx_inj : Function.Injective x := injective_vec4 hx₁₂ hx₁₃ hx₁₄ hx₂₃ hx₂₄ hx₃₄
  have hy_inj : Function.Injective y := injective_vec4 hy₁₂ hy₁₃ hy₁₄ hy₂₃ hy₂₄ hy₃₄
  have hadj : ∀ i j : Fin 4, G.Adj (x i) (y j) := by
    intro i j
    have hyT : y j ∈ T := by rw [hT_eq]; fin_cases j <;> simp [y]
    have hyS := hTS hyT
    simp only [S, Finset.mem_inter, G.mem_neighborFinset] at hyS
    fin_cases i
    · exact hyS.1.1.1
    · exact hyS.1.1.2
    · exact hyS.1.2
    · exact hyS.2
  exact not_free_cycleGraph_eight_of_complete_bipartite hx_inj hy_inj hadj hfree

private lemma exists_mem_commonNeighbors_notMem {V : Type*}
    {G : SimpleGraph V} {t : ℕ} {u v : V} (hadj : (G.codegreeGraph t).Adj u v)
    (F : Finset V) (hF : F.card < t) :
    ∃ w : V, G.Adj u w ∧ G.Adj v w ∧ w ∉ F := by
  classical
  have ht : t ≤ (G.commonNeighbors u v).ncard := (codegreeGraph_adj.mp hadj).2
  have hfin : (G.commonNeighbors u v).Finite :=
    Set.finite_of_ncard_pos (lt_of_lt_of_le (Nat.zero_lt_of_lt hF) ht)
  have hpos : 0 < (hfin.toFinset \ F).card := by
    have hsdiff := Finset.le_card_sdiff F hfin.toFinset
    have hcard : hfin.toFinset.card = (G.commonNeighbors u v).ncard :=
      (Set.ncard_eq_toFinset_card _ hfin).symm
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_sdiff, Set.Finite.mem_toFinset, mem_commonNeighbors] at hw
  exact ⟨w, hw.1.1, hw.1.2, hw.2⟩

private lemma not_free_cycleGraph_eight_of_nodup {V : Type*} {G : SimpleGraph V}
    {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : V}
    (hnd : [a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇].Nodup)
    (h01 : G.Adj a₀ a₁) (h12 : G.Adj a₁ a₂) (h23 : G.Adj a₂ a₃) (h34 : G.Adj a₃ a₄)
    (h45 : G.Adj a₄ a₅) (h56 : G.Adj a₅ a₆) (h67 : G.Adj a₆ a₇) (h70 : G.Adj a₇ a₀) :
    ¬ (cycleGraph 8).Free G := by
  let l : List V := [a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇]
  let x : Fin 8 → V := fun i ↦ l[i.val]'(by simp [l])
  have hx_inj : Function.Injective x := fun i j hij ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  have hx_adj : ∀ i : Fin 8, G.Adj (x i) (x (i + 1)) := fun i ↦ by
    fin_cases i <;> assumption
  exact fun hfree ↦ hfree ⟨⟨x, fun {i j} hij ↦ by
    rcases cycleGraph_adj.mp hij with h | h
    · rw [sub_eq_iff_eq_add.mp h, add_comm 1 j]
      exact (hx_adj j).symm
    · rw [sub_eq_iff_eq_add.mp h, add_comm 1 i]
      exact hx_adj i⟩, hx_inj⟩

/-- In any `cycleGraph 8`-free simple graph `G`, the codegree threshold graph `G.codegreeGraph t`
is `cycleGraph 4`-free whenever `8 ≤ t`. -/
theorem free_cycleGraph_four_codegreeGraph {V : Type*} {G : SimpleGraph V}
    (hfree : (cycleGraph 8).Free G) {t : ℕ} (ht : 8 ≤ t) :
    (cycleGraph 4).Free (G.codegreeGraph t) := by
  classical
  rintro ⟨f⟩
  let v₁ := f 0
  let v₂ := f 1
  let v₃ := f 2
  let v₄ := f 3
  have hv₁₂ : (G.codegreeGraph t).Adj v₁ v₂ := f.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 1)
  have hv₂₃ : (G.codegreeGraph t).Adj v₂ v₃ := f.toHom.map_adj (by decide : (cycleGraph 4).Adj 1 2)
  have hv₃₄ : (G.codegreeGraph t).Adj v₃ v₄ := f.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 3)
  have hv₄₁ : (G.codegreeGraph t).Adj v₄ v₁ := f.toHom.map_adj (by decide : (cycleGraph 4).Adj 3 0)
  let F₁ : Finset V := {v₁, v₂, v₃, v₄}
  have hF₁ : F₁.card ≤ 4 := by
    have h1 := card_insert_le v₁ {v₂, v₃, v₄}
    have h2 := card_insert_le v₂ {v₃, v₄}
    have h3 := card_insert_le v₃ ({v₄} : Finset V)
    have h4 := card_singleton v₄
    dsimp only [F₁]; omega
  obtain ⟨w₁, hw₁₁, hw₁₂, hw₁F⟩ := exists_mem_commonNeighbors_notMem hv₁₂ F₁ (by omega)
  let F₂ : Finset V := insert w₁ F₁
  have hF₂ : F₂.card ≤ 5 := (card_insert_le w₁ F₁).trans (by omega)
  obtain ⟨w₂, hw₂₁, hw₂₂, hw₂F⟩ := exists_mem_commonNeighbors_notMem hv₂₃ F₂ (by omega)
  let F₃ : Finset V := insert w₂ F₂
  have hF₃ : F₃.card ≤ 6 := (card_insert_le w₂ F₂).trans (by omega)
  obtain ⟨w₃, hw₃₁, hw₃₂, hw₃F⟩ := exists_mem_commonNeighbors_notMem hv₃₄ F₃ (by omega)
  let F₄ : Finset V := insert w₃ F₃
  have hF₄ : F₄.card ≤ 7 := (card_insert_le w₃ F₃).trans (by omega)
  obtain ⟨w₄, hw₄₁, hw₄₂, hw₄F⟩ := exists_mem_commonNeighbors_notMem hv₄₁ F₄ (by omega)
  have hv_inj : ∀ i j : Fin 4, i ≠ j → f i ≠ f j := fun _ _ hij ↦ f.injective.ne hij
  have h12 : v₁ ≠ v₂ := hv_inj 0 1 (by decide)
  have h13 : v₁ ≠ v₃ := hv_inj 0 2 (by decide)
  have h14 : v₁ ≠ v₄ := hv_inj 0 3 (by decide)
  have h23 : v₂ ≠ v₃ := hv_inj 1 2 (by decide)
  have h24 : v₂ ≠ v₄ := hv_inj 1 3 (by decide)
  have h34 : v₃ ≠ v₄ := hv_inj 2 3 (by decide)
  simp only [F₂, F₁, Finset.mem_insert, Finset.mem_singleton, not_or] at hw₁F hw₂F
  simp only [F₄, F₃, F₂, F₁, Finset.mem_insert, Finset.mem_singleton, not_or] at hw₃F hw₄F
  rcases hw₁F with ⟨h₁₁, h₁₂, h₁₃, h₁₄⟩
  rcases hw₂F with ⟨h₂w₁, h₂₁, h₂₂, h₂₃, h₂₄⟩
  rcases hw₃F with ⟨h₃w₂, h₃w₁, h₃₁, h₃₂, h₃₃, h₃₄⟩
  rcases hw₄F with ⟨h₄w₃, h₄w₂, h₄w₁, h₄₁, h₄₂, h₄₃, h₄₄⟩
  have hnd : [v₁, w₁, v₂, w₂, v₃, w₃, v₄, w₄].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨Ne.symm h₁₁, h12, Ne.symm h₂₁, h13, Ne.symm h₃₁, h14, Ne.symm h₄₁⟩,
      ⟨h₁₂, Ne.symm h₂w₁, h₁₃, Ne.symm h₃w₁, h₁₄, Ne.symm h₄w₁⟩,
      ⟨Ne.symm h₂₂, h23, Ne.symm h₃₂, h24, Ne.symm h₄₂⟩,
      ⟨h₂₃, Ne.symm h₃w₂, h₂₄, Ne.symm h₄w₂⟩,
      ⟨Ne.symm h₃₃, h34, Ne.symm h₄₃⟩, ⟨h₃₄, Ne.symm h₄w₃⟩, Ne.symm h₄₄⟩
  exact not_free_cycleGraph_eight_of_nodup hnd
    hw₁₁ hw₁₂.symm hw₂₁ hw₂₂.symm hw₃₁ hw₃₂.symm hw₄₁ hw₄₂.symm hfree

/-- For `8 ≤ t`, every pair of distinct vertices has at most `1` common neighbor in
`G.codegreeGraph t` when `G` is finite and `cycleGraph 8`-free. -/
theorem ncard_commonNeighbors_codegreeGraph_le_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (hfree : (cycleGraph 8).Free G) {t : ℕ} (ht : 8 ≤ t) {u v : V} (huv : u ≠ v) :
    ((G.codegreeGraph t).commonNeighbors u v).ncard ≤ 1 :=
  free_cycleGraph_four_iff_ncard_commonNeighbors_le_one.mp
    (free_cycleGraph_four_codegreeGraph hfree ht) huv

/-- In any `cycleGraph 8`-free simple graph `G`, for every vertex `w : V` and threshold
`8 ≤ t`, the induced subgraph `(G.codegreeGraph t).induce (G.neighborSet w)` is
`pathGraph 4`-free. -/
theorem free_pathGraph_four_induce_neighborSet_codegreeGraph {V : Type*}
    {G : SimpleGraph V} (hfree : (cycleGraph 8).Free G) {t : ℕ} (ht : 8 ≤ t) (w : V) :
    (pathGraph 4).Free ((G.codegreeGraph t).induce (G.neighborSet w)) := by
  classical
  rintro ⟨f⟩
  let a := (f 0).val
  let b := (f 1).val
  let c := (f 2).val
  let d := (f 3).val
  have hwa : G.Adj w a := (f 0).property
  have hwb : G.Adj w b := (f 1).property
  have hwc : G.Adj w c := (f 2).property
  have hwd : G.Adj w d := (f 3).property
  have hab : (G.codegreeGraph t).Adj a b :=
    f.toHom.map_adj (by simp [pathGraph_adj] : (pathGraph 4).Adj 0 1)
  have hbc : (G.codegreeGraph t).Adj b c :=
    f.toHom.map_adj (by simp [pathGraph_adj] : (pathGraph 4).Adj 1 2)
  have hcd : (G.codegreeGraph t).Adj c d :=
    f.toHom.map_adj (by simp [pathGraph_adj] : (pathGraph 4).Adj 2 3)
  let F₁ : Finset V := {w, a, b, c, d}
  have hF₁ : F₁.card ≤ 5 := by
    have h1 := card_insert_le w {a, b, c, d}
    have h2 := card_insert_le a {b, c, d}
    have h3 := card_insert_le b {c, d}
    have h4 := card_insert_le c ({d} : Finset V)
    have h5 := card_singleton d
    dsimp only [F₁]; omega
  obtain ⟨w₁, hw₁₁, hw₁₂, hw₁F⟩ := exists_mem_commonNeighbors_notMem hab F₁ (by omega)
  let F₂ : Finset V := insert w₁ F₁
  have hF₂ : F₂.card ≤ 6 := (card_insert_le w₁ F₁).trans (by omega)
  obtain ⟨w₂, hw₂₁, hw₂₂, hw₂F⟩ := exists_mem_commonNeighbors_notMem hbc F₂ (by omega)
  let F₃ : Finset V := insert w₂ F₂
  have hF₃ : F₃.card ≤ 7 := (card_insert_le w₂ F₂).trans (by omega)
  obtain ⟨w₃, hw₃₁, hw₃₂, hw₃F⟩ := exists_mem_commonNeighbors_notMem hcd F₃ (by omega)
  have hsub_inj : ∀ i j : Fin 4, i ≠ j → (f i).val ≠ (f j).val := fun _ _ hij ↦
    Subtype.val_injective.ne (f.injective.ne hij)
  simp only [F₃, F₂, F₁, Finset.mem_insert, Finset.mem_singleton, not_or] at hw₁F hw₂F hw₃F
  rcases hw₁F with ⟨h₁w, h₁a, h₁b, h₁c, h₁d⟩
  rcases hw₂F with ⟨h₂w₁, h₂w, h₂a, h₂b, h₂c, h₂d⟩
  rcases hw₃F with ⟨h₃w₂, h₃w₁, h₃w, h₃a, h₃b, h₃c, h₃d⟩
  have hnd : [w, a, w₁, b, w₂, c, w₃, d].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨G.ne_of_adj hwa, Ne.symm h₁w, G.ne_of_adj hwb, Ne.symm h₂w, G.ne_of_adj hwc,
        Ne.symm h₃w, G.ne_of_adj hwd⟩,
      ⟨Ne.symm h₁a, hsub_inj 0 1 (by decide), Ne.symm h₂a, hsub_inj 0 2 (by decide),
        Ne.symm h₃a, hsub_inj 0 3 (by decide)⟩,
      ⟨h₁b, Ne.symm h₂w₁, h₁c, Ne.symm h₃w₁, h₁d⟩,
      ⟨Ne.symm h₂b, hsub_inj 1 2 (by decide), Ne.symm h₃b, hsub_inj 1 3 (by decide)⟩,
      ⟨h₂c, Ne.symm h₃w₂, h₂d⟩, ⟨Ne.symm h₃c, hsub_inj 2 3 (by decide)⟩, h₃d⟩
  exact not_free_cycleGraph_eight_of_nodup hnd
    hwa hw₁₁ hw₁₂.symm hw₂₁ hw₂₂.symm hw₃₁ hw₃₂.symm hwd.symm hfree

end CycleAndPathFreeness

/-! ### 3. Linear Codegree Budget -/

section LinearBudget

/-- For a finite `cycleGraph 8`-free graph `G`, `8 ≤ t`, and `w : V`, the induced subgraph of
`G.codegreeGraph t` on `G.neighborFinset w` has at most `G.degree w` edges. -/
theorem card_edgeFinset_induce_neighborSet_codegreeGraph_le {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfree : (cycleGraph 8).Free G) {t : ℕ} (ht : 8 ≤ t) (w : V) :
    #((G.codegreeGraph t).induce (G.neighborFinset w : Set V)).edgeFinset ≤ G.degree w := by
  have hiso : (G.codegreeGraph t).induce (G.neighborFinset w : Set V) ≃g
      (G.codegreeGraph t).induce (G.neighborSet w) :=
    { toFun := fun x ↦ ⟨x.val, (G.mem_neighborFinset w x.val).mp x.property⟩
      invFun := fun x ↦ ⟨x.val, (G.mem_neighborFinset w x.val).mpr x.property⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hfree_p4 :
      (pathGraph 4).Free ((G.codegreeGraph t).induce (G.neighborFinset w : Set V)) :=
    (free_congr_right hiso).mpr
      (free_pathGraph_four_induce_neighborSet_codegreeGraph hfree ht w)
  have hdeg := two_mul_card_edgeFinset_le_of_free_pathGraph (by omega : 2 ≤ 4) hfree_p4
  have hcard : Fintype.card (G.neighborFinset w : Set V) = G.degree w :=
    (Fintype.card_coe (G.neighborFinset w)).trans (G.card_neighborFinset_eq_degree w)
  rw [hcard] at hdeg
  omega

/-- Double-counting bound on the sum of codegrees over edges of `G.codegreeGraph t` (`8 ≤ t`)
in a finite `cycleGraph 8`-free host `G`: the ordered sum is at most `4 * #G.edgeFinset`. -/
theorem sum_codegree_codegreeGraph_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : (cycleGraph 8).Free G)
    {t : ℕ} (ht : 8 ≤ t) :
    ∑ u : V, ∑ v ∈ Finset.univ.erase u,
      (if (G.codegreeGraph t).Adj u v then #(G.neighborFinset u ∩ G.neighborFinset v) else 0) ≤
        4 * #G.edgeFinset := by
  have hterm : ∀ u v : V,
      (if (G.codegreeGraph t).Adj u v then #(G.neighborFinset u ∩ G.neighborFinset v) else 0) =
        ∑ w : V, if (G.codegreeGraph t).Adj u v ∧ w ∈ G.neighborFinset u ∩ G.neighborFinset v
          then 1 else 0 := by
    intro u v
    by_cases hadj : (G.codegreeGraph t).Adj u v
    · simp only [hadj, ↓reduceIte, true_and]
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    · simp only [hadj, ↓reduceIte, false_and, Finset.sum_const_zero]
  simp_rw [hterm]
  simp_rw [Finset.sum_comm (s := Finset.univ.erase _) (t := Finset.univ)]
  rw [Finset.sum_comm]
  have hslice : ∀ w : V,
      ∑ u : V, ∑ v ∈ Finset.univ.erase u,
        (if (G.codegreeGraph t).Adj u v ∧ w ∈ G.neighborFinset u ∩ G.neighborFinset v
          then 1 else 0) =
        2 * #((G.codegreeGraph t).induce (G.neighborFinset w : Set V)).edgeFinset := by
    intro w
    have herase : ∀ u : V,
        ∑ v ∈ Finset.univ.erase u,
          (if (G.codegreeGraph t).Adj u v ∧ w ∈ G.neighborFinset u ∩ G.neighborFinset v
            then 1 else 0) =
          ∑ v : V,
            (if (G.codegreeGraph t).Adj u v ∧ w ∈ G.neighborFinset u ∩ G.neighborFinset v
              then 1 else 0) := by
      intro u
      rw [← Finset.sum_erase_add (a := u) (h := Finset.mem_univ u)]
      simp
    simp_rw [herase]
    let Hw := (G.codegreeGraph t).induce (G.neighborFinset w : Set V)
    have hdeg_sum : ∑ u' : ↥(G.neighborFinset w : Set V), Hw.degree u' =
        2 * #Hw.edgeFinset := Hw.sum_degrees_eq_twice_card_edges
    rw [← hdeg_sum]
    have hsplit : ∀ u : V,
        (∑ v : V,
          if (G.codegreeGraph t).Adj u v ∧ w ∈ G.neighborFinset u ∩ G.neighborFinset v
            then 1 else 0) =
          if u ∈ G.neighborFinset w then
            ∑ v ∈ G.neighborFinset w, if (G.codegreeGraph t).Adj u v then 1 else 0
          else 0 := by
      intro u
      by_cases hu : u ∈ G.neighborFinset w
      · simp only [hu, ↓reduceIte]
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        congr 1
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
          G.mem_neighborFinset] at hu ⊢
        exact ⟨fun ⟨hadj, _, hv⟩ ↦ ⟨hv.symm, hadj⟩,
          fun ⟨hv, hadj⟩ ↦ ⟨hadj, hu.symm, hv.symm⟩⟩
      · simp only [hu, ↓reduceIte]
        refine Finset.sum_eq_zero fun v _ ↦ ite_eq_right_iff.mpr fun ⟨_, hmem⟩ ↦ ?_
        rw [Finset.mem_inter, G.mem_neighborFinset, G.mem_neighborFinset] at hmem
        exact False.elim (hu ((G.mem_neighborFinset w u).mpr hmem.1.symm))
    simp_rw [hsplit]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [← Finset.sum_coe_sort (G.neighborFinset w)]
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    rw [← Finset.sum_coe_sort (G.neighborFinset w), ← Hw.card_neighborFinset_eq_degree,
      ← Finset.card_filter]
    congr 1
    ext i
    simp [Hw, mem_neighborFinset]
  simp_rw [hslice]
  calc ∑ w : V, 2 * #((G.codegreeGraph t).induce (G.neighborFinset w : Set V)).edgeFinset
      ≤ ∑ w : V, 2 * G.degree w :=
        Finset.sum_le_sum fun w _ ↦
          Nat.mul_le_mul_left 2 (card_edgeFinset_induce_neighborSet_codegreeGraph_le G hfree ht w)
    _ = 2 * ∑ w : V, G.degree w := (Finset.mul_sum _ _ _).symm
    _ = 2 * (2 * #G.edgeFinset) := by rw [G.sum_degrees_eq_twice_card_edges]
    _ = 4 * #G.edgeFinset := by omega

/-- **Linear codegree budget**: in any finite `cycleGraph 8`-free simple graph `G`, for `8 ≤ t`,
`t * #(G.codegreeGraph t).edgeFinset ≤ 2 * #G.edgeFinset`. -/
theorem mul_card_edgeFinset_codegreeGraph_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : (cycleGraph 8).Free G)
    {t : ℕ} (ht : 8 ≤ t) :
    t * #(G.codegreeGraph t).edgeFinset ≤ 2 * #G.edgeFinset := by
  have hle : ∑ u : V, ∑ v ∈ Finset.univ.erase u,
      (if (G.codegreeGraph t).Adj u v then t else 0) ≤
      ∑ u : V, ∑ v ∈ Finset.univ.erase u,
        (if (G.codegreeGraph t).Adj u v then
          #(G.neighborFinset u ∩ G.neighborFinset v) else 0) := by
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
    split_ifs with hadj
    · rw [← ncard_commonNeighbors_eq_card_neighborFinset_inter]
      exact (codegreeGraph_adj.mp hadj).2
    · exact le_rfl
  have heq : ∑ u : V, ∑ v ∈ Finset.univ.erase u,
      (if (G.codegreeGraph t).Adj u v then t else 0) =
      2 * (t * #(G.codegreeGraph t).edgeFinset) := by
    have hrow : ∀ u : V,
        ∑ v ∈ Finset.univ.erase u, (if (G.codegreeGraph t).Adj u v then t else 0) =
          (G.codegreeGraph t).degree u * t := by
      intro u
      have her : ∑ v ∈ Finset.univ.erase u, (if (G.codegreeGraph t).Adj u v then t else 0) =
          ∑ v : V, (if (G.codegreeGraph t).Adj u v then t else 0) := by
        rw [← Finset.sum_erase_add (a := u) (h := Finset.mem_univ u)]
        simp
      rw [her, ← (G.codegreeGraph t).card_neighborFinset_eq_degree]
      have hflt : ((G.codegreeGraph t).neighborFinset u) =
          Finset.univ.filter fun v ↦ (G.codegreeGraph t).Adj u v := by
        ext v; simp [mem_neighborFinset]
      rw [hflt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    simp_rw [hrow]
    rw [← Finset.sum_mul, (G.codegreeGraph t).sum_degrees_eq_twice_card_edges]
    ring
  have hsum := hle.trans (sum_codegree_codegreeGraph_le G hfree ht)
  omega

/-- Reiman upper bound on the edge count of `G.codegreeGraph t` for `8 ≤ t` in a nonempty finite
`cycleGraph 8`-free host `G`. -/
theorem card_edgeFinset_codegreeGraph_le_reiman {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V)
    (hfree : (cycleGraph 8).Free G) {t : ℕ} (ht : 8 ≤ t) :
    (#(G.codegreeGraph t).edgeFinset : ℝ) ≤
      (Fintype.card V : ℝ) / 4 * (1 + Real.sqrt (4 * (Fintype.card V : ℝ) - 3)) :=
  card_edgeFinset_le_reiman_of_free_cycleGraph_four hn (free_cycleGraph_four_codegreeGraph hfree ht)

end LinearBudget

/-! ### 4. Concrete Witnesses -/

section Witnesses

private lemma free_cycleGraph_eight_of_card_lt {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V < 8) : (cycleGraph 8).Free G := by
  rintro ⟨f⟩
  have hle := Fintype.card_le_of_embedding f.toEmbedding
  simp only [Fintype.card_fin] at hle
  omega

private lemma ncard_commonNeighbors_k33 (u v : Fin 3 ⊕ Fin 3) :
    ((completeBipartiteGraph (Fin 3) (Fin 3)).commonNeighbors u v).ncard =
      if u.isLeft = v.isLeft then 3 else 0 := by
  rcases u with a | a <;> rcases v with b | b
  · have h : (completeBipartiteGraph (Fin 3) (Fin 3)).commonNeighbors (.inl a) (.inl b) =
        Set.range Sum.inr := by
      ext w; rcases w with c | c <;> simp [mem_commonNeighbors]
    rw [h, ← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    simp
  · have h : (completeBipartiteGraph (Fin 3) (Fin 3)).commonNeighbors (.inl a) (.inr b) = ∅ := by
      ext w; rcases w with c | c <;> simp [mem_commonNeighbors]
    simp [h]
  · have h : (completeBipartiteGraph (Fin 3) (Fin 3)).commonNeighbors (.inr a) (.inl b) = ∅ := by
      ext w; rcases w with c | c <;> simp [mem_commonNeighbors]
    simp [h]
  · have h : (completeBipartiteGraph (Fin 3) (Fin 3)).commonNeighbors (.inr a) (.inr b) =
        Set.range Sum.inl := by
      ext w; rcases w with c | c <;> simp [mem_commonNeighbors]
    rw [h, ← Set.image_univ, Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    simp

/-- Concrete witness on `K_{3,3}` (`completeBipartiteGraph (Fin 3) (Fin 3)`): `K_{3,3}` is
`C_8`-free, its codegree graph at threshold `t = 3` is nontrivial (joining distinct vertices iff
they lie in the same part), and its codegree graph at threshold `t = 4` is `⊥`. -/
theorem codegreeGraph_completeBipartiteGraph_three :
    (cycleGraph 8).Free (completeBipartiteGraph (Fin 3) (Fin 3)) ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).codegreeGraph 3 ≠ ⊥ ∧
      (∀ u v : Fin 3 ⊕ Fin 3,
        ((completeBipartiteGraph (Fin 3) (Fin 3)).codegreeGraph 3).Adj u v ↔
          u ≠ v ∧ u.isLeft = v.isLeft) ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).codegreeGraph 4 = ⊥ := by
  refine ⟨free_cycleGraph_eight_of_card_lt _ (by simp), ?_, ?_, ?_⟩
  · intro hbot
    have hadj :
        ((completeBipartiteGraph (Fin 3) (Fin 3)).codegreeGraph 3).Adj (.inl 0) (.inl 1) := by
      simp [codegreeGraph_adj, ncard_commonNeighbors_k33]
    rw [hbot] at hadj
    exact hadj
  · intro u v
    simp only [codegreeGraph_adj, ncard_commonNeighbors_k33]
    split_ifs <;> simp_all
  · ext u v
    simp only [codegreeGraph_adj, ncard_commonNeighbors_k33, bot_adj, iff_false, not_and]
    intro _
    split_ifs <;> omega

/-- Concrete threshold-sharpness witness on `Fin 4`: `⊤ : SimpleGraph (Fin 4)` is
`cycleGraph 8`-free, yet `(⊤ : SimpleGraph (Fin 4)).codegreeGraph 2` contains `cycleGraph 4`,
showing that `8 ≤ t` cannot be lowered to `t = 2`. -/
theorem not_free_cycleGraph_four_codegreeGraph_top_fin_four :
    (cycleGraph 8).Free (⊤ : SimpleGraph (Fin 4)) ∧
      ¬ (cycleGraph 4).Free ((⊤ : SimpleGraph (Fin 4)).codegreeGraph 2) := by
  refine ⟨free_cycleGraph_eight_of_card_lt _ (by simp), ?_⟩
  have htop : (⊤ : SimpleGraph (Fin 4)).codegreeGraph 2 = ⊤ := by
    ext u v
    simp only [codegreeGraph_adj, ncard_commonNeighbors_eq_card_neighborFinset_inter, top_adj]
    revert u v
    decide
  rw [htop]
  exact fun hfree ↦ hfree (IsContained.of_le le_top)

end Witnesses

end SimpleGraph
