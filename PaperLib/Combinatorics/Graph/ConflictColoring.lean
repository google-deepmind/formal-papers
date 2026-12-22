/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.Degree
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import TauCeti.Combinatorics.Graph.Orientation.Subgraph

import PaperLib.Combinatorics.Graph.Bipartite
import PaperLib.Probability.Combinatorics.LovaszLocalLemma
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Uniform
import TauCeti.Combinatorics.Graph.Matching.Regular

/-! # Short-Cycle Exclusion, Adaptable & Conflict Coloring, and Regular Girth-5 Lower Bounds
Develops short-cycle exclusion (`Graph.NoCycleOfLengthThreeOrFour`), maximum degree
(`Graph.maxDegree`), adaptable coloring and choosability (`Graph.IsProperAdaptable`,
`Graph.adaptableChoosability`, `Graph.adaptableChromaticNumber`), conflict coloring and conflict
degree (`Graph.Orientation.IsProperConflict`, `Graph.conflictChoosability`,
`Graph.Orientation.pairConflictDegree`, `Graph.Orientation.conflictDegree`), deduplication bridges,
Reed's local lemma, regular girth-$\ge 5$ simple graphs over $\mathbb{F}_p$, and the DEKO counting
lower bound on conflict choosability.

## Main declarations

* `Graph.NoCycleOfLengthThreeOrFour`, `Graph.maxDegree`, `Graph.degree_le_maxDegree`,
  `Graph.maxDegree_le_iff`, `Graph.maxDegree_mono`, `Graph.maxDegree_ofSimpleGraph`,
  `Graph.maxDegree_banana`: short-cycle exclusion and maximum degree.
* `Graph.IsProperAdaptable`, `Graph.IsAdaptableListColoring`, `Graph.IsAdaptableListColorable`,
  `Graph.adaptableChoosability`, `Graph.IsAdaptableColorable`, `Graph.adaptableChromaticNumber`,
  `Graph.isAdaptableListColorable_of_maxDegree_lt`: adaptable coloring and greedy bound.
* `Graph.Orientation.IsProperConflict`, `Graph.Orientation.IsConflictListColoring`,
  `Graph.Orientation.IsConflictListColorable`, `Graph.IsConflictListColorable`,
  `Graph.conflictChoosability`, `Graph.Orientation.pairConflictDegree`,
  `Graph.Orientation.conflictDegree`, `Graph.exists_restrict_conflict_of_adaptable`,
  `Graph.Orientation.exists_restrict_dedup`: conflict coloring, conflict degree, and deduplication.
* `Graph.Orientation.exists_isConflictListColoring_of_pair_le_div_eight`: Reed's local lemma.
* `SimpleGraph.exists_isRegularOfDegree_noCycleOfLengthThreeOrFour`,
  `Graph.Orientation.exists_not_isConflictListColoring_of_isRegularOfDegree`,
  `Graph.natFloor_sqrt_add_one_le_conflictChoosability`,
  `Graph.sqrt_div_log_lt_of_isConflictListColorable`: girth-5 regular graphs and DEKO lower bound.
* `Graph.banana_noCycle_maxDegree_adaptable_vs_conflict`,
  `Graph.cycleGraph_five_noCycleOfLengthThreeOrFour`,
  `Graph.Orientation.reed_lemma_positive_witness`,
  `Graph.Orientation.exists_not_isConflictListColoring_bouquet_counterexample`,
  `Graph.Orientation.exists_not_isConflictListColoring_zero_list_counterexample`: witnesses.
## References
- Jurgen Aliaj, Michael Molloy, *Adaptable and conflict colouring multigraphs with
  no cycles of length three or four*, arXiv:2107.04253 (2021) (CC BY 4.0). -/

@[expose] public section

open Set Finset
open scoped Graph Sym2 ENNReal

namespace Graph

/-! ### 1. Short-Cycle Exclusion and Maximum Degree -/

section ShortCyclesAndMaxDegree

variable {α β : Type*} {G H : Graph α β}

/-- A multigraph `G` has no `3`- or `4`-cycles (permitting `2`-cycles from parallel edges). -/
def NoCycleOfLengthThreeOrFour (G : Graph α β) : Prop :=
  ∀ ⦃u : α⦄ (p : G.Walk u u), p.IsCycle → p.length ≠ 3 ∧ p.length ≠ 4

lemma noCycleOfLengthThreeOrFour_def (G : Graph α β) : G.NoCycleOfLengthThreeOrFour =
    ∀ ⦃u : α⦄ (p : G.Walk u u), p.IsCycle → p.length ≠ 3 ∧ p.length ≠ 4 := rfl

@[simp, grind =] theorem noCycleOfLengthThreeOrFour_iff {G : Graph α β} :
    G.NoCycleOfLengthThreeOrFour ↔
      ∀ ⦃u : α⦄ (p : G.Walk u u), p.IsCycle → p.length ≠ 3 ∧ p.length ≠ 4 := .rfl

/-- Having no `3`- or `4`-cycles is downward closed under subgraph inclusion. -/
theorem NoCycleOfLengthThreeOrFour.anti (hHG : H ≤ G) (hG : G.NoCycleOfLengthThreeOrFour) :
    H.NoCycleOfLengthThreeOrFour :=
  fun _ p hp ↦ by simpa using hG (p.mapLe hHG) (hp.mapLe hHG)

/-- In a loopless multigraph with no `3`-cycles, no two neighbors of a vertex are adjacent. -/
theorem NoCycleOfLengthThreeOrFour.not_adj_of_adj [G.Loopless]
    (hG : G.NoCycleOfLengthThreeOrFour) {v x y : α}
    (hvx : G.Adj v x) (hvy : G.Adj v y) : ¬ G.Adj x y := by
  intro hxy; obtain ⟨e₁, he₁⟩ := hvx; obtain ⟨e₂, he₂⟩ := hxy; obtain ⟨e₃, he₃⟩ := hvy.symm
  have he₁₂ : e₁ ≠ e₂ := fun h ↦ he₃.ne.symm (he₁.symm.right_unique (h ▸ he₂))
  have he₁₃ : e₁ ≠ e₃ := fun h ↦ he₂.ne (he₁.right_unique (h ▸ he₃.symm))
  let p : G.Walk v v := .cons e₁ he₁ (.cons e₂ he₂ (.cons e₃ he₃ .nil))
  have hp : p.IsCycle := (Walk.cons_isCycle_iff _ _ _).mpr
    ⟨by simp [Walk.isPath_def, he₂.ne, he₃.ne, he₁.ne.symm], by simp [he₁₂, he₁₃]⟩
  exact (hG p hp).1 (by simp [p])

/-- In a loopless multigraph with no `4`-cycles, distinct vertices have at most one common
neighbor. -/
theorem NoCycleOfLengthThreeOrFour.eq_of_adj_of_adj [G.Loopless]
    (hG : G.NoCycleOfLengthThreeOrFour) {u v x y : α} (huv : u ≠ v)
    (hux : G.Adj u x) (hvx : G.Adj v x) (huy : G.Adj u y) (hvy : G.Adj v y) : x = y := by
  by_contra hxy; obtain ⟨e₁, he₁⟩ := hux; obtain ⟨e₂, he₂⟩ := hvx.symm
  obtain ⟨e₃, he₃⟩ := hvy; obtain ⟨e₄, he₄⟩ := huy.symm
  have he_ne {a b c d : α} {e f : β} (he : G.IsLink e a b) (hf : G.IsLink f c d)
      (h1 : a ≠ c ∧ a ≠ d) : e ≠ f := fun h ↦ by
    subst h; rcases he.left_eq_or_eq hf with rfl | rfl <;> [exact h1.1 rfl; exact h1.2 rfl]
  let p : G.Walk u u := .cons e₁ he₁ (.cons e₂ he₂ (.cons e₃ he₃ (.cons e₄ he₄ .nil)))
  have hp : p.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨by simp [Walk.isPath_def, he₂.ne, hxy, he₁.ne.symm, he₃.ne, huv.symm, he₄.ne], ?_⟩
    simp [he_ne he₁ he₂ ⟨he₁.ne, huv⟩, he_ne he₁ he₃ ⟨huv, he₄.ne.symm⟩,
      he_ne he₁.symm he₄ ⟨hxy, he₁.ne.symm⟩]
  exact (hG p hp).2 (by simp [p])

/-- Characterization of `NoCycleOfLengthThreeOrFour` on loopless multigraphs via triangle-freeness
and `C_4`-freeness. -/
theorem noCycleOfLengthThreeOrFour_iff_of_loopless [G.Loopless] :
    G.NoCycleOfLengthThreeOrFour ↔
      (∀ v x y : α, G.Adj v x → G.Adj v y → ¬ G.Adj x y) ∧
      (∀ u v x y : α, u ≠ v → G.Adj u x → G.Adj v x → G.Adj u y → G.Adj v y → x = y) := by
  refine ⟨fun hG ↦ ⟨fun v x y hvx hvy ↦ hG.not_adj_of_adj hvx hvy,
    fun u v x y huv hux hvx huy hvy ↦ hG.eq_of_adj_of_adj huv hux hvx huy hvy⟩,
    fun ⟨htri, hc4⟩ u p hp ↦ ⟨fun h3 ↦ ?_, fun h4 ↦ ?_⟩⟩
  · rcases p with _ | ⟨_, h₁, _ | ⟨_, h₂, _ | ⟨_, h₃, _ | ⟨_, _, _⟩⟩⟩⟩ <;> simp at h3
    exact htri _ _ _ h₁.adj h₃.symm.adj h₂.adj
  · rcases p with _ | ⟨_, h₁, _ | ⟨_, h₂, _ | ⟨_, h₃, _ | ⟨_, h₄, _ | ⟨_, _, _⟩⟩⟩⟩⟩ <;>
      simp at h4
    have hnodup := hp.support_tail_nodup
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
      List.mem_cons, List.mem_nil_iff, or_false, not_or, List.nodup_nil, and_true] at hnodup
    exact hnodup.1.2.1
      (hc4 _ _ _ _ (Ne.symm hnodup.2.1.2) h₁.adj h₂.symm.adj h₄.symm.adj h₃.adj)

/-- On `Graph.ofSimpleGraph H`, having no `3`- or `4`-cycles is equivalent to
`(5 : ℕ∞) ≤ H.egirth`. -/
theorem noCycleOfLengthThreeOrFour_ofSimpleGraph_iff (H : SimpleGraph α) :
    (Graph.ofSimpleGraph H).NoCycleOfLengthThreeOrFour ↔ (5 : ℕ∞) ≤ H.egirth := by
  rw [noCycleOfLengthThreeOrFour_iff, SimpleGraph.le_egirth]
  refine ⟨fun h a w hw ↦ ?_, fun h u p hp ↦ ?_⟩
  · have hlen := h w.toGraph (w.isCycle_toGraph_iff.mpr hw)
    have h3 : 3 ≤ w.length := hw.three_le_length
    exact_mod_cast (show 5 ≤ w.length by simp at hlen; omega)
  · have h5 : 5 ≤ p.length := by
      simpa using h u p.toSimpleGraph (p.isCycle_toSimpleGraph_iff.mpr hp)
    omega

/-- Any two-vertex banana multigraph `Graph.banana u v E` has no cycles of length `3` or `4`. -/
theorem noCycleOfLengthThreeOrFour_banana (u v : α) (E : Set β) :
    (Graph.banana u v E).NoCycleOfLengthThreeOrFour := by
  intro w p hp
  have hsub : ∀ a ∈ p.support.tail, a = u ∨ a = v := fun a ha ↦ by
    have hpos : 0 < p.length :=
      Nat.pos_of_ne_zero fun h0 ↦ hp.ne_nil (Walk.length_eq_zero_iff.mp h0).eq_nil
    simpa using p.support_subset_vertexSet_of_pos hpos a (p.mem_support_iff.mpr (.inr ha))
  have hnodup := hp.support_tail_nodup
  have hlen : p.support.tail.length = p.length := by simp [List.length_tail, p.length_support]
  rcases htail : p.support.tail with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;>
    try (simp [← hlen, htail]; done)
  rw [htail] at hnodup; have ha := hsub a (by simp [htail]); have hb := hsub b (by simp [htail])
  have hc := hsub c (by simp [htail])
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnodup
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> tauto

/-- The maximum degree `sSup (G.degree '' V(G))` of a multigraph `G : Graph α β`. -/
noncomputable def maxDegree (G : Graph α β) : ℕ := sSup (G.degree '' V(G))

lemma maxDegree_def (G : Graph α β) : G.maxDegree = sSup (G.degree '' V(G)) := rfl

/-- On a multigraph with finitely many actual vertices, `G.degree x ≤ G.maxDegree`. -/
theorem degree_le_maxDegree (G : Graph α β) [Finite V(G)] (x : α) : G.degree x ≤ G.maxDegree := by
  by_cases hx : x ∈ V(G)
  · exact le_csSup ((Set.toFinite V(G)).image G.degree).bddAbove ⟨x, hx, rfl⟩
  · rw [G.degree_eq_zero_of_notMem hx]; exact Nat.zero_le _

/-- On a multigraph with finitely many actual vertices, `G.maxDegree ≤ k` iff all degrees are
`≤ k`. -/
theorem maxDegree_le_iff [Finite V(G)] {k : ℕ} :
    G.maxDegree ≤ k ↔ ∀ x ∈ V(G), G.degree x ≤ k := by
  rw [maxDegree_def]
  refine ⟨fun h x hx ↦ (G.degree_le_maxDegree x).trans h, fun h ↦ ?_⟩
  rcases V(G).eq_empty_or_nonempty with hV | hV
  · simp [hV]
  · exact csSup_le (hV.image G.degree) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

/-- Maximum degree is monotone under subgraph inclusion on finite multigraphs. -/
theorem maxDegree_mono [Finite V(G)] [Finite E(G)] (hHG : H ≤ G) :
    H.maxDegree ≤ G.maxDegree := by
  have hfinV : Finite V(H) := Set.Finite.to_subtype ((Set.toFinite V(G)).subset hHG.vertexSet_mono)
  rw [maxDegree_le_iff]; intro x hx; refine .trans ?_ (G.degree_le_maxDegree x)
  have hfinG : (G.incidenceSet x).Finite := G.finite_incidenceSet x
  rw [H.degree_eq_ncard_add_ncard (hfinG.subset fun e he ↦ he.mono hHG),
    G.degree_eq_ncard_add_ncard hfinG]
  exact add_le_add (Set.ncard_le_ncard (fun e he ↦ he.mono hHG) hfinG)
    (Set.ncard_le_ncard (fun e he ↦ he.mono hHG) (hfinG.subset (G.loopSet_subset_incidenceSet x)))

/-- On `Graph.ofSimpleGraph H` for a finite simple graph `H`, `maxDegree` agrees with
`SimpleGraph.maxDegree`. -/
theorem maxDegree_ofSimpleGraph (H : SimpleGraph α) [Fintype α] [DecidableRel H.Adj] :
    (Graph.ofSimpleGraph H).maxDegree = H.maxDegree :=
  le_antisymm
    (maxDegree_le_iff.mpr fun x _ ↦ by rw [degree_ofSimpleGraph]; exact H.degree_le_maxDegree x)
    (H.maxDegree_le_of_forall_degree_le _ fun x ↦ by
      rw [← degree_ofSimpleGraph]; exact (Graph.ofSimpleGraph H).degree_le_maxDegree x)

/-- On `Graph.banana u v E` with `u ≠ v` and finite `E`, `maxDegree` equals `E.ncard`. -/
theorem maxDegree_banana {u v : α} {E : Set β} (huv : u ≠ v) (hE : E.Finite) :
    (Graph.banana u v E).maxDegree = E.ncard := by
  have hfinV : Finite V(Graph.banana u v E) :=
    Set.Finite.to_subtype ((Set.finite_singleton v).insert u)
  refine le_antisymm (maxDegree_le_iff.mpr fun x hx ↦ ?_) ?_
  · simp only [vertexSet_banana, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> [rw [degree_banana_left huv hE]; rw [degree_banana_right huv hE]]
  · rw [← degree_banana_left (u := u) (w := v) (F := E) huv hE]
    exact (Graph.banana u v E).degree_le_maxDegree u

end ShortCyclesAndMaxDegree

/-! ### 2. Adaptable Coloring and Adaptable Choosability -/

section AdaptableColoring

variable {α β : Type*} {G : Graph α β}

private lemma card_filter_inc_eq_degree [G.Loopless] [Fintype E(G)] (w : α)
    [DecidablePred fun e : E(G) ↦ G.Inc e.val w] :
    (Finset.univ.filter fun e : E(G) ↦ G.Inc e.val w).card = G.degree w := by
  have heq : (↑(Finset.univ.filter fun e : E(G) ↦ G.Inc e.val w) : Set E(G)) =
      {e : E(G) | e.val ∈ G.incidenceSet w} := by ext e; simp
  rw [← Set.ncard_coe_finset, heq, G.degree_eq_incidenceCount, G.incidenceCount_def]
  rw [Set.ncard_subtype, Set.ofPred_mem_eq,
    Set.inter_eq_left.mpr (G.incidenceSet_subset_edgeSet w)]

private lemma exists_coloring_avoid_inc [G.Loopless] [Finite V(G)] [Finite E(G)]
    {k : ℕ} (hk : G.maxDegree < k) (L : V(G) → Finset ℕ) (hL : ∀ v, #(L v) = k)
    (badColor : V(G) → E(G) → ℕ) :
    ∃ σ : V(G) → ℕ, (∀ v, σ v ∈ L v) ∧
      ∀ v : V(G), ∀ e : E(G), G.Inc e.val v.val → σ v ≠ badColor v e := by
  classical
  have := Fintype.ofFinite E(G)
  have hpt : ∀ v : V(G), ∃ c ∈ L v, ∀ e : E(G), G.Inc e.val v.val → c ≠ badColor v e := by
    intro v; let incEdges : Finset E(G) := Finset.univ.filter fun e : E(G) ↦ G.Inc e.val v.val
    have hbad_lt : (incEdges.image (badColor v)).card < (L v).card := calc
      (incEdges.image (badColor v)).card ≤ incEdges.card := Finset.card_image_le
      _ = G.degree v.val := card_filter_inc_eq_degree (G := G) v.val
      _ ≤ G.maxDegree := G.degree_le_maxDegree v.val
      _ < k := hk
      _ = (L v).card := (hL v).symm
    obtain ⟨c, hc⟩ := Finset.sdiff_nonempty.mpr fun hsub ↦
      hbad_lt.not_ge (Finset.card_le_card hsub)
    rw [Finset.mem_sdiff] at hc
    exact ⟨c, hc.1, fun e he hceq ↦ hc.2 (hceq ▸ Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩))⟩
  choose σ hσL hσav using hpt; exact ⟨σ, hσL, hσav⟩

/-- A vertex coloring `σ : V(G) → ℕ` is proper adaptable for `τ : E(G) → ℕ` if no edge `e`
linking `u` and `v` has `σ u = τ e` and `σ v = τ e`. -/
def IsProperAdaptable (G : Graph α β) (τ : E(G) → ℕ) (σ : V(G) → ℕ) : Prop :=
  ∀ e : E(G), ∀ u v : V(G), G.IsLink e.val u.val v.val → ¬ (σ u = τ e ∧ σ v = τ e)

lemma isProperAdaptable_def (G : Graph α β) (τ : E(G) → ℕ) (σ : V(G) → ℕ) :
    G.IsProperAdaptable τ σ =
      ∀ e : E(G), ∀ u v : V(G), G.IsLink e.val u.val v.val → ¬ (σ u = τ e ∧ σ v = τ e) := rfl

@[simp, grind =] theorem isProperAdaptable_iff {G : Graph α β} {τ : E(G) → ℕ} {σ : V(G) → ℕ} :
    G.IsProperAdaptable τ σ ↔
      ∀ e : E(G), ∀ u v : V(G), G.IsLink e.val u.val v.val → ¬ (σ u = τ e ∧ σ v = τ e) := .rfl

/-- A vertex coloring `σ` is a proper adaptable `L`-list coloring for `(G, τ)`. -/
def IsAdaptableListColoring (G : Graph α β) (τ : E(G) → ℕ)
    (L : V(G) → Finset ℕ) (σ : V(G) → ℕ) : Prop :=
  (∀ v : V(G), σ v ∈ L v) ∧ G.IsProperAdaptable τ σ

lemma isAdaptableListColoring_def (G : Graph α β) (τ : E(G) → ℕ)
    (L : V(G) → Finset ℕ) (σ : V(G) → ℕ) :
    G.IsAdaptableListColoring τ L σ = ((∀ v : V(G), σ v ∈ L v) ∧ G.IsProperAdaptable τ σ) := rfl

@[simp, grind =] theorem isAdaptableListColoring_iff {G : Graph α β} {τ : E(G) → ℕ}
    {L : V(G) → Finset ℕ} {σ : V(G) → ℕ} :
    G.IsAdaptableListColoring τ L σ ↔ (∀ v : V(G), σ v ∈ L v) ∧ G.IsProperAdaptable τ σ := .rfl

/-- A multigraph `G` is `k`-adaptable list colorable if every labeling `τ` and lists of size `k`
permit a proper adaptable list coloring. -/
def IsAdaptableListColorable (G : Graph α β) (k : ℕ) : Prop :=
  ∀ (τ : E(G) → ℕ) (L : V(G) → Finset ℕ),
    (∀ v, #(L v) = k) → ∃ σ : V(G) → ℕ, G.IsAdaptableListColoring τ L σ

lemma isAdaptableListColorable_def (G : Graph α β) (k : ℕ) : G.IsAdaptableListColorable k =
    ∀ (τ : E(G) → ℕ) (L : V(G) → Finset ℕ),
      (∀ v, #(L v) = k) → ∃ σ : V(G) → ℕ, G.IsAdaptableListColoring τ L σ := rfl

@[simp, grind =] theorem isAdaptableListColorable_iff {G : Graph α β} {k : ℕ} :
    G.IsAdaptableListColorable k ↔ ∀ (τ : E(G) → ℕ) (L : V(G) → Finset ℕ),
      (∀ v, #(L v) = k) → ∃ σ : V(G) → ℕ, G.IsAdaptableListColoring τ L σ := .rfl

/-- `G.IsAdaptableListColorable k` is equivalent to allowing lists of size at least `k`. -/
theorem isAdaptableListColorable_iff_ge {G : Graph α β} {k : ℕ} :
    G.IsAdaptableListColorable k ↔ ∀ (τ : E(G) → ℕ) (L : V(G) → Finset ℕ),
      (∀ v, k ≤ #(L v)) → ∃ σ : V(G) → ℕ, G.IsAdaptableListColoring τ L σ := by
  refine ⟨fun h τ L hL ↦ ?_, fun h τ L hL ↦ h τ L fun v ↦ (hL v).ge⟩
  choose L' hL'sub hL'card using fun v ↦ Finset.exists_subset_card_eq (hL v)
  obtain ⟨σ, hσL, hσprop⟩ := h τ L' hL'card; exact ⟨σ, fun v ↦ hL'sub v (hσL v), hσprop⟩

/-- Adaptable list colorability is upward closed in the list size `k`. -/
theorem IsAdaptableListColorable.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : G.IsAdaptableListColorable k₁) : G.IsAdaptableListColorable k₂ :=
  isAdaptableListColorable_iff_ge.mpr fun τ L hL ↦
    isAdaptableListColorable_iff_ge.mp h τ L fun v ↦ hk.trans (hL v)

/-- The adaptable choosability `ch_a(G)` in `ℕ∞`. -/
noncomputable def adaptableChoosability (G : Graph α β) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : G.IsAdaptableListColorable k), (k : ℕ∞)

lemma adaptableChoosability_def (G : Graph α β) :
    G.adaptableChoosability = ⨅ (k : ℕ) (_ : G.IsAdaptableListColorable k), (k : ℕ∞) := rfl

/-- If `G` is `k`-adaptable list colorable, then `G.adaptableChoosability ≤ k`. -/
theorem adaptableChoosability_le_of_isAdaptableListColorable {k : ℕ}
    (h : G.IsAdaptableListColorable k) : G.adaptableChoosability ≤ k := iInf₂_le k h

/-- A multigraph `G` is `k`-adaptable colorable if every edge labeling admits a proper adaptable
coloring using colors in `Finset.range k`. -/
def IsAdaptableColorable (G : Graph α β) (k : ℕ) : Prop :=
  ∀ τ : E(G) → ℕ, ∃ σ : V(G) → ℕ, G.IsAdaptableListColoring τ (fun _ ↦ Finset.range k) σ

lemma isAdaptableColorable_def (G : Graph α β) (k : ℕ) : G.IsAdaptableColorable k =
    ∀ τ : E(G) → ℕ, ∃ σ : V(G) → ℕ, G.IsAdaptableListColoring τ (fun _ ↦ Finset.range k) σ := rfl

@[simp, grind =] theorem isAdaptableColorable_iff {G : Graph α β} {k : ℕ} :
    G.IsAdaptableColorable k ↔ ∀ τ : E(G) → ℕ,
      ∃ σ : V(G) → ℕ, G.IsAdaptableListColoring τ (fun _ ↦ Finset.range k) σ := .rfl

/-- Every `k`-adaptable list colorable multigraph is `k`-adaptable colorable. -/
theorem IsAdaptableListColorable.isAdaptableColorable {k : ℕ}
    (h : G.IsAdaptableListColorable k) : G.IsAdaptableColorable k :=
  fun τ ↦ h τ (fun _ ↦ Finset.range k) fun _ ↦ Finset.card_range k

/-- Adaptable colorability is upward closed in the number of colors `k`. -/
theorem IsAdaptableColorable.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : G.IsAdaptableColorable k₁) :
    G.IsAdaptableColorable k₂ := fun τ ↦
  let ⟨σ, hσL, hσp⟩ := h τ
  ⟨σ, fun v ↦ Finset.mem_range.mpr ((Finset.mem_range.mp (hσL v)).trans_le hk), hσp⟩

/-- The adaptable chromatic number `χ_a(G)` in `ℕ∞`. -/
noncomputable def adaptableChromaticNumber (G : Graph α β) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : G.IsAdaptableColorable k), (k : ℕ∞)

lemma adaptableChromaticNumber_def (G : Graph α β) :
    G.adaptableChromaticNumber = ⨅ (k : ℕ) (_ : G.IsAdaptableColorable k), (k : ℕ∞) := rfl

/-- If `G` is `k`-adaptable colorable, then `G.adaptableChromaticNumber ≤ k`. -/
theorem adaptableChromaticNumber_le_of_isAdaptableColorable {k : ℕ}
    (h : G.IsAdaptableColorable k) : G.adaptableChromaticNumber ≤ k := iInf₂_le k h

/-- The adaptable chromatic number never exceeds the adaptable choosability. -/
theorem adaptableChromaticNumber_le_adaptableChoosability (G : Graph α β) :
    G.adaptableChromaticNumber ≤ G.adaptableChoosability :=
  le_iInf₂ fun k hk ↦ iInf₂_le k hk.isAdaptableColorable

/-- Greedy adaptable list coloring: if `G` is a finite loopless multigraph with `G.maxDegree < k`,
then `G` is `k`-adaptable list colorable. -/
theorem isAdaptableListColorable_of_maxDegree_lt [G.Loopless] [Finite V(G)] [Finite E(G)]
    {k : ℕ} (hk : G.maxDegree < k) : G.IsAdaptableListColorable k := fun τ L hL ↦ by
  obtain ⟨σ, hσL, hσav⟩ := exists_coloring_avoid_inc hk L hL (fun _ e ↦ τ e)
  exact ⟨σ, hσL, fun e u _ huv ⟨hsu, _⟩ ↦ hσav u e huv.inc_left hsu⟩

end AdaptableColoring

/-! ### 3. Conflict Coloring, Conflict Degree, and Deduplication Bridges -/

section ConflictColoring

variable {α β : Type*} {G : Graph α β}

namespace Orientation

/-- A vertex coloring `σ : V(G) → ℕ` is proper conflict for `(o, τ)` if no actual edge `e`
satisfies `τ e = (σ (o.tail e), σ (o.head e))`. -/
def IsProperConflict (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (σ : V(G) → ℕ) : Prop :=
  ∀ e : E(G), τ e ≠ (σ (o.tail e), σ (o.head e))

lemma isProperConflict_def (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (σ : V(G) → ℕ) :
    o.IsProperConflict τ σ = ∀ e : E(G), τ e ≠ (σ (o.tail e), σ (o.head e)) := rfl

@[simp, grind =] theorem isProperConflict_iff {o : G.Orientation} {τ : E(G) → ℕ × ℕ}
    {σ : V(G) → ℕ} :
    o.IsProperConflict τ σ ↔ ∀ e : E(G), τ e ≠ (σ (o.tail e), σ (o.head e)) := .rfl

/-- A vertex coloring `σ` is a proper conflict `L`-list coloring for `(o, τ)`. -/
def IsConflictListColoring (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (L : V(G) → Finset ℕ) (σ : V(G) → ℕ) : Prop :=
  (∀ v : V(G), σ v ∈ L v) ∧ o.IsProperConflict τ σ

lemma isConflictListColoring_def (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (L : V(G) → Finset ℕ) (σ : V(G) → ℕ) :
    o.IsConflictListColoring τ L σ = ((∀ v : V(G), σ v ∈ L v) ∧ o.IsProperConflict τ σ) := rfl

@[simp, grind =] theorem isConflictListColoring_iff {o : G.Orientation} {τ : E(G) → ℕ × ℕ}
    {L : V(G) → Finset ℕ} {σ : V(G) → ℕ} :
    o.IsConflictListColoring τ L σ ↔ (∀ v : V(G), σ v ∈ L v) ∧ o.IsProperConflict τ σ := .rfl

/-- An oriented multigraph `(G, o)` is `k`-conflict list colorable if every labeling
`τ : E(G) → ℕ × ℕ` and lists of size `k` admit a proper conflict list coloring. -/
def IsConflictListColorable (o : G.Orientation) (k : ℕ) : Prop :=
  ∀ (τ : E(G) → ℕ × ℕ) (L : V(G) → Finset ℕ),
    (∀ v, #(L v) = k) → ∃ σ : V(G) → ℕ, o.IsConflictListColoring τ L σ

lemma isConflictListColorable_def (o : G.Orientation) (k : ℕ) : o.IsConflictListColorable k =
    ∀ (τ : E(G) → ℕ × ℕ) (L : V(G) → Finset ℕ),
      (∀ v, #(L v) = k) → ∃ σ : V(G) → ℕ, o.IsConflictListColoring τ L σ := rfl

@[simp, grind =] theorem isConflictListColorable_iff {o : G.Orientation} {k : ℕ} :
    o.IsConflictListColorable k ↔ ∀ (τ : E(G) → ℕ × ℕ) (L : V(G) → Finset ℕ),
      (∀ v, #(L v) = k) → ∃ σ : V(G) → ℕ, o.IsConflictListColoring τ L σ := .rfl

/-- `o.IsConflictListColorable k` is equivalent to allowing lists of size at least `k`. -/
theorem isConflictListColorable_iff_ge {o : G.Orientation} {k : ℕ} :
    o.IsConflictListColorable k ↔ ∀ (τ : E(G) → ℕ × ℕ) (L : V(G) → Finset ℕ),
      (∀ v, k ≤ #(L v)) → ∃ σ : V(G) → ℕ, o.IsConflictListColoring τ L σ := by
  refine ⟨fun h τ L hL ↦ ?_, fun h τ L hL ↦ h τ L fun v ↦ (hL v).ge⟩
  choose L' hL'sub hL'card using fun v ↦ Finset.exists_subset_card_eq (hL v)
  obtain ⟨σ, hσL, hσprop⟩ := h τ L' hL'card; exact ⟨σ, fun v ↦ hL'sub v (hσL v), hσprop⟩

/-- Conflict list colorability is upward closed in the list size `k`. -/
theorem IsConflictListColorable.mono {o : G.Orientation} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : o.IsConflictListColorable k₁) : o.IsConflictListColorable k₂ :=
  isConflictListColorable_iff_ge.mpr fun τ L hL ↦
    isConflictListColorable_iff_ge.mp h τ L fun v ↦ hk.trans (hL v)

private theorem isConflictListColorable_of_orientation (o₁ o₂ : G.Orientation) {k : ℕ}
    (h : o₁.IsConflictListColorable k) : o₂.IsConflictListColorable k := by
  classical
  intro τ L hL
  let τ' : E(G) → ℕ × ℕ := fun e ↦
    if o₁.tail e = o₂.tail e ∧ o₁.head e = o₂.head e then τ e else (τ e).swap
  obtain ⟨σ, hσL, hσp⟩ := h τ' L hL; refine ⟨σ, hσL, fun e heq ↦ ?_⟩
  rcases o₁.tail_eq_and_head_eq_or_tail_eq_and_head_eq o₂ e with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · have hτ : τ' e = τ e := ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨ht, hh⟩).elim
    exact hσp e (by simpa [hτ, ht, hh] using heq)
  · by_cases hsame : o₁.tail e = o₂.tail e ∧ o₁.head e = o₂.head e
    · have hτ : τ' e = τ e := ite_eq_left_iff.mpr fun hnot ↦ (hnot hsame).elim
      exact hσp e (by simpa [hτ, hsame.1, hsame.2] using heq)
    · have hτ : τ' e = (τ e).swap := ite_eq_right_iff.mpr fun hyes ↦ (hsame hyes).elim
      exact hσp e (by rw [hτ, heq, ht, hh, Prod.swap_prod_mk])

/-- Conflict list colorability of `G` is independent of the choice of orientation `o`. -/
theorem isConflictListColorable_congr_orientation (o₁ o₂ : G.Orientation) {k : ℕ} :
    o₁.IsConflictListColorable k ↔ o₂.IsConflictListColorable k :=
  ⟨isConflictListColorable_of_orientation o₁ o₂, isConflictListColorable_of_orientation o₂ o₁⟩

end Orientation

/-- A multigraph `G` is `k`-conflict list colorable if `o.IsConflictListColorable k` holds for every
orientation `o` of `G`. -/
def IsConflictListColorable (G : Graph α β) (k : ℕ) : Prop :=
  ∀ o : G.Orientation, o.IsConflictListColorable k

lemma isConflictListColorable_def (G : Graph α β) (k : ℕ) :
    G.IsConflictListColorable k = ∀ o : G.Orientation, o.IsConflictListColorable k := rfl

@[simp, grind =] theorem isConflictListColorable_iff {G : Graph α β} {k : ℕ} :
    G.IsConflictListColorable k ↔ ∀ o : G.Orientation, o.IsConflictListColorable k := .rfl

/-- An oriented graph is `k`-conflict list colorable if and only if the underlying multigraph is. -/
theorem Orientation.isConflictListColorable_iff_graph (o : G.Orientation) {k : ℕ} :
    o.IsConflictListColorable k ↔ G.IsConflictListColorable k :=
  ⟨fun h o' ↦ (Orientation.isConflictListColorable_congr_orientation o o').mp h, fun h ↦ h o⟩

/-- Every `k`-conflict list colorable multigraph is `k`-adaptable list colorable. -/
theorem IsConflictListColorable.isAdaptableListColorable {k : ℕ}
    (h : G.IsConflictListColorable k) : G.IsAdaptableListColorable k := by
  intro τ L hL; let o := Orientation.ofEdgeEnds G
  obtain ⟨σ, hσL, hσp⟩ := h o (fun e ↦ (τ e, τ e)) L hL
  refine ⟨σ, hσL, fun e u v huv ⟨hsu, hsv⟩ ↦ ?_⟩
  rcases (o.isLink e).eq_and_eq_or_eq_and_eq huv with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;>
    exact hσp e (by simp [Subtype.ext ht, Subtype.ext hh, hsu, hsv])

/-- The conflict choosability `ch_↮(G)` in `ℕ∞`. -/
noncomputable def conflictChoosability (G : Graph α β) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : G.IsConflictListColorable k), (k : ℕ∞)

lemma conflictChoosability_def (G : Graph α β) :
    G.conflictChoosability = ⨅ (k : ℕ) (_ : G.IsConflictListColorable k), (k : ℕ∞) := rfl

/-- If `G` is `k`-conflict list colorable, then `G.conflictChoosability ≤ k`. -/
theorem conflictChoosability_le_of_isConflictListColorable {k : ℕ}
    (h : G.IsConflictListColorable k) : G.conflictChoosability ≤ k := iInf₂_le k h

/-- Adaptable choosability never exceeds conflict choosability. -/
theorem adaptableChoosability_le_conflictChoosability (G : Graph α β) :
    G.adaptableChoosability ≤ G.conflictChoosability :=
  le_iInf₂ fun _ hk ↦
    adaptableChoosability_le_of_isAdaptableListColorable hk.isAdaptableListColorable

/-- Greedy conflict list coloring: every finite loopless multigraph with `G.maxDegree < k` is
`k`-conflict list colorable. -/
theorem isConflictListColorable_of_maxDegree_lt [G.Loopless] [Finite V(G)] [Finite E(G)]
    {k : ℕ} (hk : G.maxDegree < k) : G.IsConflictListColorable k := by
  classical
  intro o τ L hL
  obtain ⟨σ, hσL, hσav⟩ := exists_coloring_avoid_inc hk L hL
    fun v e ↦ if o.tail e = v then (τ e).1 else (τ e).2
  refine ⟨σ, hσL, fun e heq ↦ hσav (o.tail e) e (o.isLink e).inc_left ?_⟩
  simpa using (congrArg Prod.fst heq).symm

namespace Orientation

/-- The pair conflict degree `d(τ, c, u, v)` counting edges between `u` and `v` under `o`
forbidding color `c` at `u` alongside any color at `v`. -/
noncomputable def pairConflictDegree (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (c : ℕ) (u v : V(G)) : ℕ :=
  ({e : E(G) | (o.tail e = u ∧ o.head e = v ∧ (τ e).1 = c) ∨
    (o.tail e = v ∧ o.head e = u ∧ (τ e).2 = c)} : Set E(G)).ncard

lemma pairConflictDegree_def (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (c : ℕ) (u v : V(G)) :
    o.pairConflictDegree τ c u v =
      ({e : E(G) | (o.tail e = u ∧ o.head e = v ∧ (τ e).1 = c) ∨
        (o.tail e = v ∧ o.head e = u ∧ (τ e).2 = c)} : Set E(G)).ncard := rfl

/-- The conflict degree `D(τ)` of `(o, τ)`, the supremum of `o.pairConflictDegree τ c u v`. -/
noncomputable def conflictDegree (o : G.Orientation) (τ : E(G) → ℕ × ℕ) : ℕ :=
  ⨆ (c : ℕ) (u : V(G)) (v : V(G)), o.pairConflictDegree τ c u v

lemma conflictDegree_def (o : G.Orientation) (τ : E(G) → ℕ × ℕ) :
    o.conflictDegree τ = ⨆ (c : ℕ) (u : V(G)) (v : V(G)), o.pairConflictDegree τ c u v := rfl

private lemma pairConflictDegree_le_ncard_univ [Finite E(G)] (o : G.Orientation)
    (τ : E(G) → ℕ × ℕ) (c : ℕ) (u v : V(G)) :
    o.pairConflictDegree τ c u v ≤ (Set.univ : Set E(G)).ncard :=
  Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ

/-- On a multigraph with finitely many edges, every pair conflict degree is at most
`o.conflictDegree τ`. -/
theorem pairConflictDegree_le_conflictDegree [Finite E(G)] (o : G.Orientation)
    (τ : E(G) → ℕ × ℕ) (c : ℕ) (u v : V(G)) :
    o.pairConflictDegree τ c u v ≤ o.conflictDegree τ := by
  let M : ℕ := (Set.univ : Set E(G)).ncard; rw [conflictDegree_def]
  exact (le_ciSup ⟨M, by rintro _ ⟨v', rfl⟩; exact o.pairConflictDegree_le_ncard_univ τ c u v'⟩
      v).trans
    ((le_ciSup ⟨M, by rintro _ ⟨u', rfl⟩; exact ciSup_le' fun v' ↦
        o.pairConflictDegree_le_ncard_univ τ c u' v'⟩ u).trans
      (le_ciSup ⟨M, by rintro _ ⟨c', rfl⟩; exact ciSup_le' fun u' ↦ ciSup_le' fun v' ↦
          o.pairConflictDegree_le_ncard_univ τ c' u' v'⟩ c))

/-- On a multigraph with finitely many edges, `o.conflictDegree τ ≤ k` iff every pair conflict
degree is `≤ k`. -/
theorem conflictDegree_le_iff [Finite E(G)] {o : G.Orientation} {τ : E(G) → ℕ × ℕ} {k : ℕ} :
    o.conflictDegree τ ≤ k ↔ ∀ c (u v : V(G)), o.pairConflictDegree τ c u v ≤ k :=
  ⟨fun h c u v ↦ (o.pairConflictDegree_le_conflictDegree τ c u v).trans h, fun h ↦ by
    rw [conflictDegree_def]; exact ciSup_le' fun c ↦ ciSup_le' fun u ↦ ciSup_le' fun v ↦ h c u v⟩

/-- For a loopless finite-edge multigraph, summing `o.pairConflictDegree τ c u v` over `v ∈ S`
and `c ∈ C` is bounded by `G.degree u.1`. -/
theorem sum_sum_pairConflictDegree_le_degree [G.Loopless] [Finite E(G)] (o : G.Orientation)
    (τ : E(G) → ℕ × ℕ) (u : V(G)) (S : Finset V(G)) (C : Finset ℕ) :
    ∑ v ∈ S, ∑ c ∈ C, o.pairConflictDegree τ c u v ≤ G.degree u.val := by
  classical
  have := Fintype.ofFinite E(G)
  let A (v : V(G)) (c : ℕ) : Finset E(G) := Finset.univ.filter fun e : E(G) ↦
    (o.tail e = u ∧ o.head e = v ∧ (τ e).1 = c) ∨ (o.tail e = v ∧ o.head e = u ∧ (τ e).2 = c)
  have hcardA (v : V(G)) (c : ℕ) : o.pairConflictDegree τ c u v = (A v c).card := by
    rw [pairConflictDegree_def, ← Set.ncard_coe_finset]; congr 1; ext e; simp [A]
  simp_rw [hcardA]; let P : Finset (V(G) × ℕ) := S ×ˢ C; rw [← Finset.sum_product']
  have hdisj : (P : Set (V(G) × ℕ)).PairwiseDisjoint (fun p ↦ A p.1 p.2) := by
    rintro ⟨v₁, c₁⟩ _ ⟨v₂, c₂⟩ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro e he₁ he₂; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    have hth : o.tail e ≠ o.head e := fun h ↦ (o.isLink e).ne (congrArg Subtype.val h)
    rcases he₁ with ⟨ht₁, hh₁, hc₁⟩ | ⟨ht₁, hh₁, hc₁⟩ <;>
      rcases he₂ with ⟨ht₂, hh₂, hc₂⟩ | ⟨ht₂, hh₂, hc₂⟩
    · exact hne (Prod.ext (hh₁.symm.trans hh₂) (hc₁.symm.trans hc₂))
    · exact hth (ht₁.trans hh₂.symm)
    · exact hth (ht₂.trans hh₁.symm)
    · exact hne (Prod.ext (ht₁.symm.trans ht₂) (hc₁.symm.trans hc₂))
  have hsub : P.biUnion
      (fun p ↦ A p.1 p.2) ⊆ Finset.univ.filter fun e : E(G) ↦ G.Inc e.val u.val := by
    intro e he; obtain ⟨⟨v, c⟩, _, heA⟩ := Finset.mem_biUnion.mp he
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at heA ⊢
    rcases heA with ⟨ht, _, _⟩ | ⟨_, hh, _⟩ <;>
      [exact ht ▸ (o.isLink e).inc_left; exact hh ▸ (o.isLink e).inc_right]
  exact (Finset.card_biUnion hdisj).symm.trans_le ((Finset.card_le_card hsub).trans_eq
    (card_filter_inc_eq_degree (G := G) u.val))

/-- For a loopless finite-edge multigraph, summing `o.pairConflictDegree τ c u v` over `C` is at
most `G.degree u.1`. -/
theorem sum_pairConflictDegree_le_degree [G.Loopless] [Finite E(G)] (o : G.Orientation)
    (τ : E(G) → ℕ × ℕ) (u v : V(G)) (C : Finset ℕ) :
    ∑ c ∈ C, o.pairConflictDegree τ c u v ≤ G.degree u.val := by
  simpa using o.sum_sum_pairConflictDegree_le_degree τ u {v} C

/-- On a simple multigraph, every orientation and labeling has conflict degree at most `1`. -/
theorem conflictDegree_le_one_of_simple [G.Simple] (o : G.Orientation) (τ : E(G) → ℕ × ℕ) :
    o.conflictDegree τ ≤ 1 := by
  rw [conflictDegree_def]; refine ciSup_le' fun c ↦ ciSup_le' fun u ↦ ciSup_le' fun v ↦ ?_
  rw [pairConflictDegree_def]
  have hsub : ({e : E(G) | (o.tail e = u ∧ o.head e = v ∧ (τ e).1 = c) ∨
      (o.tail e = v ∧ o.head e = u ∧ (τ e).2 = c)} : Set E(G)).Subsingleton := by
    intro e₁ he₁ e₂ he₂
    have hlink (e : E(G)) (he : (o.tail e = u ∧ o.head e = v ∧ (τ e).1 = c) ∨
        (o.tail e = v ∧ o.head e = u ∧ (τ e).2 = c)) : G.IsLink e.val u.val v.val := by
      rcases he with ⟨ht, hh, _⟩ | ⟨ht, hh, _⟩ <;>
        [simpa [ht, hh] using o.isLink e; simpa [ht, hh] using (o.isLink e).symm]
    exact Subtype.ext ((hlink e₁ he₁).eq (hlink e₂ he₂))
  exact (Set.ncard_le_one hsub.finite).mpr hsub

end Orientation

private lemma dedup_inj_of_key {α β γ : Type*} {G : Graph α β} (key : E(G) → γ) :
    let E₀ : Set β := {e : β | ∃ (k : γ) (h : ∃ e' : E(G), key e' = k), e = h.choose.val}
    ∀ e₁ e₂ : E(G.restrict E₀),
      key ⟨e₁.val, restrict_le.edgeSet_mono e₁.property⟩ =
        key ⟨e₂.val, restrict_le.edgeSet_mono e₂.property⟩ → e₁ = e₂ := by
  intro E₀ e₁ e₂ hkeq
  obtain ⟨k₁, h₁, heq₁⟩ := (e₁.property : e₁.val ∈ E(G) ∩ E₀).2
  obtain ⟨k₂, h₂, heq₂⟩ := (e₂.property : e₂.val ∈ E(G) ∩ E₀).2
  have hk₁ : key ⟨e₁.val, restrict_le.edgeSet_mono e₁.property⟩ = k₁ :=
    (congrArg key (Subtype.ext heq₁)).trans h₁.choose_spec
  have hk₂ : key ⟨e₂.val, restrict_le.edgeSet_mono e₂.property⟩ = k₂ :=
    (congrArg key (Subtype.ext heq₂)).trans h₂.choose_spec
  have hk₁₂ : k₁ = k₂ := hk₁.symm.trans (hkeq.trans hk₂)
  subst hk₁₂; exact Subtype.ext (heq₁.trans heq₂.symm)

/-- **Adaptable-to-conflict deduplication bridge**: given a finite multigraph `G` and
`τ : E(G) → ℕ`, there exists `G' = G.restrict E₀ ≤s G` with `G'.maxDegree ≤ G.maxDegree`,
preserving `NoCycleOfLengthThreeOrFour`, `o' : G'.Orientation`, and `τ'` with
`o'.conflictDegree τ' ≤ 1` such that every conflict `L`-coloring of `(o', τ')` is an adaptable
`L`-coloring of `(G, τ)`. -/
theorem exists_restrict_conflict_of_adaptable [Finite V(G)] [Finite E(G)]
    (τ : E(G) → ℕ) :
    ∃ (E₀ : Set β) (o' : (G.restrict E₀).Orientation) (τ' : E(G.restrict E₀) → ℕ × ℕ),
      G.restrict E₀ ≤s G ∧ (G.restrict E₀).maxDegree ≤ G.maxDegree ∧
      (G.NoCycleOfLengthThreeOrFour → (G.restrict E₀).NoCycleOfLengthThreeOrFour) ∧
      o'.conflictDegree τ' ≤ 1 ∧
      ∀ (L : V(G) → Finset ℕ) (σ : V(G) → ℕ),
        o'.IsConflictListColoring τ' L σ → G.IsAdaptableListColoring τ L σ := by
  classical
  let key (e : E(G)) : Sym2 V(G) × ℕ := (G.edgeEnds e, τ e)
  let E₀ : Set β := {e : β | ∃ (k : Sym2 V(G) × ℕ) (h : ∃ e' : E(G), key e' = k),
    e = (Classical.choose h).val}
  let G' := G.restrict E₀; have hle : G' ≤ G := restrict_le
  let o' : G'.Orientation := (Orientation.ofEdgeEnds G).restrict hle
  let τ' : E(G') → ℕ × ℕ := fun e ↦ let eG : E(G) :=
      ⟨e.val, hle.edgeSet_mono e.property⟩; (τ eG, τ eG)
  refine ⟨E₀, o', τ', ⟨hle, rfl⟩, maxDegree_mono hle, fun hcyc ↦ hcyc.anti hle, ?_, ?_⟩
  · have : Finite E(G') := Set.Finite.to_subtype ((Set.toFinite E(G)).subset hle.edgeSet_mono)
    rw [Orientation.conflictDegree_le_iff]; intro c u v; rw [Orientation.pairConflictDegree_def]
    have hsub : ({e : E(G') | (o'.tail e = u ∧ o'.head e = v ∧ (τ' e).1 = c) ∨
        (o'.tail e = v ∧ o'.head e = u ∧ (τ' e).2 = c)} : Set E(G')).Subsingleton := by
      intro e₁ he₁ e₂ he₂
      let uG : V(G) := ⟨u.val, hle.vertexSet_mono u.property⟩; let vG : V(G) :=
          ⟨v.val, hle.vertexSet_mono v.property⟩
      have hprop (e : E(G')) (he : (o'.tail e = u ∧ o'.head e = v ∧ (τ' e).1 = c) ∨
          (o'.tail e = v ∧ o'.head e = u ∧ (τ' e).2 = c)) :
          key ⟨e.val, hle.edgeSet_mono e.property⟩ = (s(uG, vG), c) := by
        have hlink : G.IsLink e.val uG.val vG.val := by
          rcases he with ⟨ht, hh, _⟩ | ⟨ht, hh, _⟩ <;>
            [simpa [ht, hh] using (o'.isLink e).mono hle;
              simpa [ht, hh] using ((o'.isLink e).mono hle).symm]
        exact Prod.ext ((G.edgeEnds_eq_iff_isLink _ uG vG).mpr hlink)
          (by rcases he with ⟨_, _, hc'⟩ | ⟨_, _, hc'⟩ <;> exact hc')
      exact dedup_inj_of_key key e₁ e₂ ((hprop e₁ he₁).trans (hprop e₂ he₂).symm)
    exact (Set.ncard_le_one hsub.finite).mpr hsub
  · intro L σ ⟨hσL, hσp⟩; refine ⟨hσL, fun e u v huv ⟨hsu, hsv⟩ ↦ ?_⟩
    have hex : ∃ e' : E(G), key e' = (s(u, v), τ e) :=
      ⟨e, Prod.ext ((G.edgeEnds_eq_iff_isLink e u v).mpr huv) rfl⟩
    let e₀ := Classical.choose hex; have he₀spec := Classical.choose_spec hex
    let e₀' : E(G') := ⟨e₀.val, e₀.property, ⟨(s(u, v), τ e), hex, rfl⟩⟩
    have hlink₀ := (G.edgeEnds_eq_iff_isLink e₀ u v).mp (congrArg Prod.fst he₀spec)
    have hτ₀ : τ e₀ = τ e := congrArg Prod.snd he₀spec
    have hτ' : τ' e₀' = (τ e, τ e) := by
      dsimp [τ']; rw [show (⟨e₀'.val, _⟩ : E(G)) = e₀ from rfl, hτ₀]
    rcases ((o'.isLink e₀').mono hle).eq_and_eq_or_eq_and_eq hlink₀ with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;>
      exact hσp e₀' (by rw [hτ', Subtype.ext ht, Subtype.ext hh, hsu, hsv])

namespace Orientation

/-- **General parallel-constraint deduplication bridge**: given a finite multigraph `G`,
`o : G.Orientation`, and `τ : E(G) → ℕ × ℕ`, there exists `G' = G.restrict E₀ ≤s G` with
`o' := o.restrict restrict_le` and `τ' e = τ e.val`, preserving `NoCycleOfLengthThreeOrFour`, not
increasing `conflictDegree` or `maxDegree`, having no duplicate constraints between any pair of
vertices, and such that every conflict `L`-coloring of `(o', τ')` is one of `(o, τ)`. -/
theorem exists_restrict_dedup [Finite V(G)] [Finite E(G)]
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) :
    ∃ E₀ : Set β,
      let G' := G.restrict E₀
      let o' := o.restrict (restrict_le (G := G) (E₀ := E₀))
      let τ' : E(G') → ℕ × ℕ := fun e ↦ τ ⟨e.val, restrict_le.edgeSet_mono e.property⟩
      G' ≤s G ∧ o'.conflictDegree τ' ≤ o.conflictDegree τ ∧ G'.maxDegree ≤ G.maxDegree ∧
      (G.NoCycleOfLengthThreeOrFour → G'.NoCycleOfLengthThreeOrFour) ∧
      (∀ e₁ e₂ : E(G'),
        ((o'.tail e₁ = o'.tail e₂ ∧ o'.head e₁ = o'.head e₂ ∧ τ' e₁ = τ' e₂) ∨
          (o'.tail e₁ = o'.head e₂ ∧ o'.head e₁ = o'.tail e₂ ∧ τ' e₁ = (τ' e₂).swap)) →
        e₁ = e₂) ∧
      ∀ (L : V(G) → Finset ℕ) (σ : V(G) → ℕ),
        o'.IsConflictListColoring τ' L σ → o.IsConflictListColoring τ L σ := by
  classical
  let key (e : E(G)) : Sym2 (V(G) × ℕ) := s((o.tail e, (τ e).1), (o.head e, (τ e).2))
  let E₀ : Set β := {e : β | ∃ (k : Sym2 (V(G) × ℕ)) (h : ∃ e' : E(G), key e' = k),
    e = (Classical.choose h).val}
  refine ⟨E₀, ⟨restrict_le, rfl⟩, ?_, maxDegree_mono restrict_le, fun hcyc ↦ hcyc.anti restrict_le,
    ?_, ?_⟩
  · have : Finite E(G.restrict E₀) :=
      Set.Finite.to_subtype ((Set.toFinite E(G)).subset restrict_le.edgeSet_mono)
    rw [conflictDegree_le_iff]; intro c u v; rw [pairConflictDegree_def]
    refine (Set.ncard_le_ncard_of_injOn
      (fun e : E(G.restrict E₀) ↦ (⟨e.val, restrict_le.edgeSet_mono e.property⟩ : E(G)))
      (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : E(G) ↦ x.val) h))
      (Set.toFinite _)).trans
        ((pairConflictDegree_def o τ c u v) ▸ o.pairConflictDegree_le_conflictDegree τ c u v)
    rcases he with ⟨ht, hh, hc⟩ | ⟨ht, hh, hc⟩ <;> [left; right] <;>
      exact ⟨Subtype.ext ((coe_restrict_tail o restrict_le e).symm.trans
        (congrArg Subtype.val ht)), Subtype.ext ((coe_restrict_head o restrict_le e).symm.trans
        (congrArg Subtype.val hh)), hc⟩
  · intro e₁ e₂ hdup; apply dedup_inj_of_key key e₁ e₂
    simp only [key, Sym2.eq_iff, Prod.mk.injEq]
    rcases hdup with ⟨ht, hh, hτ⟩ | ⟨ht, hh, hτ⟩
    · left; exact ⟨⟨Subtype.ext (by simpa using congrArg Subtype.val ht), congrArg Prod.fst hτ⟩,
        ⟨Subtype.ext (by simpa using congrArg Subtype.val hh), congrArg Prod.snd hτ⟩⟩
    · right; exact ⟨⟨Subtype.ext (by simpa using congrArg Subtype.val ht), congrArg Prod.fst hτ⟩,
        ⟨Subtype.ext (by simpa using congrArg Subtype.val hh), congrArg Prod.snd hτ⟩⟩
  · intro L σ ⟨hσL, hσp⟩; refine ⟨hσL, fun e heq ↦ ?_⟩
    have hex : ∃ e' : E(G), key e' = key e := ⟨e, rfl⟩
    let e₀ := Classical.choose hex
    let e₀' : E(G.restrict E₀) := ⟨e₀.val, e₀.property, ⟨key e, hex, rfl⟩⟩
    have hsub := hσp e₀'; dsimp only at hsub
    have he₀_eq : (⟨e₀'.val, restrict_le.edgeSet_mono e₀'.property⟩ : E(G)) = e₀ := rfl
    rcases Sym2.eq_iff.mp (Classical.choose_spec hex) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · obtain ⟨ht, hc₁⟩ := Prod.mk.inj h₁; obtain ⟨hh, hc₂⟩ := Prod.mk.inj h₂
      have htail : (o.restrict restrict_le).tail e₀' = o.tail e :=
        Subtype.ext ((coe_restrict_tail o restrict_le e₀').trans (congrArg Subtype.val ht))
      have hhead : (o.restrict restrict_le).head e₀' = o.head e :=
        Subtype.ext ((coe_restrict_head o restrict_le e₀').trans (congrArg Subtype.val hh))
      exact hsub (by rw [he₀_eq, Prod.ext hc₁ hc₂, htail, hhead, heq])
    · obtain ⟨ht, hc₁⟩ := Prod.mk.inj h₁; obtain ⟨hh, hc₂⟩ := Prod.mk.inj h₂
      have htail : (o.restrict restrict_le).tail e₀' = o.head e :=
        Subtype.ext ((coe_restrict_tail o restrict_le e₀').trans (congrArg Subtype.val ht))
      have hhead : (o.restrict restrict_le).head e₀' = o.tail e :=
        Subtype.ext ((coe_restrict_head o restrict_le e₀').trans (congrArg Subtype.val hh))
      have hτ : τ e₀ = (σ (o.head e), σ (o.tail e)) :=
        Prod.ext (hc₁.trans (congrArg Prod.snd heq)) (hc₂.trans (congrArg Prod.fst heq))
      exact hsub (by rw [he₀_eq, hτ, htail, hhead])

/-- When a loopless oriented multigraph `(G, o, τ)` has no duplicate constraints, the number of
edges incident to `v` forbidding `(c, c')` with `c' ∈ L u` equals the cardinality of the set of
truncated forbidden pairs `(c, c')` between `v` and `u`. -/
theorem ncard_conflictEdges_eq_ncard_pairs [G.Loopless]
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (hnodup : ∀ e₁ e₂ : E(G),
      ((o.tail e₁ = o.tail e₂ ∧ o.head e₁ = o.head e₂ ∧ τ e₁ = τ e₂) ∨
        (o.tail e₁ = o.head e₂ ∧ o.head e₁ = o.tail e₂ ∧ τ e₁ = (τ e₂).swap)) → e₁ = e₂)
    (v u : V(G)) (c : ℕ) (L : Finset ℕ) :
    ({e : E(G) | (o.tail e = v ∧ o.head e = u ∧ (τ e).1 = c ∧ (τ e).2 ∈ L) ∨
      (o.tail e = u ∧ o.head e = v ∧ (τ e).2 = c ∧ (τ e).1 ∈ L)} : Set E(G)).ncard =
    ({c' : ℕ | c' ∈ L ∧ ∃ e : E(G), (o.tail e = v ∧ o.head e = u ∧ τ e = (c, c')) ∨
      (o.tail e = u ∧ o.head e = v ∧ τ e = (c', c))} : Set ℕ).ncard := by
  classical
  refine Set.ncard_congr (fun e _ ↦ if o.tail e = v then (τ e).2 else (τ e).1) ?_ ?_ ?_
  · rintro e (⟨ht, hh, hc, hL⟩ | ⟨ht, hh, hc, hL⟩)
    · exact ⟨by simpa [ht] using hL, e, .inl ⟨ht, hh, Prod.ext hc (by simp [ht])⟩⟩
    · have hne : o.tail e ≠ v := fun h ↦ (o.isLink e).ne (congrArg Subtype.val (h.trans hh.symm))
      exact ⟨by simpa [hne] using hL, e, .inr ⟨ht, hh, Prod.ext (by simp [hne]) hc⟩⟩
  · rintro e₁ e₂ he₁ he₂ hfeq
    have hne_vu : v ≠ u := by
      rintro rfl; rcases he₁ with ⟨ht, hh, _⟩ | ⟨ht, hh, _⟩ <;>
        exact (o.isLink e₁).ne (congrArg Subtype.val (ht.trans hh.symm))
    apply hnodup; rcases he₁ with ⟨ht₁, hh₁, hc₁, _⟩ | ⟨ht₁, hh₁, hc₁, _⟩ <;>
      rcases he₂ with ⟨ht₂, hh₂, hc₂, _⟩ | ⟨ht₂, hh₂, hc₂, _⟩
    · exact .inl ⟨ht₁.trans ht₂.symm, hh₁.trans hh₂.symm,
        Prod.ext (hc₁.trans hc₂.symm) (by simpa [ht₁, ht₂] using hfeq)⟩
    · exact .inr ⟨ht₁.trans hh₂.symm, hh₁.trans ht₂.symm,
        Prod.ext (hc₁.trans hc₂.symm) (by simpa [ht₁, ht₂, hne_vu.symm] using hfeq)⟩
    · exact .inr ⟨ht₁.trans hh₂.symm, hh₁.trans ht₂.symm,
        Prod.ext (by simpa [ht₁, ht₂, hne_vu.symm] using hfeq) (hc₁.trans hc₂.symm)⟩
    · exact .inl ⟨ht₁.trans ht₂.symm, hh₁.trans hh₂.symm,
        Prod.ext (by simpa [ht₁, ht₂, hne_vu.symm] using hfeq) (hc₁.trans hc₂.symm)⟩
  · rintro c' ⟨hc'L, e, ⟨ht, hh, hτ⟩ | ⟨ht, hh, hτ⟩⟩
    · exact ⟨e, .inl ⟨ht, hh, congrArg Prod.fst hτ, by simpa [hτ] using hc'L⟩, by simp [ht, hτ]⟩
    · have hne : o.tail e ≠ v := fun h ↦ (o.isLink e).ne (congrArg Subtype.val (h.trans hh.symm))
      exact ⟨e, .inr ⟨ht, hh, congrArg Prod.snd hτ, by simpa [hτ] using hc'L⟩, by simp [hne, hτ]⟩

end Orientation

end ConflictColoring

/-! ### 4. Reed's Local Lemma for Conflict List Coloring -/

section ReedLemma

open MeasureTheory ProbabilityTheory

variable {α β : Type*} {G : Graph α β}

private lemma isProbabilityMeasure_uniformFin {ℓ : ℕ} (hℓ : 0 < ℓ) :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin ℓ))) := ⟨by
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr hℓ.ne') (ENNReal.natCast_ne_top ℓ)⟩

private lemma uniform_pi_pair_real {V : Type*} [Fintype V] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {u v : V} (huv : u ≠ v) (i j : Fin ℓ) :
    let μ₀ : Measure (Fin ℓ) := Measure.uniformOfFinset Finset.univ
    have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_uniformFin hℓ
    (Measure.pi (fun _ : V ↦ μ₀)).real {ω : V → Fin ℓ | ω u = i ∧ ω v = j} = 1 / (ℓ : ℝ) ^ 2 := by
  classical
  intro μ₀ _
  let s : V → Set (Fin ℓ) := fun w ↦ if w = u then {i} else if w = v then {j} else Set.univ
  have hset : {ω : V → Fin ℓ | ω u = i ∧ ω v = j} = Set.univ.pi s := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_imp_iff, s]
    refine ⟨fun ⟨hu, hv⟩ w ↦ ?_, fun h ↦ ⟨by simpa using h u, by simpa [huv.symm] using h v⟩⟩
    split_ifs with hwu hwv <;> [exact hwu ▸ hu; exact hwv ▸ hv; trivial]
  rw [measureReal_def, hset, Measure.pi_pi]
  have hprod : ∏ w : V, μ₀ (s w) = (ℓ : ℝ≥0∞)⁻¹ * (ℓ : ℝ≥0∞)⁻¹ := by
    rw [← Finset.mul_prod_erase Finset.univ (fun w ↦ μ₀ (s w)) (Finset.mem_univ u),
      ← Finset.mul_prod_erase (Finset.univ.erase u) (fun w ↦ μ₀ (s w))
        (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
    have hrest : ∏ w ∈ (Finset.univ.erase u).erase v, μ₀ (s w) = 1 :=
      Finset.prod_eq_one fun w hw ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hw; simp [s, hw.1, hw.2.1]
    simp [s, μ₀, huv.symm, hrest]
  rw [hprod, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]; ring

/-- **Reed's Conflict Local Lemma**: let `G` be a finite loopless multigraph with orientation `o`,
edge labeling `τ`, and color lists `L : V(G) → Finset ℕ`. If `0 < ℓ`, `ℓ ≤ #(L v)` for all `v`,
and for every `v` and `c ∈ L v` at most `ℓ / 8` edges incident to `v` forbid `c` at `v` alongside
a color in the neighbor's list, then `(G, o, τ)` admits a proper conflict `L`-list coloring. -/
theorem Orientation.exists_isConflictListColoring_of_pair_le_div_eight
    [G.Loopless] [Finite V(G)] [Finite E(G)]
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (L : V(G) → Finset ℕ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (hL : ∀ v, ℓ ≤ #(L v))
    (hdeg : ∀ v c, c ∈ L v →
      ({e : E(G) |
        (o.tail e = v ∧ (τ e).1 = c ∧ (τ e).2 ∈ L (o.head e)) ∨
        (o.head e = v ∧ (τ e).2 = c ∧ (τ e).1 ∈ L (o.tail e))} : Set E(G)).ncard ≤ ℓ / 8) :
    ∃ σ : V(G) → ℕ, o.IsConflictListColoring τ L σ := by
  classical
  have := Fintype.ofFinite V(G); have := Fintype.ofFinite E(G)
  choose L' hL'sub hL'card using fun v ↦ Finset.exists_subset_card_eq (hL v)
  have hdeg' : ∀ v c, c ∈ L' v → ({e : E(G) |
      (o.tail e = v ∧ (τ e).1 = c ∧ (τ e).2 ∈ L' (o.head e)) ∨
      (o.head e = v ∧ (τ e).2 = c ∧ (τ e).1 ∈ L' (o.tail e))} : Set E(G)).ncard ≤ ℓ / 8 := by
    intro v c hc
    refine (Set.ncard_le_ncard (fun e he ↦ ?_) (Set.toFinite _)).trans (hdeg v c (hL'sub v hc))
    rcases he with ⟨ht, h1, h2⟩ | ⟨hh, h2, h1⟩ <;>
      [exact .inl ⟨ht, h1, hL'sub _ h2⟩; exact .inr ⟨hh, h2, hL'sub _ h1⟩]
  suffices hmain : ∃ σ : V(G) → ℕ, o.IsConflictListColoring τ L' σ by
    obtain ⟨σ, hσL, hσp⟩ := hmain; exact ⟨σ, fun v ↦ hL'sub v (hσL v), hσp⟩
  let colEquiv (v : V(G)) : Fin ℓ ≃ {c : ℕ // c ∈ L' v} :=
    (Finset.equivFinOfCardEq (hL'card v)).symm
  let col (v : V(G)) (i : Fin ℓ) : ℕ := (colEquiv v i).val
  have hcol_mem (v : V(G)) (i : Fin ℓ) : col v i ∈ L' v := (colEquiv v i).property
  have hcol_inj (v : V(G)) : Function.Injective (col v) :=
    Subtype.val_injective.comp (colEquiv v).injective
  have hcol_surj (v : V(G)) {c : ℕ} (hc : c ∈ L' v) : ∃ i : Fin ℓ, col v i = c :=
    ⟨(colEquiv v).symm ⟨c, hc⟩, congrArg Subtype.val ((colEquiv v).apply_symm_apply ⟨c, hc⟩)⟩
  let actEdges : Finset E(G) :=
    Finset.univ.filter fun e : E(G) ↦ (τ e).1 ∈ L' (o.tail e) ∧ (τ e).2 ∈ L' (o.head e)
  by_cases hact : actEdges = ∅
  · refine ⟨fun v ↦ col v ⟨0, hℓ⟩, fun v ↦ hcol_mem v ⟨0, hℓ⟩, fun e heq ↦ ?_⟩
    have he_mem : e ∈ actEdges := Finset.mem_filter.mpr ⟨Finset.mem_univ e, by
      rw [heq]; exact ⟨hcol_mem _ _, hcol_mem _ _⟩⟩
    rw [hact] at he_mem; exact Finset.notMem_empty e he_mem
  · obtain ⟨e₀, he₀⟩ := Finset.ne_empty_iff_nonempty.mp hact
    have he₀_act := (Finset.mem_filter.mp he₀).2
    have hge1 : 1 ≤ ℓ / 8 := (Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr
      ⟨e₀, Or.inl ⟨rfl, rfl, he₀_act.2⟩⟩)).trans (hdeg' (o.tail e₀) (τ e₀).1 he₀_act.1)
    have hℓ_ge_8 : 8 ≤ ℓ := by omega
    let μ₀ : Measure (Fin ℓ) := Measure.uniformOfFinset Finset.univ
    have hprob₀ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_uniformFin hℓ
    let P : Measure (V(G) → Fin ℓ) := Measure.pi (fun _ : V(G) ↦ μ₀)
    let Ξ : V(G) → (V(G) → Fin ℓ) → Fin ℓ := fun v ω ↦ ω v
    let A (e : E(G)) : Set (V(G) → Fin ℓ) :=
      {ω | τ e = (col (o.tail e) (ω (o.tail e)), col (o.head e) (ω (o.head e)))}
    let S (e : E(G)) : Set V(G) := {o.tail e, o.head e}
    let D : Digraph E(G) := ⟨fun e f ↦ ¬ Disjoint (S e) (S f)⟩
    have hA_supp : ∀ e : E(G), MeasurableSet[TauCeti.Probability.blockSigma Ξ (S e)] (A e) := by
      intro e; by_cases he : e ∈ actEdges
      · have he_act := (Finset.mem_filter.mp he).2
        obtain ⟨i, hi⟩ := hcol_surj (o.tail e) he_act.1
        obtain ⟨j, hj⟩ := hcol_surj (o.head e) he_act.2
        have hAe : A e = (Ξ (o.tail e) ⁻¹' {i}) ∩ (Ξ (o.head e) ⁻¹' {j}) := by
          ext ω; simp only [A, Ξ, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
            Set.mem_singleton_iff, Prod.ext_iff, ← hi, ← hj, (hcol_inj _).eq_iff, eq_comm]
        rw [hAe]; exact @MeasurableSet.inter _ (TauCeti.Probability.blockSigma Ξ (S e)) _ _
          ((measurableSet_singleton i).preimage
            (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Ξ) (by simp [S])))
          ((measurableSet_singleton j).preimage
            (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Ξ) (by simp [S])))
      · have hAe : A e = ∅ := by
          ext ω; simp only [A, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro h; apply he; refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
          rw [h]; exact ⟨hcol_mem _ _, hcol_mem _ _⟩
        rw [hAe]; exact @MeasurableSet.empty _ (TauCeti.Probability.blockSigma Ξ (S e))
    have hD : IsEventDependencyDigraph D A P := isEventDependencyDigraph_of_blockSigma
      (fun v ↦ measurable_pi_apply v) (iIndepFun_pi (X := fun _ : V(G) ↦ id)
        fun _ ↦ aemeasurable_id) S hA_supp fun _ _ _ hnd ↦ hnd
    have hp : ∀ e ∈ actEdges, P.real (A e) ≤ 1 / (ℓ : ℝ) ^ 2 := by
      intro e he; have he_act := (Finset.mem_filter.mp he).2
      obtain ⟨i, hi⟩ := hcol_surj (o.tail e) he_act.1
      obtain ⟨j, hj⟩ := hcol_surj (o.head e) he_act.2
      have hAe : A e = {ω : V(G) → Fin ℓ | ω (o.tail e) = i ∧ ω (o.head e) = j} := by
        ext ω; simp only [A, Set.mem_ofPred_eq, Prod.ext_iff, ← hi, ← hj, (hcol_inj _).eq_iff,
          eq_comm]
      rw [hAe]
      exact (uniform_pi_pair_real hℓ (fun h ↦ (o.isLink e).ne (congrArg Subtype.val h)) i j).le
    let d : ℕ := ℓ ^ 2 / 4
    have hd1 : 1 ≤ d := (Nat.le_div_iff_mul_le (by decide)).mpr (by nlinarith)
    have hdegD : ∀ e ∈ actEdges, (D.outNeighborFinsetIn actEdges e).card ≤ d := by
      intro e _
      let B (w : V(G)) (c : ℕ) : Finset E(G) := Finset.univ.filter fun f : E(G) ↦
        (o.tail f = w ∧ (τ f).1 = c ∧ (τ f).2 ∈ L' (o.head f)) ∨
        (o.head f = w ∧ (τ f).2 = c ∧ (τ f).1 ∈ L' (o.tail f))
      have hB_card : ∀ w c, c ∈ L' w → (B w c).card ≤ ℓ / 8 := fun w c hc ↦ by
        rw [← Set.ncard_coe_finset]; convert hdeg' w c hc using 2; ext f; simp [B]
      have hsub : D.outNeighborFinsetIn actEdges e ⊆
          ((L' (o.tail e)).biUnion (B (o.tail e))) ∪
          ((L' (o.head e)).biUnion (B (o.head e))) := by
        intro f hf; rw [Digraph.mem_outNeighborFinsetIn] at hf
        obtain ⟨hf_act, _, hadj⟩ := hf; have hf_t := (Finset.mem_filter.mp hf_act).2
        have hmem_B (w : V(G)) (hw : w = o.tail f ∨ w = o.head f) :
            f ∈ (L' w).biUnion (B w) := by
          rcases hw with rfl | rfl
          · exact Finset.mem_biUnion.mpr ⟨(τ f).1, hf_t.1,
              Finset.mem_filter.mpr ⟨Finset.mem_univ f, .inl ⟨rfl, rfl, hf_t.2⟩⟩⟩
          · exact Finset.mem_biUnion.mpr ⟨(τ f).2, hf_t.2,
              Finset.mem_filter.mpr ⟨Finset.mem_univ f, .inr ⟨rfl, rfl, hf_t.1⟩⟩⟩
        obtain ⟨w, hwe, hwf⟩ := Set.not_disjoint_iff.mp hadj
        have hwf' : w = o.tail f ∨ w = o.head f := by simpa [S] using hwf
        rcases (by simpa [S] using hwe : w = o.tail e ∨ w = o.head e) with rfl | rfl <;>
          [exact Finset.mem_union_left _ (hmem_B _ hwf');
            exact Finset.mem_union_right _ (hmem_B _ hwf')]
      have hbi (w : V(G)) : ((L' w).biUnion (B w)).card ≤ ℓ * (ℓ / 8) := calc
        ((L' w).biUnion (B w)).card ≤ ∑ c ∈ L' w, (B w c).card := Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ L' w, (ℓ / 8) := Finset.sum_le_sum fun c hc ↦ hB_card w c hc
        _ = ℓ * (ℓ / 8) := by simp [hL'card w]
      have h8 : 8 * (ℓ / 8) ≤ ℓ := Nat.mul_div_le ℓ 8
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        ((add_le_add (hbi _) (hbi _)).trans
          ((Nat.le_div_iff_mul_le (by decide)).mpr (by nlinarith))))
    have hcrit : 4 * (1 / (ℓ : ℝ) ^ 2) * (d : ℝ) ≤ 1 := by
      have hd_le : (d : ℝ) ≤ (ℓ : ℝ) ^ 2 / 4 := by
        rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self (ℓ ^ 2) 4
      have hℓpos : (0 : ℝ) < (ℓ : ℝ) ^ 2 := by positivity
      calc 4 * (1 / (ℓ : ℝ) ^ 2) * (d : ℝ) ≤ 4 * (1 / (ℓ : ℝ) ^ 2) * ((ℓ : ℝ) ^ 2 / 4) := by gcongr
        _ = 1 := by field_simp
    have hpos : 0 < P.real (⋂ e ∈ actEdges, (A e)ᶜ) :=
      symmetric_lovasz_local_lemma_four_mul_pos hD hd1 hp hdegD hcrit
    obtain ⟨ω, hω⟩ : (⋂ e ∈ actEdges, (A e)ᶜ).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty.mp hempty, measureReal_empty] at hpos
      exact lt_irrefl 0 hpos
    exact ⟨fun v ↦ col v (ω v), fun v ↦ hcol_mem v (ω v), fun e heq ↦ Set.mem_iInter₂.mp hω e
      (Finset.mem_filter.mpr ⟨Finset.mem_univ e, by rw [heq]; exact ⟨hcol_mem _ _, hcol_mem _ _⟩⟩)
      heq⟩

end ReedLemma

/-! ### 5. Regular Girth-5 Simple Graphs and DEKO Lower Bound -/

section RegularGirthFiveAndDEKO

open SimpleGraph

private def affinePlaneAdj (p : ℕ) : (ZMod p × ZMod p) ⊕ (ZMod p × ZMod p) →
    (ZMod p × ZMod p) ⊕ (ZMod p × ZMod p) → Prop
  | .inl (x, y), .inr (a, b) => y = a * x + b
  | .inr (a, b), .inl (x, y) => y = a * x + b
  | _, _ => False

private instance instDecidableRelAffinePlaneAdj (p : ℕ) : DecidableRel (affinePlaneAdj p)
  | .inl _, .inl _ => inferInstanceAs (Decidable False)
  | .inl u, .inr v => inferInstanceAs (Decidable (u.2 = v.1 * u.1 + v.2))
  | .inr u, .inl v => inferInstanceAs (Decidable (v.2 = u.1 * v.1 + u.2))
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

private def affinePlaneGraph (p : ℕ) : SimpleGraph ((ZMod p × ZMod p) ⊕ (ZMod p × ZMod p)) where
  Adj := affinePlaneAdj p
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> first | exact False.elim h | exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

private instance instDecidableRelAffinePlaneGraphAdj (p : ℕ) :
    DecidableRel (affinePlaneGraph p).Adj := instDecidableRelAffinePlaneAdj p

private lemma affinePlaneGraph_isRegular (p : ℕ) [NeZero p] :
    (affinePlaneGraph p).IsRegularOfDegree p := by
  classical
  intro v; rw [SimpleGraph.degree, ← Set.ncard_coe_finset, coe_neighborFinset]; cases v with
  | inl xy =>
    let f : ZMod p → (ZMod p × ZMod p) ⊕ (ZMod p × ZMod p) := fun a ↦ .inr (a, xy.2 - a * xy.1)
    have hsurj : f '' Set.univ = (affinePlaneGraph p).neighborSet (.inl xy) := by
      ext w; simp only [Set.mem_image, Set.mem_univ, true_and, mem_neighborSet, affinePlaneGraph,
        affinePlaneAdj, f]
      refine ⟨fun ⟨a, ha⟩ ↦ by subst ha; simp, fun hw ↦ ?_⟩
      cases w with | inl _ => exact False.elim hw | inr ab =>
        exact ⟨ab.1, congrArg Sum.inr (Prod.ext rfl (by rw [hw]; ring))⟩
    rw [← hsurj, Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).1),
      Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card]
  | inr ab =>
    let f : ZMod p → (ZMod p × ZMod p) ⊕ (ZMod p × ZMod p) := fun x ↦ .inl (x, ab.1 * x + ab.2)
    have hsurj : f '' Set.univ = (affinePlaneGraph p).neighborSet (.inr ab) := by
      ext w; simp only [Set.mem_image, Set.mem_univ, true_and, mem_neighborSet, affinePlaneGraph,
        affinePlaneAdj, f]
      refine ⟨fun ⟨x, hx⟩ ↦ by subst hx; simp, fun hw ↦ ?_⟩
      cases w with | inr _ => exact False.elim hw | inl xy =>
        exact ⟨xy.1, congrArg Sum.inl (Prod.ext rfl hw.symm)⟩
    rw [← hsurj, Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).1),
      Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card]

private lemma affinePlaneGraph_isBipartiteWith (p : ℕ) :
    (affinePlaneGraph p).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := by rw [Set.disjoint_left]; rintro _ ⟨_, rfl⟩ ⟨_, h⟩; exact Sum.inl_ne_inr h.symm
  mem_of_adj u v huv := by
    cases u <;> cases v <;> [exact False.elim huv; exact .inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩;
      exact .inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩; exact False.elim huv]

private lemma affinePlaneGraph_noCycleOfLengthThreeOrFour (p : ℕ) [Fact p.Prime] :
    (Graph.ofSimpleGraph (affinePlaneGraph p)).NoCycleOfLengthThreeOrFour := by
  rw [noCycleOfLengthThreeOrFour_iff_of_loopless]
  have hadj_iff {u v} : (Graph.ofSimpleGraph (affinePlaneGraph p)).Adj u v ↔
      (affinePlaneGraph p).Adj u v := Graph.ofSimpleGraph_adj_iff u v
  refine ⟨fun u v w huv huw hvw ↦ ?_, fun u v x y huv hux hvx huy hvy ↦ ?_⟩
  · rw [hadj_iff] at huv huw hvw
    cases u <;> cases v <;> cases w <;> simp [affinePlaneGraph, affinePlaneAdj] at huv huw hvw
  · rw [hadj_iff] at hux hvx huy hvy
    have hC4_alg : ∀ x₁ y₁ x₂ y₂ a₁ b₁ a₂ b₂ : ZMod p,
        y₁ = a₁ * x₁ + b₁ → y₂ = a₁ * x₂ + b₁ → y₁ = a₂ * x₁ + b₂ → y₂ = a₂ * x₂ + b₂ →
        (x₁, y₁) = (x₂, y₂) ∨ (a₁, b₁) = (a₂, b₂) := by
      intro x₁ y₁ x₂ y₂ a₁ b₁ a₂ b₂ e₁ e₂ e₃ e₄
      have hmul : (a₁ - a₂) * (x₁ - x₂) = 0 := by
        calc (a₁ - a₂) * (x₁ - x₂) = (a₁ * x₁ + b₁ - (a₁ * x₂ + b₁)) -
              (a₂ * x₁ + b₂ - (a₂ * x₂ + b₂)) := by ring
          _ = (y₁ - y₂) - (y₁ - y₂) := by rw [← e₁, ← e₂, ← e₃, ← e₄]
          _ = 0 := sub_self _
      rcases mul_eq_zero.mp hmul with ha | hx
      · right; have ha' := sub_eq_zero.mp ha
        exact Prod.ext ha' (add_left_cancel (ha' ▸ (e₁.symm.trans e₃)))
      · left; have hx' := sub_eq_zero.mp hx; exact Prod.ext hx' (by rw [e₁, e₂, hx'])
    cases u <;> cases x <;> cases v <;> cases y <;>
      first
      | exact False.elim hux | exact False.elim hvx | exact False.elim huy
      | (rename_i xy₁ ab₁ xy₂ ab₂;
          rcases hC4_alg xy₁.1 xy₁.2 xy₂.1 xy₂.2 ab₁.1 ab₁.2 ab₂.1 ab₂.2 hux hvx huy hvy with
            h | h <;> [exact (huv (congrArg Sum.inl h)).elim; exact congrArg Sum.inr h])
      | (rename_i ab₁ xy₁ ab₂ xy₂;
          rcases hC4_alg xy₁.1 xy₁.2 xy₂.1 xy₂.2 ab₁.1 ab₁.2 ab₂.1 ab₂.2 hux huy hvx hvy with
            h | h <;> [exact congrArg Sum.inl h; exact (huv (congrArg Sum.inr h)).elim])

private lemma ofSimpleGraph_mono {α : Type*} {H₁ H₂ : SimpleGraph α} (h : H₁ ≤ H₂) :
    Graph.ofSimpleGraph H₁ ≤ Graph.ofSimpleGraph H₂ where
  vertexSet_mono := Subset.rfl
  isLink_mono _ _ _ he := ⟨he.1, he.1 ▸ (SimpleGraph.mem_edgeSet H₂).mpr
    (h ((SimpleGraph.mem_edgeSet H₁).mp (he.1 ▸ he.2)))⟩

end RegularGirthFiveAndDEKO
end Graph

namespace SimpleGraph
open Graph

universe u

/-- **Existence of finite `d`-regular simple graphs of girth at least `5`**: for every `d : ℕ`,
there exists a finite nonempty vertex type `V : Type u` and a `d`-regular simple graph
`H : SimpleGraph V` with no cycles of length `3` or `4` (equivalently `(5 : ℕ∞) ≤ H.egirth`). -/
theorem exists_isRegularOfDegree_noCycleOfLengthThreeOrFour (d : ℕ) :
    ∃ (V : Type u) (_ : Fintype V) (_ : Nonempty V) (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H.IsRegularOfDegree d ∧ (Graph.ofSimpleGraph H).NoCycleOfLengthThreeOrFour := by
  classical
  obtain ⟨p, hdp, hp⟩ := Nat.exists_infinite_primes (max d 2)
  have hd_le_p : d ≤ p := (le_max_left d 2).trans hdp
  have hfact : Fact p.Prime := ⟨hp⟩
  have hnz : NeZero p := ⟨by have := (le_max_right d 2).trans hdp; omega⟩
  let V₀ := (ZMod p × ZMod p) ⊕ (ZMod p × ZMod p); let H₀ := affinePlaneGraph p
  have hcyc₀ := affinePlaneGraph_noCycleOfLengthThreeOrFour p
  have hstep : ∀ (m : ℕ) (H : SimpleGraph V₀) [H.LocallyFinite],
      H ≤ H₀ → H.IsRegularOfDegree (d + m) →
      ∃ (H' : SimpleGraph V₀) (_ : DecidableRel H'.Adj), H' ≤ H ∧ H'.IsRegularOfDegree d := by
    intro m; induction m with
    | zero => intro H _ _ hreg
              exact ⟨H, Classical.decRel H.Adj, le_rfl, fun v ↦ by convert hreg.degree_eq v⟩
    | succ m ih =>
      intro H _ hHH₀ hreg; let G := Graph.ofSimpleGraph H
      let L : Finset V(G) := Finset.univ.filter fun v : V(G) ↦ Sum.isLeft v.val
      let R : Finset V(G) := Finset.univ.filter fun v : V(G) ↦ Sum.isRight v.val
      have hbip : G.IsBipartition L R := by
        refine ⟨Finset.disjoint_left.mpr fun v hvL hvR ↦ ?_, fun v ↦ ?_, fun {e x y} he ↦ ?_⟩
        · simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at hvL hvR
          cases h : v.val <;> simp_all
        · simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and]; cases v.val <;> simp
        · have hadj : H.Adj x.val y.val := (Graph.ofSimpleGraph_adj_iff x.val y.val).mp ⟨e, he⟩
          simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases (affinePlaneGraph_isBipartiteWith p).mem_of_adj (hHH₀ hadj) with
            ⟨⟨_, hx⟩, ⟨_, hy⟩⟩ | ⟨⟨_, hx⟩, ⟨_, hy⟩⟩ <;> [left; right] <;> simp [← hx, ← hy]
      have hGreg : G.IsRegularOfDegree (d + m + 1) :=
        (isRegularOfDegree_ofSimpleGraph_iff (H := H) (k := d + m + 1)).mpr hreg
      have : Finite E(G) := inferInstance
      obtain ⟨M, hM⟩ := hbip.exists_isPerfectMatching (Nat.succ_ne_zero (d + m)) hGreg
      have hGdel := hM.isRegularOfDegree_deleteEdges hGreg
      rw [Graph.ofSimpleGraph_deleteEdges] at hGdel
      let H₁ := H.deleteEdges (Subtype.val '' M)
      let lf : H₁.LocallyFinite := fun v ↦ Fintype.ofFinite _
      have hH₁reg : @SimpleGraph.IsRegularOfDegree V₀ H₁ lf (d + m) :=
        (@isRegularOfDegree_ofSimpleGraph_iff V₀ (d + m) H₁ lf).mp hGdel
      obtain ⟨H', _, hH'le, hH'reg⟩ := ih H₁ ((H.deleteEdges_le _).trans hHH₀) hH₁reg
      exact ⟨H', inferInstance, hH'le.trans (H.deleteEdges_le _), hH'reg⟩
  obtain ⟨H, _, hHH₀, hHreg⟩ := hstep (p - d) H₀ le_rfl
    (by rw [Nat.add_sub_of_le hd_le_p]; exact affinePlaneGraph_isRegular p)
  let H' : SimpleGraph (ULift.{u} V₀) := H.comap ULift.down
  have hH'reg : H'.IsRegularOfDegree d := fun x ↦ by
    rw [← hHreg.degree_eq x.down]
    exact Finset.card_bij (fun y _ ↦ y.down) (fun y hy ↦ by simpa [H'] using hy)
      (fun _ _ _ _ h ↦ ULift.down_injective h)
      (fun y hy ↦ ⟨ULift.up y, by simpa [H'] using hy, rfl⟩)
  have hH'cyc : (Graph.ofSimpleGraph H').NoCycleOfLengthThreeOrFour := by
    obtain ⟨htri, hc4⟩ := (noCycleOfLengthThreeOrFour_iff_of_loopless
      (G := Graph.ofSimpleGraph H)).mp (hcyc₀.anti (ofSimpleGraph_mono hHH₀))
    rw [noCycleOfLengthThreeOrFour_iff_of_loopless]
    simp only [Graph.ofSimpleGraph_adj_iff, SimpleGraph.comap_adj, H'] at htri hc4 ⊢
    exact ⟨fun v x y ↦ htri v.down x.down y.down, fun u v x y huv h1 h2 h3 h4 ↦
      ULift.down_injective (hc4 u.down v.down x.down y.down
        (fun h ↦ huv (ULift.down_injective h)) h1 h2 h3 h4)⟩
  exact ⟨ULift.{u} V₀, inferInstance, ⟨ULift.up (.inl (0, 0))⟩, H', inferInstance, hH'reg, hH'cyc⟩
end SimpleGraph

namespace Graph
section RegularGirthFiveAndDEKO

private lemma real_log_lt_div_two_sq {Δ ℓ : ℕ} (hΔ : 2 ≤ Δ) (hℓ : 2 ≤ ℓ)
    (hle : (ℓ : ℝ) ≤ Real.sqrt ((Δ : ℝ) / Real.log Δ)) :
    Real.log ℓ < (Δ : ℝ) / (2 * (ℓ : ℝ) ^ 2) := by
  have hΔ1 : (1 : ℝ) < Δ := by exact_mod_cast (by omega : 1 < Δ)
  have hlog_pos : 0 < Real.log Δ := Real.log_pos hΔ1
  have hℓ_pos : (0 : ℝ) < ℓ := by positivity
  have hℓsq_le : (ℓ : ℝ) ^ 2 ≤ (Δ : ℝ) / Real.log Δ := calc
    (ℓ : ℝ) ^ 2 ≤ (Real.sqrt ((Δ : ℝ) / Real.log Δ)) ^ 2 := by gcongr
    _ = (Δ : ℝ) / Real.log Δ := Real.sq_sqrt (div_nonneg (by positivity) hlog_pos.le)
  have h4_le : (4 : ℝ) ≤ (Δ : ℝ) / Real.log Δ :=
    (by exact_mod_cast (by nlinarith : 4 ≤ ℓ ^ 2) : (4 : ℝ) ≤ (ℓ : ℝ) ^ 2).trans hℓsq_le
  have hΔ_ge_3 : 3 ≤ Δ := by
    by_contra hlt; have hΔ2 : Δ = 2 := by omega
    rw [hΔ2] at hlog_pos h4_le; norm_num at hlog_pos h4_le
    have hexp2 : (Real.exp (1 / 2 : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by
      rw [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num]
      linarith [Real.exp_one_lt_d9]
    have hexp : Real.exp (1 / 2 : ℝ) < 2 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) hexp2
    have h4' : 4 * Real.log 2 ≤ 2 := (le_div_iff₀ hlog_pos).mp h4_le
    linarith [(Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp]
  have hexp_lt : Real.exp 1 < (Δ : ℝ) :=
    (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3)).trans_le
      (by exact_mod_cast hΔ_ge_3)
  have h2logℓ : 2 * Real.log ℓ < Real.log Δ := calc
    2 * Real.log ℓ = Real.log ((ℓ : ℝ) ^ 2) := by rw [Real.log_pow]; norm_num
    _ ≤ Real.log ((Δ : ℝ) / Real.log Δ) := Real.log_le_log (by positivity) hℓsq_le
    _ = Real.log Δ - Real.log (Real.log Δ) := Real.log_div (by positivity) hlog_pos.ne'
    _ < Real.log Δ :=
        sub_lt_self _ (Real.log_pos ((Real.lt_log_iff_exp_lt (by positivity)).mpr hexp_lt))
  have hprod : 2 * (ℓ : ℝ) ^ 2 * Real.log ℓ < Δ := calc
    2 * (ℓ : ℝ) ^ 2 * Real.log ℓ = (ℓ : ℝ) ^ 2 * (2 * Real.log ℓ) := by ring
    _ < (ℓ : ℝ) ^ 2 * Real.log Δ := mul_lt_mul_of_pos_left h2logℓ (by positivity)
    _ ≤ ((Δ : ℝ) / Real.log Δ) * Real.log Δ := mul_le_mul_of_nonneg_right hℓsq_le hlog_pos.le
    _ = Δ := div_mul_cancel₀ _ hlog_pos.ne'
  exact (lt_div_iff₀ (by positivity)).mpr (by linarith)

/-- **Dvořák–Esperet–Kang–Ozeki Conflict Choosability Lower Bound**: for a nonempty finite
`Δ`-regular simple graph `H` (`2 ≤ Δ`), orientation `o` on `Graph.ofSimpleGraph H`, and
`1 ≤ ℓ ≤ √(Δ / ln Δ)`, there exists `τ` from `Finset.range ℓ × Finset.range ℓ` admitting no proper
conflict coloring from `Finset.range ℓ`. -/
theorem Orientation.exists_not_isConflictListColoring_of_isRegularOfDegree
    {V : Type*} [Finite V] [Nonempty V] {H : SimpleGraph V} [H.LocallyFinite]
    {Δ : ℕ} (hreg : H.IsRegularOfDegree Δ) (hΔ : 2 ≤ Δ)
    (o : (Graph.ofSimpleGraph H).Orientation)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hle : (ℓ : ℝ) ≤ Real.sqrt ((Δ : ℝ) / Real.log Δ)) :
    ∃ τ : E(Graph.ofSimpleGraph H) → ℕ × ℕ,
      (∀ e, (τ e).1 ∈ Finset.range ℓ ∧ (τ e).2 ∈ Finset.range ℓ) ∧
      ¬ ∃ σ, o.IsConflictListColoring τ (fun _ ↦ Finset.range ℓ) σ := by
  classical
  have := Fintype.ofFinite V
  let G := Graph.ofSimpleGraph H; have := Fintype.ofFinite E(G); have := Fintype.ofFinite V(G)
  let n : ℕ := Fintype.card V; let m : ℕ := Fintype.card E(G)
  have hn_pos : 0 < n := Fintype.card_pos
  have hVcard : Fintype.card V(G) = n := Fintype.card_congr (Equiv.Set.univ V)
  have hhand : 2 * m = n * Δ := by
    have hm_eq : m = H.edgeFinset.card := by
      change Fintype.card E(G) = H.edgeFinset.card
      rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by rw [edgeSet_ofSimpleGraph]),
        ← Set.toFinset_card]; rfl
    have hsum : n * Δ = 2 * H.edgeFinset.card := calc
      n * Δ = ∑ _v : V, Δ := by simp [n]
      _ = ∑ v : V, @SimpleGraph.degree V H v (Subtype.fintype _) :=
          Finset.sum_congr rfl fun v _ ↦ by convert (hreg.degree_eq v).symm
      _ = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
    rw [hm_eq, hsum]
  have hm_pos : 0 < m := by nlinarith
  by_cases hℓ1 : ℓ = 1
  · subst hℓ1; refine ⟨fun _ ↦ (0, 0), fun _ ↦ by simp, ?_⟩
    rintro ⟨σ, hσL, hσp⟩; obtain ⟨e₀⟩ := Fintype.card_pos_iff.mp hm_pos
    exact hσp e₀ (by simp [Finset.mem_singleton.mp (by simpa using hσL (o.tail e₀)),
      Finset.mem_singleton.mp (by simpa using hσL (o.head e₀))])
  · have hℓ2 : 2 ≤ ℓ := by omega
    let Good (σ : V(G) → Fin ℓ) : Finset (E(G) → Fin ℓ × Fin ℓ) :=
      Fintype.piFinset fun e ↦ Finset.univ.erase (σ (o.tail e), σ (o.head e))
    have hGood_card (σ : V(G) → Fin ℓ) : (Good σ).card = (ℓ ^ 2 - 1) ^ m := by
      rw [Fintype.card_piFinset]
      have hfac : ∀ e : E(G), (Finset.univ.erase (σ (o.tail e), σ (o.head e))).card = ℓ ^ 2 - 1 :=
        fun e ↦ by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin, sq]
      simp [hfac, m]
    let Bad : Finset (E(G) → Fin ℓ × Fin ℓ) := Finset.univ.biUnion Good
    have hBad_le : Bad.card ≤ ℓ ^ n * (ℓ ^ 2 - 1) ^ m := calc
      Bad.card ≤ ∑ σ : V(G) → Fin ℓ, (Good σ).card := Finset.card_biUnion_le
      _ = ℓ ^ n * (ℓ ^ 2 - 1) ^ m := by simp [hGood_card, hVcard]
    have hlt_real : ((ℓ ^ n * (ℓ ^ 2 - 1) ^ m : ℕ) : ℝ) < (((ℓ ^ 2) ^ m : ℕ) : ℝ) := by
      have hℓ_pos : (0 : ℝ) < ℓ := by positivity
      have h1_le_sq : 1 ≤ ℓ ^ 2 := by nlinarith
      have hbase_nonneg : (0 : ℝ) ≤ 1 - 1 / (ℓ : ℝ) ^ 2 := by
        rw [sub_nonneg, div_le_one (by positivity)]; exact_mod_cast h1_le_sq
      have hexp1 : 1 - 1 / (ℓ : ℝ) ^ 2 ≤ Real.exp (-(1 / (ℓ : ℝ) ^ 2)) := by
        linarith [Real.add_one_le_exp (-(1 / (ℓ : ℝ) ^ 2))]
      have hexp_bound : (1 - 1 / (ℓ : ℝ) ^ 2) ^ m ≤ Real.exp (-(m : ℝ) / (ℓ : ℝ) ^ 2) :=
        (pow_le_pow_left₀ hbase_nonneg hexp1 m).trans_eq (by
          rw [← Real.exp_natCast_mul]; exact congrArg Real.exp (by ring))
      have hlog_lt := real_log_lt_div_two_sq hΔ hℓ2 hle
      have hm_real : (m : ℝ) = (n : ℝ) * (Δ : ℝ) / 2 := by
        have h' := congrArg (Nat.cast (R := ℝ)) hhand; push_cast at h'; linarith
      have hneg : (n : ℝ) * Real.log ℓ - (m : ℝ) / (ℓ : ℝ) ^ 2 < 0 := by
        rw [hm_real, show (n : ℝ) * (Δ : ℝ) / 2 / (ℓ : ℝ) ^ 2 =
          (n : ℝ) * ((Δ : ℝ) / (2 * (ℓ : ℝ) ^ 2)) by ring]
        nlinarith [show (0 : ℝ) < n from Nat.cast_pos.mpr hn_pos]
      have hratio : (ℓ : ℝ) ^ n * (1 - 1 / (ℓ : ℝ) ^ 2) ^ m < 1 := by
        refine (mul_le_mul_of_nonneg_left hexp_bound (by positivity)).trans_lt ?_
        rw [show (ℓ : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log ℓ) by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hℓ_pos, mul_comm], ← Real.exp_add]
        exact Real.exp_lt_one_iff.mpr (by convert hneg using 1; ring)
      have hsub_cast : (((ℓ ^ 2 - 1 : ℕ) : ℝ)) = (ℓ : ℝ) ^ 2 - 1 := by
        rw [Nat.cast_sub h1_le_sq]; push_cast; ring
      push_cast; rw [hsub_cast, show ((ℓ : ℝ) ^ 2 - 1) = (ℓ : ℝ) ^ 2 * (1 - 1 / (ℓ : ℝ) ^ 2) by
        field_simp, mul_pow, ← mul_assoc, mul_comm ((ℓ : ℝ) ^ n), mul_assoc]
      exact (mul_lt_mul_of_pos_left hratio (by positivity)).trans_eq (mul_one _)
    have hBad_lt : Bad.card < (Finset.univ : Finset (E(G) → Fin ℓ × Fin ℓ)).card :=
      hBad_le.trans_lt (by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
        Fintype.card_fin, ← sq]; exact Nat.cast_lt.mp hlt_real)
    obtain ⟨τ₀, hτ₀_mem⟩ := Finset.sdiff_nonempty.mpr fun hsub ↦
      hBad_lt.not_ge (Finset.card_le_card hsub)
    refine ⟨fun e ↦ ((τ₀ e).1.val, (τ₀ e).2.val),
      fun e ↦ ⟨Finset.mem_range.mpr (τ₀ e).1.isLt, Finset.mem_range.mpr (τ₀ e).2.isLt⟩, ?_⟩
    rintro ⟨σ, hσL, hσp⟩; let σ₀ : V(G) → Fin ℓ := fun v ↦ ⟨σ v, Finset.mem_range.mp (hσL v)⟩
    have hτ₀_good : τ₀ ∈ Good σ₀ := Fintype.mem_piFinset.mpr fun e ↦ Finset.mem_erase.mpr
      ⟨fun heq ↦ hσp e (Prod.ext (congrArg (fun x : Fin ℓ × Fin ℓ ↦ x.1.val) heq)
        (congrArg (fun x : Fin ℓ × Fin ℓ ↦ x.2.val) heq)), Finset.mem_univ _⟩
    exact (Finset.mem_sdiff.mp hτ₀_mem).2 (Finset.mem_biUnion.mpr ⟨σ₀, Finset.mem_univ _, hτ₀_good⟩)

/-- For a nonempty finite `Δ`-regular simple graph `H` (`2 ≤ Δ`),
`⌊√(Δ / ln Δ)⌋ + 1 ≤ (Graph.ofSimpleGraph H).conflictChoosability`. -/
theorem natFloor_sqrt_add_one_le_conflictChoosability
    {V : Type*} [Finite V] [Nonempty V] {H : SimpleGraph V} [H.LocallyFinite]
    {Δ : ℕ} (hreg : H.IsRegularOfDegree Δ) (hΔ : 2 ≤ Δ) :
    ((Nat.floor (Real.sqrt ((Δ : ℝ) / Real.log Δ)) + 1 : ℕ) : ℕ∞) ≤
      (Graph.ofSimpleGraph H).conflictChoosability := by
  rw [conflictChoosability_def]; refine le_iInf₂ fun k hk ↦ ?_; by_contra hlt
  have hkle : k ≤ Nat.floor (Real.sqrt ((Δ : ℝ) / Real.log Δ)) :=
    Nat.lt_succ_iff.mp (ENat.natCast_lt_natCast.mp (lt_of_not_ge hlt))
  have h1_lt_sqrt : (1 : ℝ) < Real.sqrt ((Δ : ℝ) / Real.log Δ) := by
    have hΔ1 : (1 : ℝ) < Δ := by exact_mod_cast (by omega : 1 < Δ)
    have hlog_pos : 0 < Real.log Δ := Real.log_pos hΔ1
    have hlog_lt : Real.log Δ < Δ :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans_lt (sub_one_lt (Δ : ℝ))
    exact Real.lt_sqrt_of_sq_lt (by simpa using (one_lt_div hlog_pos).mpr hlog_lt)
  let ℓ := Nat.floor (Real.sqrt ((Δ : ℝ) / Real.log Δ))
  obtain ⟨τ, _, hno⟩ := Orientation.exists_not_isConflictListColoring_of_isRegularOfDegree
    hreg hΔ (Orientation.ofEdgeEnds _) (Nat.le_floor (by exact_mod_cast h1_lt_sqrt.le))
    (Nat.floor_le (Real.sqrt_nonneg _))
  exact hno (Orientation.IsConflictListColorable.mono hkle (hk (Orientation.ofEdgeEnds _))
    τ (fun _ ↦ Finset.range ℓ) (fun _ ↦ Finset.card_range ℓ))

/-- Every `k` for which `(Graph.ofSimpleGraph H)` is `k`-conflict list colorable satisfies
`√(Δ / ln Δ) < k` when `H` is nonempty finite `Δ`-regular (`2 ≤ Δ`). -/
theorem sqrt_div_log_lt_of_isConflictListColorable
    {V : Type*} [Finite V] [Nonempty V] {H : SimpleGraph V} [H.LocallyFinite]
    {Δ : ℕ} (hreg : H.IsRegularOfDegree Δ) (hΔ : 2 ≤ Δ) {k : ℕ}
    (hk : (Graph.ofSimpleGraph H).IsConflictListColorable k) :
    Real.sqrt ((Δ : ℝ) / Real.log Δ) < k := by
  have hle : Nat.floor (Real.sqrt ((Δ : ℝ) / Real.log Δ)) + 1 ≤ k := by
    exact_mod_cast (natFloor_sqrt_add_one_le_conflictChoosability hreg hΔ).trans
      (conflictChoosability_le_of_isConflictListColorable hk)
  exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hle)

/-- On a nonempty finite `Δ`-regular simple graph `H` (`2 ≤ Δ`), `conflictChoosability` is finite
and strictly exceeds `√(Δ / ln Δ)`. -/
theorem sqrt_div_log_lt_toNat_conflictChoosability
    {V : Type*} [Finite V] [Nonempty V] {H : SimpleGraph V} [H.LocallyFinite]
    {Δ : ℕ} (hreg : H.IsRegularOfDegree Δ) (hΔ : 2 ≤ Δ) :
    (Graph.ofSimpleGraph H).conflictChoosability < ⊤ ∧
    Real.sqrt ((Δ : ℝ) / Real.log Δ) < ((Graph.ofSimpleGraph H).conflictChoosability).toNat := by
  classical
  have := Fintype.ofFinite V; let G := Graph.ofSimpleGraph H
  have hlt : G.maxDegree < Δ + 1 := by
    rw [maxDegree_ofSimpleGraph]
    exact (H.maxDegree_le_of_forall_degree_le Δ fun v ↦
      le_of_eq (by convert hreg.degree_eq v)).trans_lt (Nat.lt_succ_self Δ)
  have hfin : G.conflictChoosability ≤ (Δ + 1 : ℕ) :=
    conflictChoosability_le_of_isConflictListColorable (isConflictListColorable_of_maxDegree_lt hlt)
  have hne_top : G.conflictChoosability ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hfin
  have hle : ((Nat.floor (Real.sqrt ((Δ : ℝ) / Real.log Δ)) + 1 : ℕ) : ℕ∞) ≤
      (G.conflictChoosability.toNat : ℕ∞) := by
    rw [ENat.natCast_toNat hne_top]; exact natFloor_sqrt_add_one_le_conflictChoosability hreg hΔ
  exact ⟨lt_top_iff_ne_top.mpr hne_top,
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (ENat.natCast_le_natCast.mp hle))⟩

end RegularGirthFiveAndDEKO

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive and negative separation witness on the `4`-edge banana multigraph:
`G = Graph.banana false true Set.univ` has no `3`- or `4`-cycles, `maxDegree = 4`, is `2`-adaptable
list colorable (and not `1`-adaptable), yet fails `2`-conflict list colorability with an explicit
orientation and labeling of conflict degree `2`. -/
theorem banana_noCycle_maxDegree_adaptable_vs_conflict :
    let G : Graph Bool (Fin 2 × Fin 2) := Graph.banana false true Set.univ
    G.NoCycleOfLengthThreeOrFour ∧ G.maxDegree = 4 ∧ G.IsAdaptableListColorable 2 ∧
    ¬ G.IsAdaptableListColorable 1 ∧ ¬ G.IsConflictListColorable 2 ∧
    ∃ (o : G.Orientation) (τ : E(G) → ℕ × ℕ), o.conflictDegree τ = 2 ∧
      ¬ ∃ σ, o.IsConflictListColoring τ (fun _ ↦ Finset.range 2) σ := by
  let G : Graph Bool (Fin 2 × Fin 2) := Graph.banana false true Set.univ
  have hwitness : ∃ (o : G.Orientation) (τ : E(G) → ℕ × ℕ), o.conflictDegree τ = 2 ∧
      ¬ ∃ σ, o.IsConflictListColoring τ (fun _ ↦ Finset.range 2) σ := by
    let o : G.Orientation := ⟨fun _ ↦ ⟨false, by dsimp [G]; simp⟩,
      fun _ ↦ ⟨true, by dsimp [G]; simp⟩, fun _ ↦ by dsimp [G]; simp⟩
    let τ : E(G) → ℕ × ℕ := fun e ↦ (e.val.1.val, e.val.2.val)
    refine ⟨o, τ, le_antisymm ?_ ?_, ?_⟩
    · rw [o.conflictDegree_le_iff]; intro c u v; rw [o.pairConflictDegree_def]
      let f : Fin 2 → E(G) := fun b ↦
        if u.val = false then ⟨(⟨c % 2, Nat.mod_lt c (by decide)⟩, b), Set.mem_univ _⟩
        else ⟨(b, ⟨c % 2, Nat.mod_lt c (by decide)⟩), Set.mem_univ _⟩
      have hsub : {e : E(G) | (o.tail e = u ∧ o.head e = v ∧ (τ e).1 = c) ∨
          (o.tail e = v ∧ o.head e = u ∧ (τ e).2 = c)} ⊆ Set.range f := by
        rintro ⟨⟨a, b⟩, _⟩ (⟨ht, _, hc⟩ | ⟨_, hh, hc⟩)
        · have hu : u.val = false := congrArg Subtype.val ht.symm
          have ha : c = a.val := hc.symm
          refine ⟨b, ?_⟩; dsimp only [f]; split_ifs
          exact Subtype.ext (Prod.ext (Fin.ext (by simp [ha, Nat.mod_eq_of_lt a.isLt])) rfl)
        · have hu : u.val = true := congrArg Subtype.val hh.symm
          have hb : c = b.val := hc.symm
          refine ⟨a, ?_⟩; dsimp only [f]; split_ifs with h'
          · exact Bool.noConfusion (hu.symm.trans h')
          · exact Subtype.ext (Prod.ext rfl (Fin.ext (by simp [hb, Nat.mod_eq_of_lt b.isLt])))
      have hcard_range : (Set.range f).ncard ≤ 2 := by
        rw [← Set.image_univ]; exact (Set.ncard_image_le).trans
          (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin])
      exact (Set.ncard_le_ncard hsub (Set.finite_range f)).trans hcard_range
    · refine le_trans ?_ (o.pairConflictDegree_le_conflictDegree τ 0
        ⟨false, by dsimp [G]; simp⟩ ⟨true, by dsimp [G]; simp⟩)
      rw [o.pairConflictDegree_def]; let f : Fin 2 → E(G) := fun b ↦ ⟨(0, b), Set.mem_univ _⟩
      have hsub : Set.range f ⊆ {e : E(G) | (o.tail e = ⟨false, by dsimp [G]; simp⟩ ∧
          o.head e = ⟨true, by dsimp [G]; simp⟩ ∧ (τ e).1 = 0) ∨
          (o.tail e = ⟨true, by dsimp [G]; simp⟩ ∧ o.head e = ⟨false, by dsimp [G]; simp⟩ ∧
            (τ e).2 = 0)} := by rintro _ ⟨b, rfl⟩; left; exact ⟨rfl, rfl, by simp [τ, f]⟩
      calc 2 = (Set.univ : Set (Fin 2)).ncard := by
            rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
        _ = (Set.range f).ncard := by rw [← Set.image_univ, Set.ncard_image_of_injective _
            (fun _ _ h ↦ congrArg (fun x : E(G) ↦ x.val.2) h)]
        _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
    · rintro ⟨σ, hσL, hσp⟩
      exact hσp ⟨(⟨σ ⟨false, by dsimp [G]; simp⟩, Finset.mem_range.mp (hσL _)⟩,
        ⟨σ ⟨true, by dsimp [G]; simp⟩, Finset.mem_range.mp (hσL _)⟩), Set.mem_univ _⟩ rfl
  refine ⟨noCycleOfLengthThreeOrFour_banana false true Set.univ, ?_, ?_, ?_, ?_, hwitness⟩
  · rw [maxDegree_banana Bool.false_ne_true Set.finite_univ, Set.ncard_univ,
      Nat.card_eq_fintype_card]; decide
  · intro τ L hL; let u : V(G) := ⟨false, by simp [G]⟩; let v : V(G) := ⟨true, by simp [G]⟩
    obtain ⟨a₁, ha₁, _, _, _⟩ := Finset.one_lt_card.mp (by rw [hL u]; decide : 1 < (L u).card)
    obtain ⟨a₂, ha₂, b₂, hb₂, hab₂⟩ :=
      Finset.one_lt_card.mp (by rw [hL v]; decide : 1 < (L v).card)
    let c₂ : ℕ := if a₂ = a₁ then b₂ else a₂
    have hc₂_mem : c₂ ∈ L v := by dsimp [c₂]; split_ifs <;> assumption
    have hc_ne : a₁ ≠ c₂ := by dsimp [c₂]; split_ifs with h <;> [exact h ▸ hab₂; exact Ne.symm h]
    let σ : V(G) → ℕ := fun x ↦ if x.val = false then a₁ else c₂
    refine ⟨σ, fun x ↦ ?_, fun e x y hlink ⟨hx, hy⟩ ↦ ?_⟩
    · cases hx' : x.val
      · have : x = u := Subtype.ext hx'; subst this; simpa [σ, hx'] using ha₁
      · have : x = v := Subtype.ext hx'; subst this; simpa [σ, hx'] using hc₂_mem
    · simp only [banana_isLink] at hlink; rcases hlink.2 with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
      · exact hc_ne (by simpa [σ, hx', hy'] using hx.trans hy.symm)
      · exact hc_ne (by simpa [σ, hx', hy'] using hy.trans hx.symm)
  · intro h1; obtain ⟨σ, hσL, hσp⟩ := h1 (fun _ ↦ 0) (fun _ ↦ {0}) (fun _ ↦ by simp)
    let u : V(G) := ⟨false, by simp [G]⟩; let v : V(G) := ⟨true, by simp [G]⟩
    exact hσp ⟨(0, 0), Set.mem_univ _⟩ u v (by simp [u, v])
      ⟨Finset.mem_singleton.mp (hσL u), Finset.mem_singleton.mp (hσL v)⟩
  · intro h2; obtain ⟨o, τ, _, hno⟩ := hwitness
    exact hno (h2 o τ (fun _ ↦ Finset.range 2) (fun _ ↦ Finset.card_range 2))

/-- Positive and negative cycle-exclusion witnesses on finite simple graphs: `C_5` has no `3`- or
`4`-cycles, while `K_3` and `C_4` both fail `NoCycleOfLengthThreeOrFour`. -/
theorem cycleGraph_five_noCycleOfLengthThreeOrFour :
    (Graph.ofSimpleGraph (SimpleGraph.cycleGraph 5)).NoCycleOfLengthThreeOrFour ∧
    (Graph.ofSimpleGraph (SimpleGraph.cycleGraph 5)).maxDegree = 2 ∧
    ¬ (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).NoCycleOfLengthThreeOrFour ∧
    ¬ (Graph.ofSimpleGraph (SimpleGraph.cycleGraph 4)).NoCycleOfLengthThreeOrFour := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [noCycleOfLengthThreeOrFour_iff_of_loopless]
    have hadj : ∀ u v : Fin 5,
        (Graph.ofSimpleGraph (SimpleGraph.cycleGraph 5)).Adj u v ↔ u - v = 1 ∨ v - u = 1 :=
      fun u v ↦ (Graph.ofSimpleGraph_adj_iff u v).trans SimpleGraph.cycleGraph_adj
    have htri : ∀ u v w : Fin 5, ¬ ((u - v = 1 ∨ v - u = 1) ∧
        (u - w = 1 ∨ w - u = 1) ∧ (v - w = 1 ∨ w - v = 1)) := by decide
    have hc4 : ∀ u v x y : Fin 5, u ≠ v →
        (u - x = 1 ∨ x - u = 1) → (v - x = 1 ∨ x - v = 1) →
        (u - y = 1 ∨ y - u = 1) → (v - y = 1 ∨ y - v = 1) → x = y := by
      have h0 : ∀ v x y : Fin 5, 0 ≠ v →
          (0 - x = 1 ∨ x - 0 = 1) → (v - x = 1 ∨ x - v = 1) →
          (0 - y = 1 ∨ y - 0 = 1) → (v - y = 1 ∨ y - v = 1) → x = y := by decide
      intro u v x y huv hux hvx huy hvy
      have hshift (a b : Fin 5) (h : a - b = 1 ∨ b - a = 1) :
          (a - u) - (b - u) = 1 ∨ (b - u) - (a - u) = 1 := by
        simpa [sub_sub_sub_cancel_right] using h
      exact sub_left_inj.mp (h0 (v - u) (x - u) (y - u)
        (fun h ↦ huv (sub_eq_zero.mp h.symm).symm)
        (by simpa [sub_self] using hshift u x hux) (hshift v x hvx)
        (by simpa [sub_self] using hshift u y huy) (hshift v y hvy))
    exact ⟨fun v x y hvx hvy hxy ↦
      htri v x y ⟨(hadj v x).mp hvx, (hadj v y).mp hvy, (hadj x y).mp hxy⟩,
      fun u v x y huv hux hvx huy hvy ↦
        hc4 u v x y huv ((hadj u x).mp hux) ((hadj v x).mp hvx) ((hadj u y).mp huy)
          ((hadj v y).mp hvy)⟩
  · rw [maxDegree_ofSimpleGraph]
    refine le_antisymm (SimpleGraph.maxDegree_le_of_forall_degree_le _ 2 fun v ↦ by
      rw [SimpleGraph.cycleGraph_degree_three_le]) ?_
    calc 2 = (SimpleGraph.cycleGraph 5).degree 0 := (SimpleGraph.cycleGraph_degree_three_le).symm
      _ ≤ (SimpleGraph.cycleGraph 5).maxDegree := SimpleGraph.degree_le_maxDegree _ 0
  · exact fun h ↦
      let mk (a b : Fin 3) (hab : a ≠ b) := (Graph.ofSimpleGraph_adj_iff a b).mpr hab
      h.not_adj_of_adj (mk 0 1 (by decide)) (mk 0 2 (by decide)) (mk 1 2 (by decide))
  · exact fun h ↦
      let mk (a b : Fin 4) (h' : (SimpleGraph.cycleGraph 4).Adj a b) :=
        (Graph.ofSimpleGraph_adj_iff a b).mpr h'
      (by decide : (1 : Fin 4) ≠ 3) (h.eq_of_adj_of_adj (u := (0 : Fin 4)) (v := 2) (x := 1)
        (y := 3) (by decide) (mk 0 1 (by decide)) (mk 2 1 (by decide)) (mk 0 3 (by decide))
        (mk 2 3 (by decide)))

/-- Positive non-vacuity witness for Reed's conflict local lemma on `SimpleGraph.cycleGraph 5`
with lists of size `16`: each vertex has degree `2 = 16 / 8`, so every pair labeling `τ` admits a
proper conflict list coloring. -/
theorem Orientation.reed_lemma_positive_witness :
    let G := Graph.ofSimpleGraph (SimpleGraph.cycleGraph 5)
    let o : G.Orientation := Orientation.ofEdgeEnds G
    ∀ τ : E(G) → ℕ × ℕ, ∃ σ, o.IsConflictListColoring τ (fun _ ↦ Finset.range 16) σ := by
  classical
  intro G o τ; have := Fintype.ofFinite E(G)
  refine o.exists_isConflictListColoring_of_pair_le_div_eight τ (fun _ ↦ Finset.range 16)
    (by decide : 0 < 16) (fun _ ↦ (Finset.card_range 16).ge) fun v c _ ↦ ?_
  have hsub : {e : E(G) | (o.tail e = v ∧ (τ e).1 = c ∧ (τ e).2 ∈ Finset.range 16) ∨
      (o.head e = v ∧ (τ e).2 = c ∧ (τ e).1 ∈ Finset.range 16)} ⊆
      (↑(Finset.univ.filter fun e : E(G) ↦ G.Inc e.val v.val) : Set E(G)) := by
    rintro e (⟨ht, _, _⟩ | ⟨hh, _, _⟩) <;>
      [simpa using ht ▸ (o.isLink e).inc_left; simpa using hh ▸ (o.isLink e).inc_right]
  refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
  rw [Set.ncard_coe_finset, card_filter_inc_eq_degree (G := G) v.val, Graph.degree_ofSimpleGraph,
    SimpleGraph.cycleGraph_degree_three_le]

/-- Sharpness counterexample showing looplessness is essential in Reed's conflict local lemma: on
the `8`-loop bouquet at one vertex with list `Finset.range 8` and `τ e = (e, e)`, every `(v, c)`
sees at most `1 = 8 / 8` bad loop, yet no proper conflict coloring exists. -/
theorem Orientation.exists_not_isConflictListColoring_bouquet_counterexample :
    let G : Graph Unit ℕ := Graph.bouquet () (Finset.range 8 : Set ℕ)
    let o : G.Orientation := Orientation.ofEdgeEnds G
    let τ : E(G) → ℕ × ℕ := fun e ↦ (e.val, e.val)
    let L : V(G) → Finset ℕ := fun _ ↦ Finset.range 8
    (∀ v, 8 ≤ #(L v)) ∧ (∀ v c, c ∈ L v → ({e : E(G) |
      (o.tail e = v ∧ (τ e).1 = c ∧ (τ e).2 ∈ L (o.head e)) ∨
      (o.head e = v ∧ (τ e).2 = c ∧ (τ e).1 ∈ L (o.tail e))} : Set E(G)).ncard ≤ 8 / 8) ∧
    ¬ ∃ σ : V(G) → ℕ, o.IsConflictListColoring τ L σ := by
  intro G o τ L; refine ⟨fun _ ↦ (Finset.card_range 8).ge, fun v c _ ↦ ?_, ?_⟩
  · have hsub : ({e : E(G) | (o.tail e = v ∧ (τ e).1 = c ∧ (τ e).2 ∈ L (o.head e)) ∨
        (o.head e = v ∧ (τ e).2 = c ∧ (τ e).1 ∈ L (o.tail e))} : Set E(G)).Subsingleton := by
      intro e₁ he₁ e₂ he₂
      have hc₁ : e₁.val = c := by rcases he₁ with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact h
      have hc₂ : e₂.val = c := by rcases he₂ with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact h
      exact Subtype.ext (hc₁.trans hc₂.symm)
    exact ((Set.ncard_le_one hsub.finite).mpr hsub).trans (by decide : 1 ≤ 8 / 8)
  · rintro ⟨σ, hσL, hσp⟩; let v : V(G) := ⟨(), by simp [G]⟩
    have hv_eq : ∀ w : V(G), w = v := fun w ↦ Subtype.ext (Subsingleton.elim w.val v.val)
    exact hσp ⟨σ v, by simp [G, Finset.mem_range.mp (hσL v)]⟩ (by simp [τ, hv_eq])

/-- Sharpness counterexample showing `0 < ℓ` is essential in Reed's conflict local lemma: on the
edgeless singleton graph with empty list (`ℓ = 0`), the `≤ 0 / 8` hypothesis holds vacuously, yet
no coloring exists. -/
theorem Orientation.exists_not_isConflictListColoring_zero_list_counterexample :
    let G : Graph Unit ℕ := Graph.noEdge {()} ℕ; let o : G.Orientation := Orientation.ofEdgeEnds G
    let τ : E(G) → ℕ × ℕ := fun _ ↦ (0, 0); let L : V(G) → Finset ℕ := fun _ ↦ ∅
    G.Loopless ∧ (∀ v, 0 ≤ #(L v)) ∧ (∀ v c, c ∈ L v → ({e : E(G) |
      (o.tail e = v ∧ (τ e).1 = c ∧ (τ e).2 ∈ L (o.head e)) ∨
      (o.head e = v ∧ (τ e).2 = c ∧ (τ e).1 ∈ L (o.tail e))} : Set E(G)).ncard ≤ 0 / 8) ∧
    ¬ ∃ σ : V(G) → ℕ, o.IsConflictListColoring τ L σ := by
  intro G o τ L
  refine ⟨inferInstance, fun _ ↦ Nat.zero_le _, fun _ _ hc ↦ (Finset.notMem_empty _ hc).elim, ?_⟩
  rintro ⟨σ, hσL, _⟩; exact Finset.notMem_empty _ (hσL ⟨(), by simp [G]⟩)

end Witnesses

end Graph
