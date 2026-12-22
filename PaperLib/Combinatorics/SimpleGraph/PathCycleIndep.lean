module

public import PaperLib.Combinatorics.ExtremalGraphTheory.MaximalIndepCount
public import PaperLib.Combinatorics.SimpleGraph.RegularIndependentSet.PartitionFunction
public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Merrifield–Simmons Indices of Paths, Cycles, and Maximum-Degree-Two Graphs

This module develops the exact enumeration of independent sets (the Merrifield–Simmons index
`SimpleGraph.merrifieldSimmonsIndex`) for connected components, paths, cycles, and finite graphs
of maximum degree at most `2`, together with the companion exponential upper bounds on Lucas and
Fibonacci numbers:

1. **Connected-component factorization and vertex-deletion recurrence**:
   `G.merrifieldSimmonsIndex = ∏ c : G.ConnectedComponent, (G.induce c.supp).merrifieldSimmonsIndex`
   and the exact vertex recurrence `i(G) = i(G - v) + i(G - N[v])`.
2. **Exact Fibonacci and Lucas formulas on paths and cycles**:
   `(pathGraph n).merrifieldSimmonsIndex = Nat.fib (n + 2)` for all `n : ℕ`, and
   `(cycleGraph n).merrifieldSimmonsIndex = Nat.lucas n` for all `n ≥ 2` (failing at `n = 1`
   where `i(C₁) = 2 ≠ 1 = L₁`).
3. **Degree-deficit sums and `Δ(G) ≤ 2` component classification**:
   `∑ v : Fin n, (2 - (pathGraph n).degree v) = 2` for `n ≥ 1`,
   `∑ v : Fin n, (2 - (cycleGraph n).degree v) = 0` for `n ≥ 3`, and the classification of
   finite connected graphs with `∀ v, G.degree v ≤ 2` into paths (with Fibonacci count) and
   cycles (with Lucas count).
4. **Lucas and Fibonacci exponential upper bounds**:
   `Nat.lucas n ^ 4 ≤ 7 ^ n` and `(Nat.lucas n : ℝ) ≤ 7 ^ (n / 4)` for `n ≥ 1, n ≠ 2`
   (failing at `n = 2` where `L₂⁴ = 81 > 49 = 7²`), the product bound over finite index sets,
   `Nat.fib (n + 2) ^ 4 ≤ 16 * 7 ^ (n - 1)`, and `(Nat.fib (n + 2) : ℝ) ≤ 2 * 7 ^ ((n - 1) / 4)`
   for `n ≥ 1`.

## Main declarations

* `SimpleGraph.merrifieldSimmonsIndex_eq_prod_connectedComponent`,
  `SimpleGraph.card_filter_notMem_indepFinsets`,
  `SimpleGraph.card_filter_mem_indepFinsets`,
  `SimpleGraph.merrifieldSimmonsIndex_eq_add_induce_compl`.
* `SimpleGraph.merrifieldSimmonsIndex_pathGraph`,
  `SimpleGraph.merrifieldSimmonsIndex_cycleGraph`,
  `SimpleGraph.merrifieldSimmonsIndex_cycleGraph_one`,
  `SimpleGraph.merrifieldSimmonsIndex_cycleGraph_one_ne_lucas`.
* `SimpleGraph.degree_pathGraph_le_two`,
  `SimpleGraph.sum_two_sub_degree_pathGraph`,
  `SimpleGraph.sum_two_sub_degree_cycleGraph`,
  `SimpleGraph.Connected.merrifieldSimmonsIndex_of_degree_le_two`.
* `Nat.lucas_pow_four_le_seven_pow`,
  `Real.lucas_le_rpow_seven_div_four`,
  `Real.prod_lucas_le_rpow_seven_div_four`,
  `Nat.fib_add_two_pow_four_le`,
  `Real.fib_add_two_le_two_mul_rpow_seven`.
* Concrete witnesses: `SimpleGraph.merrifieldSimmonsIndex_pathGraph_four`,
  `SimpleGraph.merrifieldSimmonsIndex_cycleGraph_four`,
  `Nat.lucas_two_pow_four_gt_seven_sq`,
  `Nat.lucas_four_pow_four_eq_seven_pow_four`,
  `Nat.fib_three_pow_four_eq_sixteen`.

## References

* Yuval Amit, Lucas Chen, Christopher Housholder, Joshua Im, Joshua Khan, et al., *Product and
  Quotient Set Dominance in Finite Groups*, arXiv:2610.12912 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Connected-Component Factorization and Vertex-Deletion Recurrence -/

section FactorizationAndDeletion

variable {V : Type*}

private lemma merrifieldSimmonsIndex_induce_congr {V : Type*} (G : SimpleGraph V)
    {s t : Set V} [insts : Fintype s] [instt : Fintype t] (h : s = t) :
    (G.induce s).merrifieldSimmonsIndex = (G.induce t).merrifieldSimmonsIndex := by
  subst h
  rw [Subsingleton.elim insts instt]

/-- Connected-component factorization: the Merrifield–Simmons index of a finite graph equals the
product of the Merrifield–Simmons indices of its connected components. -/
theorem merrifieldSimmonsIndex_eq_prod_connectedComponent [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c.supp] :
    G.merrifieldSimmonsIndex =
      ∏ c : G.ConnectedComponent, (G.induce c.supp).merrifieldSimmonsIndex := by
  classical
  simp only [merrifieldSimmonsIndex_def]
  rw [← Fintype.card_piFinset]
  refine Finset.card_bij
    (fun S _ c ↦ S.preimage (Subtype.val : c.supp → V) Subtype.val_injective.injOn) ?_ ?_ ?_
  · intro S hS
    have hSind := (G.mem_indepFinsets S).mp hS
    refine Fintype.mem_piFinset.mpr fun c ↦ ((G.induce c.supp).mem_indepFinsets _).mpr ?_
    intro a ha b hb hab hadj
    exact hSind (by simpa using ha) (by simpa using hb) (Subtype.coe_ne_coe.mpr hab) hadj
  · intro S₁ _ S₂ _ heq
    ext v
    simpa using Finset.ext_iff.mp (congrFun heq (G.connectedComponentMk v))
      ⟨v, ConnectedComponent.connectedComponentMk_mem⟩
  · intro f hf
    have hfc := Fintype.mem_piFinset.mp hf
    let S : Finset V := Finset.univ.biUnion fun c : G.ConnectedComponent ↦
      (f c).map (Function.Embedding.subtype _)
    have hmemS : ∀ v : V, v ∈ S ↔
        ⟨v, ConnectedComponent.connectedComponentMk_mem⟩ ∈ f (G.connectedComponentMk v) := by
      intro v
      simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right]
      refine ⟨fun ⟨c, hvc, hmem⟩ ↦ ?_, fun h ↦
        ⟨G.connectedComponentMk v, ConnectedComponent.connectedComponentMk_mem, h⟩⟩
      have hceq : c = G.connectedComponentMk v := ((c.mem_supp_iff v).mp hvc).symm
      subst hceq
      exact hmem
    have hcast : ∀ {c₁ c₂ : G.ConnectedComponent} (hc : c₁ = c₂) (v : V) (hv₁ : v ∈ c₁.supp)
        (hv₂ : v ∈ c₂.supp), (⟨v, hv₁⟩ : c₁.supp) ∈ f c₁ ↔ (⟨v, hv₂⟩ : c₂.supp) ∈ f c₂ := by
      rintro c₁ _ rfl _ _ _
      rfl
    refine ⟨S, (G.mem_indepFinsets S).mpr ?_, ?_⟩
    · intro a ha b hb hab hadj
      have hcomp : G.connectedComponentMk a = G.connectedComponentMk b :=
        ConnectedComponent.sound hadj.reachable
      have ha' := (hmemS a).mp ha
      have hb' : ⟨b, by rw [ConnectedComponent.mem_supp_iff, hcomp]⟩ ∈
          f (G.connectedComponentMk a) :=
        (hcast hcomp.symm b ConnectedComponent.connectedComponentMk_mem _).mp ((hmemS b).mp hb)
      have hind := ((G.induce (G.connectedComponentMk a).supp).mem_indepFinsets _).mp
        (hfc (G.connectedComponentMk a))
      exact hind ha' hb' (by simpa using hab) hadj
    · funext c
      ext x
      have hceq : G.connectedComponentMk x.val = c := (c.mem_supp_iff x.val).mp x.property
      simp only [Finset.mem_preimage, hmemS]
      exact hcast hceq x.val ConnectedComponent.connectedComponentMk_mem x.property

/-- The independent sets of `G` avoiding a vertex `v` are in bijection with the independent sets
of the induced subgraph `G.induce {v}ᶜ`. -/
theorem card_filter_notMem_indepFinsets [Fintype V] (G : SimpleGraph V) (v : V)
    [DecidablePred fun I : Finset V ↦ v ∉ I] [inst : Fintype ({v}ᶜ : Set V)] :
    (G.indepFinsets.filter fun I ↦ v ∉ I).card =
      (G.induce ({v}ᶜ : Set V)).merrifieldSimmonsIndex := by
  classical
  rw [merrifieldSimmonsIndex_def]
  refine Finset.card_bij
    (fun I _ ↦ I.preimage (Subtype.val : ↥({v}ᶜ : Set V) → V) Subtype.val_injective.injOn)
    ?_ ?_ ?_
  · intro I hI
    rcases Finset.mem_filter.mp hI with ⟨hIind, _⟩
    rw [mem_indepFinsets] at hIind ⊢
    intro a ha b hb hab hadj
    exact hIind (by simpa using ha) (by simpa using hb) (Subtype.coe_ne_coe.mpr hab) hadj
  · intro I₁ hI₁ I₂ hI₂ heq
    have hv₁ := (Finset.mem_filter.mp hI₁).2
    have hv₂ := (Finset.mem_filter.mp hI₂).2
    ext x
    by_cases hx : x = v
    · subst hx; simp [hv₁, hv₂]
    · simpa using Finset.ext_iff.mp heq ⟨x, hx⟩
  · intro T hT
    rw [mem_indepFinsets] at hT
    refine ⟨T.map (Function.Embedding.subtype _), Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [mem_indepFinsets]
      intro a ha b hb hab hadj
      simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image,
        Finset.mem_coe, Subtype.exists, exists_and_right, exists_eq_right] at ha hb
      rcases ha with ⟨_, haT⟩
      rcases hb with ⟨_, hbT⟩
      exact hT haT hbT (by simpa using hab) hadj
    · simp
    · ext x
      simp only [Finset.mem_preimage, Finset.mem_map, Function.Embedding.coe_subtype,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨x.property, h⟩⟩

/-- The independent sets of `G` containing a vertex `v` are in bijection with the independent
sets of the induced subgraph `G.induce (G.closedNeighborSet v)ᶜ`. -/
theorem card_filter_mem_indepFinsets [Fintype V] (G : SimpleGraph V) (v : V)
    [DecidablePred fun I : Finset V ↦ v ∈ I]
    [inst : Fintype ((G.closedNeighborSet v)ᶜ : Set V)] :
    (G.indepFinsets.filter fun I ↦ v ∈ I).card =
      (G.induce (G.closedNeighborSet v)ᶜ).merrifieldSimmonsIndex := by
  classical
  rw [merrifieldSimmonsIndex_def]
  refine Finset.card_bij
    (fun I _ ↦ I.preimage (Subtype.val : ↥((G.closedNeighborSet v)ᶜ) → V)
      Subtype.val_injective.injOn) ?_ ?_ ?_
  · intro I hI
    rcases Finset.mem_filter.mp hI with ⟨hIind, _⟩
    rw [mem_indepFinsets] at hIind ⊢
    intro a ha b hb hab hadj
    exact hIind (by simpa using ha) (by simpa using hb) (Subtype.coe_ne_coe.mpr hab) hadj
  · intro I₁ hI₁ I₂ hI₂ heq
    rcases Finset.mem_filter.mp hI₁ with ⟨hI₁ind, hv₁⟩
    rcases Finset.mem_filter.mp hI₂ with ⟨hI₂ind, hv₂⟩
    rw [mem_indepFinsets] at hI₁ind hI₂ind
    ext x
    by_cases hx : x ∈ G.closedNeighborSet v
    · rcases (G.mem_closedNeighborSet v x).mp hx with rfl | hadj
      · simp [hv₁, hv₂]
      · exact ⟨fun h₁ ↦ (hI₁ind hv₁ h₁ hadj.ne hadj).elim,
          fun h₂ ↦ (hI₂ind hv₂ h₂ hadj.ne hadj).elim⟩
    · simpa using Finset.ext_iff.mp heq ⟨x, hx⟩
  · intro T hT
    rw [mem_indepFinsets] at hT
    let I : Finset V := insert v (T.map (Function.Embedding.subtype _))
    refine ⟨I, Finset.mem_filter.mpr ⟨(G.mem_indepFinsets I).mpr ?_, Finset.mem_insert_self v _⟩,
      ?_⟩
    · intro a ha b hb hab hadj
      simp only [I, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_map,
        Function.Embedding.coe_subtype] at ha hb
      rcases ha with rfl | ⟨a', ha'T, rfl⟩ <;> rcases hb with rfl | ⟨b', hb'T, rfl⟩
      · exact hab rfl
      · exact b'.property ((G.mem_closedNeighborSet a b'.val).mpr (Or.inr hadj))
      · exact a'.property ((G.mem_closedNeighborSet b a'.val).mpr (Or.inr hadj.symm))
      · exact hT ha'T hb'T (Subtype.coe_ne_coe.mp hab) hadj
    · ext x
      simp only [I, Finset.mem_preimage, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right,
        x.property, exists_true_left]
      exact ⟨fun h ↦ h.resolve_left fun hxv ↦
        x.property ((G.mem_closedNeighborSet v x.val).mpr (Or.inl hxv)), Or.inr⟩

/-- Vertex-deletion recurrence for the Merrifield–Simmons index:
`G.merrifieldSimmonsIndex = (G.induce {v}ᶜ).merrifieldSimmonsIndex +
(G.induce (G.closedNeighborSet v)ᶜ).merrifieldSimmonsIndex`. -/
theorem merrifieldSimmonsIndex_eq_add_induce_compl [Fintype V] (G : SimpleGraph V) (v : V)
    [inst₁ : Fintype ({v}ᶜ : Set V)] [inst₂ : Fintype ((G.closedNeighborSet v)ᶜ : Set V)] :
    G.merrifieldSimmonsIndex =
      (G.induce ({v}ᶜ : Set V)).merrifieldSimmonsIndex +
        (G.induce (G.closedNeighborSet v)ᶜ).merrifieldSimmonsIndex := by
  classical
  have hpart : (G.indepFinsets.filter fun I ↦ v ∉ I).card +
      (G.indepFinsets.filter fun I ↦ v ∈ I).card = G.indepFinsets.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2)]
    congr 1
    ext I
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  rw [merrifieldSimmonsIndex_def, ← hpart, G.card_filter_notMem_indepFinsets v,
    G.card_filter_mem_indepFinsets v]

end FactorizationAndDeletion

/-! ### 2. Exact Merrifield–Simmons Indices of Paths and Cycles -/

section PathAndCycle

private def pathGraphInduceIciIso (n k : ℕ) (hk : k ≤ n) :
    (pathGraph n).induce {i : Fin n | k ≤ i.val} ≃g pathGraph (n - k) where
  toFun i := ⟨i.val.val - k, by have hi : k ≤ i.val.val := i.property; have := i.val.isLt; omega⟩
  invFun j := ⟨⟨j.val + k, by have := j.isLt; omega⟩, by simp⟩
  left_inv i := by ext; have hi : k ≤ i.val.val := i.property; dsimp; omega
  right_inv j := by ext; dsimp; omega
  map_rel_iff' := by
    intro a b
    change (pathGraph (n - k)).Adj _ _ ↔ (pathGraph n).Adj a.val b.val
    simp only [pathGraph_adj]
    have ha : k ≤ a.val.val := a.property
    have hb : k ≤ b.val.val := b.property
    dsimp
    omega

private def cycleGraphInduceIcoIso {n a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ n) :
    (cycleGraph n).induce {i : Fin n | a ≤ i.val ∧ i.val < b} ≃g pathGraph (b - a) where
  toFun i := ⟨i.val.val - a, by have hi : a ≤ i.val.val ∧ i.val.val < b := i.property; omega⟩
  invFun j := ⟨⟨j.val + a, by have := j.isLt; omega⟩, by
    have := j.isLt; exact ⟨by simp, by dsimp; omega⟩⟩
  left_inv i := by ext; have hi : a ≤ i.val.val ∧ i.val.val < b := i.property; dsimp; omega
  right_inv j := by ext; dsimp; omega
  map_rel_iff' := by
    intro u v
    change (pathGraph (b - a)).Adj _ _ ↔ (cycleGraph n).Adj u.val v.val
    rw [pathGraph_adj, cycleGraph_adj']
    have hu : a ≤ u.val.val ∧ u.val.val < b := u.property
    have hv : a ≤ v.val.val ∧ v.val.val < b := v.property
    have := u.val.isLt
    have := v.val.isLt
    dsimp
    have hsub : ∀ {x y : Fin n}, 1 ≤ x.val → 1 ≤ y.val →
        ((x - y).val = 1 ↔ y.val + 1 = x.val) := by
      intro x y hx1 hy1
      rcases le_or_gt y x with hyx | hxy
      · rw [Fin.sub_val_of_le hyx]; omega
      · rw [Fin.coe_sub_iff_lt.mpr hxy]; omega
    rw [hsub (by omega) (by omega), hsub (by omega) (by omega)]
    omega

private lemma cycleGraph_adj_iff_val {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (cycleGraph n).Adj u v ↔
      (u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
        (u.val = 0 ∧ v.val = n - 1) ∨ (v.val = 0 ∧ u.val = n - 1)) := by
  rw [cycleGraph_adj']
  have hsub : ∀ a b : Fin n, (a - b).val = 1 ↔
      b.val + 1 = a.val ∨ (a.val = 0 ∧ b.val = n - 1) := by
    intro a b
    have := a.isLt
    have := b.isLt
    rcases le_or_gt b a with hba | hab
    · rw [Fin.sub_val_of_le hba]; omega
    · rw [Fin.coe_sub_iff_lt.mpr hab]; omega
  rw [hsub u v, hsub v u]
  tauto

/-- The Merrifield–Simmons index of the `n`-vertex path `pathGraph n` equals `Nat.fib (n + 2)`. -/
theorem merrifieldSimmonsIndex_pathGraph (n : ℕ) :
    (pathGraph n).merrifieldSimmonsIndex = Nat.fib (n + 2) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [merrifieldSimmonsIndex_isEmpty]
    decide
  | one =>
    rw [Subsingleton.elim (pathGraph 1) ⊥, merrifieldSimmonsIndex_bot, Fintype.card_fin]
    decide
  | more n ih0 ih1 =>
    classical
    let v₀ : Fin (n + 2) := 0
    have hset1 : ({v₀}ᶜ : Set (Fin (n + 2))) = {i : Fin (n + 2) | 1 ≤ i.val} := by
      ext i
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, Fin.ext_iff]
      dsimp [v₀]
      omega
    have hset2 : ((pathGraph (n + 2)).closedNeighborSet v₀)ᶜ =
        {i : Fin (n + 2) | 2 ≤ i.val} := by
      ext i
      simp only [Set.mem_compl_iff, mem_closedNeighborSet, pathGraph_adj, Set.mem_ofPred_eq,
        Fin.ext_iff]
      dsimp [v₀]
      omega
    have hrec := (pathGraph (n + 2)).merrifieldSimmonsIndex_eq_add_induce_compl v₀
    rw [merrifieldSimmonsIndex_induce_congr (pathGraph (n + 2)) hset1,
      merrifieldSimmonsIndex_induce_congr (pathGraph (n + 2)) hset2,
      (pathGraphInduceIciIso (n + 2) 1 (by omega)).merrifieldSimmonsIndex_eq,
      (pathGraphInduceIciIso (n + 2) 2 (by omega)).merrifieldSimmonsIndex_eq] at hrec
    rw [hrec, show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega, ih1, ih0,
      show n + 2 + 2 = (n + 2) + 2 from rfl, Nat.fib_add_two (n := n + 2), add_comm]

/-- The Merrifield–Simmons index of the `n`-vertex cycle `cycleGraph n` equals `Nat.lucas n` for
all `n ≥ 2`. -/
theorem merrifieldSimmonsIndex_cycleGraph {n : ℕ} (hn : 2 ≤ n) :
    (cycleGraph n).merrifieldSimmonsIndex = Nat.lucas n := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [cycleGraph_two_eq_top, merrifieldSimmonsIndex_top, Fintype.card_fin, Nat.lucas_two]
  · classical
    let v₀ : Fin n := ⟨0, by omega⟩
    have hset1 : ({v₀}ᶜ : Set (Fin n)) = {i : Fin n | 1 ≤ i.val ∧ i.val < n} := by
      ext i
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, Fin.ext_iff]
      have := i.isLt
      dsimp [v₀]
      omega
    have hset2 : ((cycleGraph n).closedNeighborSet v₀)ᶜ =
        {i : Fin n | 2 ≤ i.val ∧ i.val < n - 1} := by
      ext i
      simp only [Set.mem_compl_iff, mem_closedNeighborSet, cycleGraph_adj_iff_val (n := n)
        (by omega), Set.mem_ofPred_eq, Fin.ext_iff]
      have := i.isLt
      dsimp [v₀]
      omega
    have hrec := (cycleGraph n).merrifieldSimmonsIndex_eq_add_induce_compl v₀
    rw [merrifieldSimmonsIndex_induce_congr (cycleGraph n) hset1,
      merrifieldSimmonsIndex_induce_congr (cycleGraph n) hset2,
      (cycleGraphInduceIcoIso (n := n) (a := 1) (b := n) (by omega)
        le_rfl).merrifieldSimmonsIndex_eq,
      (cycleGraphInduceIcoIso (n := n) (a := 2) (b := n - 1) (by omega)
        (by omega)).merrifieldSimmonsIndex_eq,
      merrifieldSimmonsIndex_pathGraph, merrifieldSimmonsIndex_pathGraph] at hrec
    have hluc := Nat.lucas_succ_eq_fib_add_fib_add_two (n - 1)
    rw [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega] at hluc
    rw [hrec, hluc, show n - 1 + 2 = n + 1 by omega, show n - 1 - 2 + 2 = n - 1 by omega]
    omega

/-- Sharpness check for `2 ≤ n` in `merrifieldSimmonsIndex_cycleGraph`: `cycleGraph 1` has `2`
independent sets (`∅` and `{0}`). -/
theorem merrifieldSimmonsIndex_cycleGraph_one :
    (cycleGraph 1).merrifieldSimmonsIndex = 2 := by
  rw [cycleGraph_one_eq_bot, merrifieldSimmonsIndex_bot, Fintype.card_fin]
  norm_num

/-- Sharpness comparison at `n = 1`:
`(cycleGraph 1).merrifieldSimmonsIndex = 2 ≠ 1 = Nat.lucas 1`. -/
theorem merrifieldSimmonsIndex_cycleGraph_one_ne_lucas :
    (cycleGraph 1).merrifieldSimmonsIndex = 2 ∧
      Nat.lucas 1 = 1 ∧
      (cycleGraph 1).merrifieldSimmonsIndex ≠ Nat.lucas 1 := by
  refine ⟨merrifieldSimmonsIndex_cycleGraph_one, Nat.lucas_one, ?_⟩
  rw [merrifieldSimmonsIndex_cycleGraph_one, Nat.lucas_one]
  decide

end PathAndCycle

/-! ### 3. Degree-Deficit Sums and Degree-`≤ 2` Component Classification -/

section DegreeDeficitAndClassification

private lemma degree_pathGraph_of_eq_one {n : ℕ} (hn : n = 1) (v : Fin n) :
    (pathGraph n).degree v = 0 := by
  subst hn
  have hempty : (pathGraph 1).neighborSet v = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦
      (pathGraph 1).ne_of_adj hw (Subsingleton.elim v w)
  rw [← ncard_neighborSet, hempty, Set.ncard_empty]

private lemma degree_pathGraph_of_endpoint {n : ℕ} (hn : 2 ≤ n) {v : Fin n}
    (hv : v.val = 0 ∨ v.val + 1 = n) : (pathGraph n).degree v = 1 := by
  rcases hv with h0 | hlast
  · have hset : (pathGraph n).neighborSet v = {⟨1, by omega⟩} := by
      ext w
      simp only [mem_neighborSet, pathGraph_adj, Set.mem_singleton_iff, Fin.ext_iff]
      omega
    rw [← ncard_neighborSet, hset, Set.ncard_singleton]
  · have hset : (pathGraph n).neighborSet v = {⟨n - 2, by omega⟩} := by
      ext w
      simp only [mem_neighborSet, pathGraph_adj, Set.mem_singleton_iff, Fin.ext_iff]
      omega
    rw [← ncard_neighborSet, hset, Set.ncard_singleton]

private lemma degree_pathGraph_of_interior {n : ℕ} {v : Fin n}
    (hv0 : 0 < v.val) (hvn : v.val + 1 < n) : (pathGraph n).degree v = 2 := by
  have hset : (pathGraph n).neighborSet v = {⟨v.val - 1, by omega⟩, ⟨v.val + 1, by omega⟩} := by
    ext w
    simp only [mem_neighborSet, pathGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
      Fin.ext_iff]
    omega
  rw [← ncard_neighborSet, hset, Set.ncard_pair (by intro h; simp [Fin.ext_iff] at h)]

/-- Every vertex of `pathGraph n` has degree at most `2`. -/
theorem degree_pathGraph_le_two (n : ℕ) (v : Fin n) : (pathGraph n).degree v ≤ 2 := by
  have hlt := v.isLt
  by_cases hn1 : n = 1
  · rw [degree_pathGraph_of_eq_one hn1 v]
    decide
  · have hn2 : 2 ≤ n := by omega
    by_cases hv : v.val = 0 ∨ v.val + 1 = n
    · rw [degree_pathGraph_of_endpoint hn2 hv]
      decide
    · push Not at hv
      rw [degree_pathGraph_of_interior (by omega) (by omega)]

/-- On any nonempty path `pathGraph n` (`1 ≤ n`), the degree-deficit sum `∑ v, (2 - d(v))`
equals `2`. -/
theorem sum_two_sub_degree_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    ∑ v : Fin n, (2 - (pathGraph n).degree v) = 2 := by
  have hpoint : ∀ v : Fin n,
      2 - (pathGraph n).degree v =
        (if v.val = 0 then 1 else 0) + (if v.val + 1 = n then 1 else 0) := by
    intro v
    have hlt := v.isLt
    by_cases hn1 : n = 1
    · rw [degree_pathGraph_of_eq_one hn1 v]
      have hv0 : v.val = 0 := by omega
      simp [hv0, hn1]
    · have hn2 : 2 ≤ n := by omega
      by_cases h0 : v.val = 0
      · have hdeg := degree_pathGraph_of_endpoint hn2 (Or.inl h0)
        simp [hdeg, h0, show 1 ≠ n by omega]
      · by_cases hlast : v.val + 1 = n
        · have hdeg := degree_pathGraph_of_endpoint hn2 (Or.inr hlast)
          simp [hdeg, h0, hlast]
        · have hdeg := degree_pathGraph_of_interior (n := n) (v := v) (by omega) (by omega)
          simp [hdeg, h0, hlast]
  have hsum0 : (∑ v : Fin n, if v.val = 0 then 1 else 0) = 1 := by
    have huniq : ∀ v : Fin n, v.val = 0 ↔ v = ⟨0, hn⟩ := fun _ ↦ by rw [Fin.ext_iff]
    simp_rw [huniq]
    simp [Finset.sum_ite_eq']
  have hsum1 : (∑ v : Fin n, if v.val + 1 = n then 1 else 0) = 1 := by
    have huniq : ∀ v : Fin n, v.val + 1 = n ↔ v = ⟨n - 1, by omega⟩ := fun v ↦ by
      rw [Fin.ext_iff]
      dsimp
      have := v.isLt
      omega
    simp_rw [huniq]
    simp [Finset.sum_ite_eq']
  calc
    ∑ v : Fin n, (2 - (pathGraph n).degree v)
      = ∑ v : Fin n, ((if v.val = 0 then 1 else 0) + (if v.val + 1 = n then 1 else 0)) :=
        Finset.sum_congr rfl fun v _ ↦ hpoint v
    _ = (∑ v : Fin n, if v.val = 0 then 1 else 0) +
          (∑ v : Fin n, if v.val + 1 = n then 1 else 0) := Finset.sum_add_distrib
    _ = 2 := by rw [hsum0, hsum1]

/-- On any cycle `cycleGraph n` (`3 ≤ n`), the degree-deficit sum `∑ v, (2 - d(v))` equals `0`. -/
theorem sum_two_sub_degree_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    ∑ v : Fin n, (2 - (cycleGraph n).degree v) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simp [cycleGraph_degree_three_le]

/-- Every finite connected graph of maximum degree at most `2` is isomorphic either to
`pathGraph |V|` (with Merrifield–Simmons index `Nat.fib (|V| + 2)`) or, with `3 ≤ |V|`, to
`cycleGraph |V|` (with Merrifield–Simmons index `Nat.lucas |V|`). -/
theorem Connected.merrifieldSimmonsIndex_of_degree_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected) (hdeg : ∀ v, G.degree v ≤ 2) :
    (∃ _e : G ≃g pathGraph (Fintype.card V),
      G.merrifieldSimmonsIndex = Nat.fib (Fintype.card V + 2)) ∨
    (3 ≤ Fintype.card V ∧ ∃ _e : G ≃g cycleGraph (Fintype.card V),
      G.merrifieldSimmonsIndex = Nat.lucas (Fintype.card V)) := by
  rcases hconn.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two hdeg with
    hpath | ⟨h3, hcyc⟩
  · obtain ⟨e⟩ := hpath
    exact Or.inl ⟨e, by rw [e.merrifieldSimmonsIndex_eq, merrifieldSimmonsIndex_pathGraph]⟩
  · obtain ⟨e⟩ := hcyc
    exact Or.inr ⟨h3, e, by
      rw [e.merrifieldSimmonsIndex_eq, merrifieldSimmonsIndex_cycleGraph (by omega)]⟩

end DegreeDeficitAndClassification

end SimpleGraph

/-! ### 4. Lucas and Fibonacci Exponential Upper Bounds -/

section LucasAndFibBounds

private lemma one_add_rpow_seven_quarter_lt_half :
    1 + (7 : ℝ) ^ (1 / 4 : ℝ) < (7 : ℝ) ^ (1 / 2 : ℝ) := by
  set t : ℝ := (7 : ℝ) ^ (1 / 4 : ℝ)
  have ht_pos : 0 < t := by positivity
  have ht2 : t ^ 2 = (7 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul (by positivity)]
    norm_num
  have ht4 : t ^ 4 = 7 := by
    rw [← Real.rpow_natCast t 4, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [← ht2]
  by_contra hle
  push Not at hle
  have h1 : t ^ 4 ≤ (1 + t) ^ 2 := by nlinarith
  have h2 : (5 : ℝ) ≤ 3 * t := by linarith
  have h3 : (25 : ℝ) ≤ 9 * t ^ 2 := by nlinarith
  have h4 : (625 : ℝ) ≤ 81 * t ^ 4 := by nlinarith
  linarith

private lemma add_mul_rpow_seven_le {C x a b : ℝ} (hC : 0 ≤ C)
    (ha : a ≤ C * (7 : ℝ) ^ (x / 4)) (hb : b ≤ C * (7 : ℝ) ^ ((x + 1) / 4)) :
    a + b ≤ C * (7 : ℝ) ^ ((x + 2) / 4) := by
  have hstep := one_add_rpow_seven_quarter_lt_half.le
  have hexp1 : (x + 1) / 4 = x / 4 + 1 / 4 := by ring
  have hexp2 : (x + 2) / 4 = x / 4 + 1 / 2 := by ring
  have h7pos : (0 : ℝ) < 7 := by norm_num
  have hbase_nn : 0 ≤ C * (7 : ℝ) ^ (x / 4) := mul_nonneg hC (by positivity)
  calc
    a + b ≤ C * (7 : ℝ) ^ (x / 4) + C * (7 : ℝ) ^ ((x + 1) / 4) := add_le_add ha hb
    _ = C * (7 : ℝ) ^ (x / 4) * (1 + (7 : ℝ) ^ (1 / 4 : ℝ)) := by
        rw [hexp1, Real.rpow_add h7pos]
        ring
    _ ≤ C * (7 : ℝ) ^ (x / 4) * (7 : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hstep hbase_nn
    _ = C * (7 : ℝ) ^ ((x + 2) / 4) := by
        rw [hexp2, Real.rpow_add h7pos]
        ring

private lemma lucas_le_rpow_seven_div_four_ge_three :
    ∀ {n : ℕ}, 3 ≤ n → (Nat.lucas n : ℝ) ≤ (7 : ℝ) ^ ((n : ℝ) / 4) := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases (show n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with rfl | rfl | hn5
    · have hl3 : Nat.lucas 3 = 4 := by
        rw [show 3 = 1 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]
      rw [hl3]
      have h4 : (4 : ℝ) ^ 4 ≤ ((7 : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 := by
        rw [← Real.rpow_natCast ((7 : ℝ) ^ ((3 : ℝ) / 4)) 4, ← Real.rpow_mul (by positivity)]
        norm_num
      have hroot := Real.rpow_le_rpow (by positivity) h4 (by positivity : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast (4 : ℝ) 4, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast ((7 : ℝ) ^ ((3 : ℝ) / 4)) 4, ← Real.rpow_mul (by positivity)] at hroot
      norm_num at hroot ⊢
      exact hroot
    · have hl4 : Nat.lucas 4 = 7 := by
        rw [show 4 = 2 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_two,
          show 3 = 1 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]
      rw [hl4]
      norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hm : (Nat.lucas m : ℝ) ≤ (7 : ℝ) ^ ((m : ℝ) / 4) := ih m (by omega) (by omega)
      have hm1 : (Nat.lucas (m + 1) : ℝ) ≤ (7 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 4) :=
        ih (m + 1) (by omega) (by omega)
      have hrec : (Nat.lucas (m + 2) : ℝ) = (Nat.lucas m : ℝ) + (Nat.lucas (m + 1) : ℝ) := by
        exact_mod_cast Nat.lucas_add_two m
      rw [hrec]
      push_cast at hm1 ⊢
      simpa using add_mul_rpow_seven_le (C := 1) zero_le_one (by simpa using hm)
        (by simpa using hm1)

end LucasAndFibBounds

namespace Real

/-- Real exponential upper bound on Lucas numbers: `(Nat.lucas n : ℝ) ≤ (7 : ℝ) ^ ((n : ℝ) / 4)`
for all `n ≥ 1` with `n ≠ 2`. -/
theorem lucas_le_rpow_seven_div_four {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≠ 2) :
    (Nat.lucas n : ℝ) ≤ (7 : ℝ) ^ ((n : ℝ) / 4) := by
  rcases eq_or_lt_of_le hn1 with rfl | hn2'
  · rw [Nat.lucas_one]
    norm_num
    exact Real.one_le_rpow (by norm_num) (by norm_num)
  · exact lucas_le_rpow_seven_div_four_ge_three (by omega)

/-- Product form of `Real.lucas_le_rpow_seven_div_four` over any finite index set. -/
theorem prod_lucas_le_rpow_seven_div_four {ι : Type*} (s : Finset ι) (a : ι → ℕ)
    (ha : ∀ i ∈ s, 1 ≤ a i ∧ a i ≠ 2) :
    ∏ i ∈ s, (Nat.lucas (a i) : ℝ) ≤ (7 : ℝ) ^ ((∑ i ∈ s, (a i : ℝ)) / 4) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hxha := ha x (Finset.mem_insert_self x s)
    have hsha : ∀ i ∈ s, 1 ≤ a i ∧ a i ≠ 2 := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hx_le := lucas_le_rpow_seven_div_four hxha.1 hxha.2
    have ihs := ih hsha
    rw [Finset.prod_insert hx, Finset.sum_insert hx, add_div, Real.rpow_add (by norm_num)]
    exact mul_le_mul hx_le ihs (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)

/-- Real exponential upper bound on Fibonacci numbers: for every `1 ≤ n`,
`(Nat.fib (n + 2) : ℝ) ≤ 2 * (7 : ℝ) ^ (((n : ℝ) - 1) / 4)`. -/
theorem fib_add_two_le_two_mul_rpow_seven {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib (n + 2) : ℝ) ≤ 2 * (7 : ℝ) ^ (((n : ℝ) - 1) / 4) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | hn3
    · have hf3 : Nat.fib 3 = 2 := by decide
      rw [show 1 + 2 = 3 from rfl, hf3]
      norm_num
    · have hf4 : Nat.fib 4 = 3 := by decide
      rw [show 2 + 2 = 4 from rfl, hf4]
      have h4 : (3 : ℝ) ^ 4 ≤ (2 * (7 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := by
        rw [mul_pow, ← Real.rpow_natCast ((7 : ℝ) ^ ((1 : ℝ) / 4)) 4,
          ← Real.rpow_mul (by positivity)]
        norm_num
      have hroot := Real.rpow_le_rpow (by positivity) h4 (by positivity : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast (3 : ℝ) 4, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (2 * (7 : ℝ) ^ ((1 : ℝ) / 4)) 4,
        ← Real.rpow_mul (by positivity)] at hroot
      norm_num at hroot ⊢
      exact hroot
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hm : (Nat.fib (m + 2) : ℝ) ≤ 2 * (7 : ℝ) ^ (((m : ℝ) - 1) / 4) :=
        ih m (by omega) (by omega)
      have hm1 : (Nat.fib (m + 3) : ℝ) ≤ 2 * (7 : ℝ) ^ ((((m + 1 : ℕ) : ℝ) - 1) / 4) :=
        ih (m + 1) (by omega) (by omega)
      have hexp1 : (((m + 1 : ℕ) : ℝ) - 1) / 4 = (((m : ℝ) - 1) + 1) / 4 := by
        push_cast; ring
      have hexp2 : (((m : ℝ) - 1) + 2) / 4 = (((m + 2 : ℕ) : ℝ) - 1) / 4 := by
        push_cast; ring
      rw [hexp1] at hm1
      have hrec : (Nat.fib (m + 4) : ℝ) = (Nat.fib (m + 2) : ℝ) + (Nat.fib (m + 3) : ℝ) := by
        exact_mod_cast Nat.fib_add_two (n := m + 2)
      rw [show m + 2 + 2 = m + 4 from rfl, hrec]
      have hstep := add_mul_rpow_seven_le (C := 2) (x := (m : ℝ) - 1) (by norm_num) hm hm1
      rwa [hexp2] at hstep

end Real

namespace Nat

/-- Power-cleared natural-number bound on Lucas numbers: `Nat.lucas n ^ 4 ≤ 7 ^ n` for all
`n ≥ 1` with `n ≠ 2`. -/
theorem lucas_pow_four_le_seven_pow {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≠ 2) :
    Nat.lucas n ^ 4 ≤ 7 ^ n := by
  have hreal : (Nat.lucas n : ℝ) ≤ (7 : ℝ) ^ ((n : ℝ) / 4) :=
    Real.lucas_le_rpow_seven_div_four hn1 hn2
  have hpow : (Nat.lucas n : ℝ) ^ 4 ≤ ((7 : ℝ) ^ ((n : ℝ) / 4)) ^ 4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hreal 4
  rw [← Real.rpow_natCast ((7 : ℝ) ^ ((n : ℝ) / 4)) 4, ← Real.rpow_mul (by norm_num),
    Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num), Real.rpow_natCast] at hpow
  exact_mod_cast hpow

/-- Power-cleared natural-number bound on Fibonacci numbers:
`Nat.fib (n + 2) ^ 4 ≤ 16 * 7 ^ (n - 1)` for every `1 ≤ n`. -/
theorem fib_add_two_pow_four_le {n : ℕ} (hn : 1 ≤ n) :
    Nat.fib (n + 2) ^ 4 ≤ 16 * 7 ^ (n - 1) := by
  have hreal : (Nat.fib (n + 2) : ℝ) ≤ 2 * (7 : ℝ) ^ (((n : ℝ) - 1) / 4) :=
    Real.fib_add_two_le_two_mul_rpow_seven hn
  have hpow : (Nat.fib (n + 2) : ℝ) ^ 4 ≤ (2 * (7 : ℝ) ^ (((n : ℝ) - 1) / 4)) ^ 4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hreal 4
  have hsub : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  rw [mul_pow, ← Real.rpow_natCast ((7 : ℝ) ^ (((n : ℝ) - 1) / 4)) 4,
    ← Real.rpow_mul (by norm_num), Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num), hsub,
    Real.rpow_natCast] at hpow
  norm_num at hpow
  exact_mod_cast hpow

end Nat

/-! ### 5. Concrete Witnesses and Sharpness Barriers -/

section Witnesses

namespace SimpleGraph

/-- Concrete path witness: `pathGraph 4` has `8 = Nat.fib 6` independent sets. -/
theorem merrifieldSimmonsIndex_pathGraph_four :
    (pathGraph 4).merrifieldSimmonsIndex = 8 := by
  rw [merrifieldSimmonsIndex_pathGraph]
  decide

/-- Concrete cycle witness: `cycleGraph 4` has `7 = Nat.lucas 4` independent sets. -/
theorem merrifieldSimmonsIndex_cycleGraph_four :
    (cycleGraph 4).merrifieldSimmonsIndex = 7 := by
  rw [merrifieldSimmonsIndex_cycleGraph (by decide), Nat.lucas_add_two, Nat.lucas_two,
    show 3 = 1 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]

end SimpleGraph

namespace Nat

/-- Sharpness barrier at `n = 2` for `Nat.lucas_pow_four_le_seven_pow`:
`Nat.lucas 2 ^ 4 = 81 > 49 = 7 ^ 2`. -/
theorem lucas_two_pow_four_gt_seven_sq :
    Nat.lucas 2 ^ 4 = 81 ∧ 7 ^ 2 = 49 ∧ 7 ^ 2 < Nat.lucas 2 ^ 4 := by
  rw [Nat.lucas_two]
  decide

/-- Equality witness at `n = 4` for `Nat.lucas_pow_four_le_seven_pow`: `Nat.lucas 4 ^ 4 = 7 ^ 4`. -/
theorem lucas_four_pow_four_eq_seven_pow_four :
    Nat.lucas 4 ^ 4 = 7 ^ 4 := by
  rw [show 4 = 2 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_two,
    show 3 = 1 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]

/-- Equality witness at `n = 1` for `Nat.fib_add_two_pow_four_le`:
`Nat.fib 3 ^ 4 = 16 = 16 * 7 ^ 0`. -/
theorem fib_three_pow_four_eq_sixteen :
    Nat.fib (1 + 2) ^ 4 = 16 * 7 ^ (1 - 1) := by
  decide

end Nat

end Witnesses
