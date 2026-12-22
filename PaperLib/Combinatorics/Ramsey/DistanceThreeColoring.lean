module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card

import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Ring

/-!
# Distance-at-Most-Three Graphs and Bounded-Degree Partitions

Given a simple graph `H` of maximum degree at most `Δ ≥ 1` on `Fin n`, partitioning the vertex set
into classes whose distinct vertices lie at graph distance at least `4` ensures that each class is
an independent set in `H` in which distinct vertices share no common neighbor and have no edges
between their neighborhoods. This module develops the auxiliary distance-at-most-three graph
`SimpleGraph.distAtMostThree`, proves the degree upper bound `Δ ^ 3` and the finite greedy proper
coloring theorem, deduces the `(Δ ^ 3 + 1)`-class distance-three vertex partition under standard
Lean axioms, and verifies exact distance separation on the five-vertex path `pathGraphFinFive`.

## Main declarations

- `SimpleGraph.distAtMostThree`, `SimpleGraph.distAtMostThree_def`,
  `SimpleGraph.distAtMostThree_adj`, `SimpleGraph.le_distAtMostThree`,
  `SimpleGraph.distAtMostThree_mono`, `SimpleGraph.distAtMostThree_bot`,
  `SimpleGraph.instDecidableRelDistAtMostThree`: distance-at-most-three graph construction,
  monotonicity, and explicit decidable adjacency on finite vertex types.
- `SimpleGraph.ncard_neighborSet_distAtMostThree_le`,
  `SimpleGraph.exists_coloring_of_ncard_neighborSet_lt`: neighborhood cardinality bound `Δ ^ 3` on
  `H.distAtMostThree` and greedy finite proper `k`-coloring for graphs of strict maximum degree
  `< k`.
- `SimpleGraph.exists_distAtMostThree_partition`: partition of `Fin n` into `Δ ^ 3 + 1` pairwise
  disjoint finsets avoiding internal edges, common neighbors, and neighborhood-to-neighborhood
  edges in `H`.
- `SimpleGraph.pathGraphFinFive`, `SimpleGraph.pathGraphFinFive_def`,
  `SimpleGraph.pathGraphFinFive_adj`, `SimpleGraph.instDecidableRelPathGraphFinFive`,
  `SimpleGraph.ncard_neighborSet_pathGraphFinFive_le`,
  `SimpleGraph.pathGraphFinFive_distAtMostThree_adj_zero_three`,
  `SimpleGraph.not_pathGraphFinFive_distAtMostThree_adj_zero_four`: concrete five-vertex path
  witness separating distance `3` from distance `4`.

## References

* Yaping Mao, *The Erdős-Faudree Problems and the Isolate-Free Core*, arXiv:2604.16012 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Distance-at-Most-Three Graph Construction and Basic API -/

section DistAtMostThree

/-- The distance-at-most-three graph $H^{\le 3}$ of a simple graph $H$, in which two distinct
vertices are adjacent if and only if they are joined in $H$ by a walk of length $1$, $2$, or $3$. -/
def distAtMostThree {V : Type*} (H : SimpleGraph V) : SimpleGraph V where
  Adj u v :=
    u ≠ v ∧ (H.Adj u v ∨ (∃ w, H.Adj u w ∧ H.Adj w v) ∨
      (∃ w₁ w₂, H.Adj u w₁ ∧ H.Adj w₁ w₂ ∧ H.Adj w₂ v))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hne, h1 | ⟨w, huw, hwv⟩ | ⟨w₁, w₂, huw₁, hw₁w₂, hw₂v⟩⟩
    · exact ⟨hne.symm, Or.inl h1.symm⟩
    · exact ⟨hne.symm, Or.inr (Or.inl ⟨w, hwv.symm, huw.symm⟩)⟩
    · exact ⟨hne.symm, Or.inr (Or.inr ⟨w₂, w₁, hw₂v.symm, hw₁w₂.symm, huw₁.symm⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional characterization of `SimpleGraph.distAtMostThree` via its adjacency relation. -/
theorem distAtMostThree_def {V : Type*} (H : SimpleGraph V) :
    H.distAtMostThree.Adj = fun u v ↦
      u ≠ v ∧ (H.Adj u v ∨ (∃ w, H.Adj u w ∧ H.Adj w v) ∨
        (∃ w₁ w₂, H.Adj u w₁ ∧ H.Adj w₁ w₂ ∧ H.Adj w₂ v)) :=
  rfl

/-- Two vertices are adjacent in `H.distAtMostThree` if and only if they are distinct and joined
in `H` by a walk of length `1`, `2`, or `3`. -/
@[simp]
theorem distAtMostThree_adj {V : Type*} {H : SimpleGraph V} {u v : V} :
    H.distAtMostThree.Adj u v ↔
      u ≠ v ∧ (H.Adj u v ∨ (∃ w, H.Adj u w ∧ H.Adj w v) ∨
        (∃ w₁ w₂, H.Adj u w₁ ∧ H.Adj w₁ w₂ ∧ H.Adj w₂ v)) :=
  Iff.rfl

/-- Every simple graph `H` is a spanning subgraph of `H.distAtMostThree`. -/
theorem le_distAtMostThree {V : Type*} (H : SimpleGraph V) :
    H ≤ H.distAtMostThree :=
  fun _ _ hadj ↦ ⟨H.ne_of_adj hadj, Or.inl hadj⟩

/-- The operation `SimpleGraph.distAtMostThree` is monotone with respect to the spanning-subgraph
order. -/
theorem distAtMostThree_mono {V : Type*} {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂) :
    H₁.distAtMostThree ≤ H₂.distAtMostThree := by
  intro u v hadj
  rcases hadj with ⟨hne, h1 | ⟨w, huw, hwv⟩ | ⟨w₁, w₂, huw₁, hw₁w₂, hw₂v⟩⟩
  · exact ⟨hne, Or.inl (hle h1)⟩
  · exact ⟨hne, Or.inr (Or.inl ⟨w, hle huw, hle hwv⟩)⟩
  · exact ⟨hne, Or.inr (Or.inr ⟨w₁, w₂, hle huw₁, hle hw₁w₂, hle hw₂v⟩)⟩

/-- The distance-at-most-three graph of the empty graph `⊥` is `⊥`. -/
@[simp]
theorem distAtMostThree_bot {V : Type*} :
    (⊥ : SimpleGraph V).distAtMostThree = ⊥ := by
  ext u v
  simp

/-- Explicit decidability of adjacency in `H.distAtMostThree` on a finite decidable vertex type. -/
@[instance_reducible]
def instDecidableRelDistAtMostThree {V : Type*} (H : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel H.Adj] :
    DecidableRel H.distAtMostThree.Adj :=
  fun u v ↦
    decidable_of_iff
      (u ≠ v ∧ (H.Adj u v ∨ (∃ w, H.Adj u w ∧ H.Adj w v) ∨
        (∃ w₁ w₂, H.Adj u w₁ ∧ H.Adj w₁ w₂ ∧ H.Adj w₂ v)))
      distAtMostThree_adj.symm

end DistAtMostThree

/-! ### 2. Degree Bound and Greedy Finite Proper Coloring -/

section DegreeBoundAndColoring

private lemma ncard_biUnion_le_mul {ι α : Type*} [Finite ι] {t : Set ι} {s : ι → Set α} {B : ℕ}
    (h : ∀ i ∈ t, (s i).ncard ≤ B) :
    (⋃ i ∈ t, s i).ncard ≤ t.ncard * B := by
  classical
  have ht : t.Finite := Set.toFinite t
  have heq : (⋃ i ∈ t, s i) = ⋃ i ∈ ht.toFinset, s i := by
    ext x
    simp
  rw [heq]
  calc
    (⋃ i ∈ ht.toFinset, s i).ncard ≤ ∑ i ∈ ht.toFinset, (s i).ncard :=
      Finset.set_ncard_biUnion_le ht.toFinset s
    _ ≤ ∑ _i ∈ ht.toFinset, B :=
      Finset.sum_le_sum (fun i hi ↦ h i ((Set.Finite.mem_toFinset ht).mp hi))
    _ = ht.toFinset.card * B := by simp
    _ = t.ncard * B := by rw [← Set.ncard_eq_toFinset_card t ht]

private lemma ncard_neighborSet_sdiff_singleton_le {n Δ : ℕ} {H : SimpleGraph (Fin n)}
    (hdeg : ∀ v : Fin n, (H.neighborSet v).ncard ≤ Δ) {x y : Fin n} (hadj : H.Adj x y) :
    (H.neighborSet y \ {x}).ncard ≤ Δ - 1 := by
  have hx : x ∈ H.neighborSet y := hadj.symm
  rw [Set.ncard_sdiff_singleton_of_mem hx]
  exact Nat.sub_le_sub_right (hdeg y) 1

/-- If every vertex of `H : SimpleGraph (Fin n)` has at most `Δ` neighbors with `1 ≤ Δ`, then every
vertex has at most `Δ ^ 3` neighbors in `H.distAtMostThree`. -/
theorem ncard_neighborSet_distAtMostThree_le {n Δ : ℕ} (hΔ : 1 ≤ Δ)
    {H : SimpleGraph (Fin n)} (hdeg : ∀ v : Fin n, (H.neighborSet v).ncard ≤ Δ)
    (u : Fin n) :
    ((H.distAtMostThree).neighborSet u).ncard ≤ Δ ^ 3 := by
  let N₁ : Set (Fin n) := H.neighborSet u
  let N₂ : Set (Fin n) := ⋃ w ∈ H.neighborSet u, (H.neighborSet w \ {u})
  let N₃ : Set (Fin n) :=
    ⋃ w₁ ∈ H.neighborSet u, ⋃ w₂ ∈ H.neighborSet w₁ \ {u}, (H.neighborSet w₂ \ {w₁})
  have hsub : (H.distAtMostThree).neighborSet u ⊆ (N₁ ∪ N₂) ∪ N₃ := by
    intro v hv
    rw [mem_neighborSet, distAtMostThree_adj] at hv
    rcases hv with ⟨hne, h1 | ⟨w, huw, hwv⟩ | ⟨w₁, w₂, huw₁, hw₁w₂, hw₂v⟩⟩
    · exact Or.inl (Or.inl h1)
    · refine Or.inl (Or.inr ?_)
      refine Set.mem_biUnion huw ?_
      exact ⟨hwv, hne.symm⟩
    · by_cases hw₂u : w₂ = u
      · have huv : H.Adj u v := hw₂u ▸ hw₂v
        exact Or.inl (Or.inl huv)
      · by_cases hvw₁ : v = w₁
        · have huv : H.Adj u v := hvw₁ ▸ huw₁
          exact Or.inl (Or.inl huv)
        · refine Or.inr ?_
          refine Set.mem_biUnion huw₁ ?_
          have hw₂mem : w₂ ∈ H.neighborSet w₁ \ {u} := ⟨hw₁w₂, hw₂u⟩
          refine Set.mem_biUnion hw₂mem ?_
          exact ⟨hw₂v, hvw₁⟩
  have hN₁ : N₁.ncard ≤ Δ := hdeg u
  have hN₂ : N₂.ncard ≤ Δ * (Δ - 1) := by
    calc
      N₂.ncard ≤ (H.neighborSet u).ncard * (Δ - 1) :=
        ncard_biUnion_le_mul (fun w hw ↦ ncard_neighborSet_sdiff_singleton_le hdeg hw)
      _ ≤ Δ * (Δ - 1) := Nat.mul_le_mul_right (Δ - 1) (hdeg u)
  have hN₃ : N₃.ncard ≤ Δ * ((Δ - 1) * (Δ - 1)) := by
    have hinner : ∀ w₁ ∈ H.neighborSet u,
        (⋃ w₂ ∈ H.neighborSet w₁ \ {u}, (H.neighborSet w₂ \ {w₁})).ncard ≤
          (Δ - 1) * (Δ - 1) := by
      intro w₁ hw₁
      calc
        (⋃ w₂ ∈ H.neighborSet w₁ \ {u}, (H.neighborSet w₂ \ {w₁})).ncard ≤
            (H.neighborSet w₁ \ {u}).ncard * (Δ - 1) :=
          ncard_biUnion_le_mul (fun w₂ hw₂ ↦ ncard_neighborSet_sdiff_singleton_le hdeg hw₂.1)
        _ ≤ (Δ - 1) * (Δ - 1) :=
          Nat.mul_le_mul_right (Δ - 1) (ncard_neighborSet_sdiff_singleton_le hdeg hw₁)
    calc
      N₃.ncard ≤ (H.neighborSet u).ncard * ((Δ - 1) * (Δ - 1)) := ncard_biUnion_le_mul hinner
      _ ≤ Δ * ((Δ - 1) * (Δ - 1)) := Nat.mul_le_mul_right ((Δ - 1) * (Δ - 1)) (hdeg u)
  have hunion : ((H.distAtMostThree).neighborSet u).ncard ≤
      Δ + Δ * (Δ - 1) + Δ * ((Δ - 1) * (Δ - 1)) := by
    calc
      ((H.distAtMostThree).neighborSet u).ncard ≤ ((N₁ ∪ N₂) ∪ N₃).ncard :=
        Set.ncard_le_ncard hsub
      _ ≤ (N₁ ∪ N₂).ncard + N₃.ncard := Set.ncard_union_le (N₁ ∪ N₂) N₃
      _ ≤ N₁.ncard + N₂.ncard + N₃.ncard :=
        Nat.add_le_add_right (Set.ncard_union_le N₁ N₂) N₃.ncard
      _ ≤ Δ + Δ * (Δ - 1) + Δ * ((Δ - 1) * (Δ - 1)) :=
        Nat.add_le_add (Nat.add_le_add hN₁ hN₂) hN₃
  rcases Δ with _ | d
  · omega
  · have harith :
        (d + 1) + (d + 1) * d + (d + 1) * (d * d) ≤ (d + 1) ^ 3 := by
      refine Nat.le.intro (k := d * d + d) ?_
      ring
    exact hunion.trans harith

private lemma exists_partial_coloring_of_ncard_neighborSet_lt {n k : ℕ} (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) (hdeg : ∀ u : Fin n, (G.neighborSet u).ncard < k) :
    ∀ m : ℕ, m ≤ n →
      ∃ c : Fin n → Fin k, ∀ u v : Fin n, u.val < m → v.val < m → G.Adj u v → c u ≠ c v := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨fun _ ↦ ⟨0, hk⟩, fun _ _ hu _ _ ↦ absurd hu (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm1
    have hm_lt : m < n := hm1
    have hm_le : m ≤ n := Nat.le_of_lt hm_lt
    obtain ⟨c, hc⟩ := ih hm_le
    let w : Fin n := ⟨m, hm_lt⟩
    let S : Set (Fin n) := {v : Fin n | v.val < m ∧ G.Adj w v}
    have hS_sub : S ⊆ G.neighborSet w := fun _ hv ↦ hv.2
    have hcard_lt : (c '' S).ncard < (Set.univ : Set (Fin k)).ncard := by
      calc
        (c '' S).ncard ≤ S.ncard := Set.ncard_image_le
        _ ≤ (G.neighborSet w).ncard := Set.ncard_le_ncard hS_sub
        _ < k := hdeg w
        _ = (Set.univ : Set (Fin k)).ncard := by simp
    obtain ⟨col, -, hcol⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hcard_lt
    refine ⟨fun u ↦ if u = w then col else c u, ?_⟩
    intro u v hu hv hadj
    dsimp only
    by_cases huw : u = w
    · by_cases hvw : v = w
      · exact absurd (huw.trans hvw.symm) (G.ne_of_adj hadj)
      · rw [ite_eq_left huw, ite_eq_right hvw]
        have hv_ne : v.val ≠ m := fun hval ↦ hvw (Fin.ext hval)
        have hv_lt : v.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hv) hv_ne
        have hwv : G.Adj w v := huw ▸ hadj
        have hv_mem : c v ∈ c '' S := ⟨v, ⟨hv_lt, hwv⟩, rfl⟩
        exact fun heq ↦ hcol (heq ▸ hv_mem)
    · by_cases hvw : v = w
      · rw [ite_eq_right huw, ite_eq_left hvw]
        have hu_ne : u.val ≠ m := fun hval ↦ huw (Fin.ext hval)
        have hu_lt : u.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hu) hu_ne
        have hwu : G.Adj w u := (hvw ▸ hadj).symm
        have hu_mem : c u ∈ c '' S := ⟨u, ⟨hu_lt, hwu⟩, rfl⟩
        exact fun heq ↦ hcol (heq.symm ▸ hu_mem)
      · rw [ite_eq_right huw, ite_eq_right hvw]
        have hu_ne : u.val ≠ m := fun hval ↦ huw (Fin.ext hval)
        have hv_ne : v.val ≠ m := fun hval ↦ hvw (Fin.ext hval)
        have hu_lt : u.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hu) hu_ne
        have hv_lt : v.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hv) hv_ne
        exact hc u v hu_lt hv_lt hadj

/-- Every simple graph `G` on `Fin n` in which every vertex has strictly fewer than `k` neighbors
(`1 ≤ k`) admits a proper vertex coloring `Fin n → Fin k`. -/
theorem exists_coloring_of_ncard_neighborSet_lt {n k : ℕ} (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) (hdeg : ∀ u : Fin n, (G.neighborSet u).ncard < k) :
    ∃ c : Fin n → Fin k, ∀ ⦃u v : Fin n⦄, G.Adj u v → c u ≠ c v := by
  obtain ⟨c, hc⟩ := exists_partial_coloring_of_ncard_neighborSet_lt hk G hdeg n le_rfl
  exact ⟨c, fun u v hadj ↦ hc u v u.isLt v.isLt hadj⟩

/-! ### 3. Distance-Three Vertex Partition -/

/-- Any simple graph `H` on `Fin n` with maximum degree at most `Δ` (`1 ≤ Δ`) admits a partition of
`Fin n` into `Δ ^ 3 + 1` pairwise disjoint classes `W a`, each of which is an independent set in `H`
whose distinct vertices share no common neighbor and have no `H`-edges between their neighborhoods.
-/
theorem exists_distAtMostThree_partition {n Δ : ℕ} (hΔ : 1 ≤ Δ)
    (H : SimpleGraph (Fin n)) (hdeg : ∀ v : Fin n, (H.neighborSet v).ncard ≤ Δ) :
    ∃ W : Fin (Δ ^ 3 + 1) → Finset (Fin n),
      (Pairwise fun a b ↦ Disjoint (W a) (W b)) ∧
      Finset.univ.biUnion W = Finset.univ ∧
      (∀ a : Fin (Δ ^ 3 + 1), ∀ x ∈ W a, ∀ y ∈ W a, ¬ H.Adj x y) ∧
      (∀ a : Fin (Δ ^ 3 + 1), ∀ x ∈ W a, ∀ y ∈ W a, x ≠ y →
        ∀ z : Fin n, ¬ (H.Adj x z ∧ H.Adj y z)) ∧
      (∀ a : Fin (Δ ^ 3 + 1), ∀ x ∈ W a, ∀ y ∈ W a, x ≠ y →
        ∀ z₁ z₂ : Fin n, H.Adj x z₁ → H.Adj y z₂ → ¬ H.Adj z₁ z₂) := by
  have hk : 1 ≤ Δ ^ 3 + 1 := Nat.le_add_left 1 (Δ ^ 3)
  have hdeg3 : ∀ u : Fin n, ((H.distAtMostThree).neighborSet u).ncard < Δ ^ 3 + 1 :=
    fun u ↦ Nat.lt_succ_of_le (ncard_neighborSet_distAtMostThree_le hΔ hdeg u)
  obtain ⟨c, hc⟩ := exists_coloring_of_ncard_neighborSet_lt hk H.distAtMostThree hdeg3
  let W : Fin (Δ ^ 3 + 1) → Finset (Fin n) :=
    fun a ↦ Finset.univ.filter (fun v ↦ c v = a)
  have hnot_adj3 : ∀ a : Fin (Δ ^ 3 + 1), ∀ x ∈ W a, ∀ y ∈ W a,
      ¬ (H.distAtMostThree).Adj x y := by
    intro a x hx y hy hadj
    have hcx : c x = a := (Finset.mem_filter.mp hx).2
    have hcy : c y = a := (Finset.mem_filter.mp hy).2
    exact hc hadj (hcx.trans hcy.symm)
  refine ⟨W, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    rw [Finset.disjoint_left]
    intro x hxa hxb
    have hcx : c x = a := (Finset.mem_filter.mp hxa).2
    have hcy : c x = b := (Finset.mem_filter.mp hxb).2
    exact hab (hcx.symm.trans hcy)
  · ext x
    simp only [W, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, exists_eq']
  · intro a x hx y hy hadj
    exact hnot_adj3 a x hx y hy (H.le_distAtMostThree hadj)
  · intro a x hx y hy hne z ⟨hxz, hyz⟩
    refine hnot_adj3 a x hx y hy ?_
    exact distAtMostThree_adj.mpr ⟨hne, Or.inr (Or.inl ⟨z, hxz, hyz.symm⟩)⟩
  · intro a x hx y hy hne z₁ z₂ hxz₁ hyz₂ hz₁z₂
    refine hnot_adj3 a x hx y hy ?_
    exact distAtMostThree_adj.mpr ⟨hne, Or.inr (Or.inr ⟨z₁, z₂, hxz₁, hz₁z₂, hyz₂.symm⟩)⟩

end DegreeBoundAndColoring

/-! ### 4. Concrete Separation Witnesses on the Five-Vertex Path -/

section SeparationWitnesses

/-- The five-vertex path graph $P_5$ on `Fin 5` with edges `{0, 1}`, `{1, 2}`, `{2, 3}`, and
`{3, 4}`. -/
def pathGraphFinFive : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel (fun u v : Fin 5 ↦ u.val + 1 = v.val)

/-- Definitional unfolding of `SimpleGraph.pathGraphFinFive`. -/
theorem pathGraphFinFive_def :
    pathGraphFinFive = SimpleGraph.fromRel (fun u v : Fin 5 ↦ u.val + 1 = v.val) :=
  rfl

/-- Two vertices `u, v : Fin 5` are adjacent in `pathGraphFinFive` if and only if their underlying
natural numbers differ by `1`. -/
@[simp]
theorem pathGraphFinFive_adj {u v : Fin 5} :
    pathGraphFinFive.Adj u v ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val := by
  rw [pathGraphFinFive_def, fromRel_adj]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  intro heq
  rw [heq] at h
  omega

/-- Explicit decidability of adjacency in `SimpleGraph.pathGraphFinFive`. -/
@[instance_reducible]
def instDecidableRelPathGraphFinFive : DecidableRel pathGraphFinFive.Adj :=
  inferInstanceAs
    (DecidableRel (SimpleGraph.fromRel (fun u v : Fin 5 ↦ u.val + 1 = v.val)).Adj)

/-- Every vertex of `pathGraphFinFive` has degree at most `2`. -/
theorem ncard_neighborSet_pathGraphFinFive_le (v : Fin 5) :
    (pathGraphFinFive.neighborSet v).ncard ≤ 2 := by
  let f : Bool → Fin 5 :=
    fun b ↦ if b then ⟨min (v.val + 1) 4, by omega⟩ else ⟨v.val - 1, by omega⟩
  have hsub : pathGraphFinFive.neighborSet v ⊆ f '' Set.univ := by
    intro w hw
    rw [mem_neighborSet, pathGraphFinFive_adj] at hw
    rcases hw with h1 | h2
    · refine ⟨true, Set.mem_univ true, ?_⟩
      apply Fin.ext
      simp only [f, ↓reduceIte]
      have hw_lt : w.val < 5 := w.isLt
      omega
    · refine ⟨false, Set.mem_univ false, ?_⟩
      apply Fin.ext
      simp only [f, Bool.false_eq_true, ↓reduceIte]
      omega
  calc
    (pathGraphFinFive.neighborSet v).ncard ≤ (f '' Set.univ).ncard :=
      Set.ncard_le_ncard hsub
    _ ≤ (Set.univ : Set Bool).ncard := Set.ncard_image_le
    _ = 2 := by simp

/-- Vertices `0` and `3` lie at distance `3` in `pathGraphFinFive` and are therefore adjacent in
`pathGraphFinFive.distAtMostThree`. -/
theorem pathGraphFinFive_distAtMostThree_adj_zero_three :
    (pathGraphFinFive.distAtMostThree).Adj 0 3 := by
  rw [distAtMostThree_adj]
  refine ⟨by decide, Or.inr (Or.inr ⟨1, 2, ?_, ?_, ?_⟩)⟩
  · simp
  · simp
  · simp

/-- Vertices `0` and `4` lie at distance `4` in `pathGraphFinFive` and are therefore non-adjacent
in `pathGraphFinFive.distAtMostThree`. -/
theorem not_pathGraphFinFive_distAtMostThree_adj_zero_four :
    ¬ (pathGraphFinFive.distAtMostThree).Adj 0 4 := by
  rw [distAtMostThree_adj]
  rintro ⟨-, h1 | ⟨w, h0w, hw4⟩ | ⟨w₁, w₂, h0w₁, hw₁w₂, hw₂4⟩⟩
  · rw [pathGraphFinFive_adj] at h1
    omega
  · rw [pathGraphFinFive_adj] at h0w hw4
    omega
  · rw [pathGraphFinFive_adj] at h0w₁ hw₁w₂ hw₂4
    omega

end SeparationWitnesses

end SimpleGraph

end
