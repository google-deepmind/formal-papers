module

public import PaperLib.Combinatorics.SimpleGraph.EquitableColoring
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Equitable

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Equitable Graph Coloring and the Hajnal–Szemerédi Theorem

This module develops finite fiber-based equitable vertex colorings of finite simple graphs
(building directly on `SimpleGraph.Coloring.IsEquitable` and `SimpleGraph.EquitablyColorable`
from `PaperLib.Combinatorics.SimpleGraph.EquitableColoring`) and proves the
**Hajnal–Szemerédi Theorem** (1970) unconditionally under standard Lean axioms via the
combinatorial proof of
Kierstead and Kostochka (2008): every finite simple graph `G` with `G.maxDegree < k` admits a
proper `k`-coloring whose color classes differ in cardinality by at most `1`.

## Main declarations

- `SimpleGraph.Coloring.fiber`: color class finset `{v : V | c v = i}` with `fiber_def`,
  `mem_fiber`, `isIndepSet_fiber`, `pairwiseDisjoint_fiber`, `biUnion_fiber`, `sum_card_fiber`,
  and `fiber_coloringCongr`.
- `SimpleGraph.Coloring.IsEquitableColoring`: `∀ i j, #(c.fiber i) ≤ #(c.fiber j) + 1`, with
  `isEquitableColoring_iff_isEquitable`, `Set.EquitableOn` equivalence, exact fiber size `s` when
  `Fintype.card V = Fintype.card α * s`, and bounds `Fintype.card V / k ≤ #(c.fiber i)` and
  `#(c.fiber i) ≤ (Fintype.card V + k - 1) / k`.
- Additional finite-graph `SimpleGraph.EquitablyColorable` lemmas: `EquitablyColorable.anti_left`,
  `equitablyColorable_iff_exists_card_fiber_eq`, `equitablyColorable_one_iff`, and
  `equitablyColorable_of_card_le`.
- `SimpleGraph.equitablyColorable_of_forall_degree_lt`,
  `SimpleGraph.equitablyColorable_succ_of_maxDegree_le`,
  `SimpleGraph.equitablyColorable_of_maxDegree_lt`, `SimpleGraph.hajnal_szemeredi`, and
  `SimpleGraph.exists_equitable_indepSet_partition_of_maxDegree_lt`: the Hajnal–Szemerédi theorem
  and its equitable independent-set partition corollary.
- Concrete `[Nontrivial]` positive and sharpness witnesses on `K₄` and `K₃,₃`.

## References

* Vasileios Nakos, Hung Q. Ngo, Charalampos E. Tsourakakis, *Targeted Least Cardinality
  Candidate Key for Relational Databases*, arXiv:2408.13540 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped Finset Nat

namespace SimpleGraph

/-! ### Color Class Fibers -/

section Fiber

variable {V W α β : Type*} {G G₁ G₂ : SimpleGraph V} {H : SimpleGraph W}

/-- The finite color class `{v : V | c v = i}` of color `i` under a proper coloring
`c : G.Coloring α` of a finite graph `G`. -/
def Coloring.fiber [Fintype V] [DecidableEq α] (c : G.Coloring α) (i : α) : Finset V :=
  Finset.univ.filter (fun v ↦ c v = i)

theorem Coloring.fiber_def [Fintype V] [DecidableEq α] (c : G.Coloring α) (i : α) :
    c.fiber i = Finset.univ.filter (fun v ↦ c v = i) := rfl

@[simp, grind =]
theorem Coloring.mem_fiber [Fintype V] [DecidableEq α] (c : G.Coloring α) (i : α) (v : V) :
    v ∈ c.fiber i ↔ c v = i := by simp [fiber_def]

@[simp]
theorem Coloring.coe_fiber [Fintype V] [DecidableEq α] (c : G.Coloring α) (i : α) :
    (c.fiber i : Set V) = c.colorClass i := by ext v; simp [Coloring.colorClass]

/-- The cardinality of `c.fiber i` equals `Fintype.card (c.colorClass i)`. -/
theorem Coloring.card_fiber_eq_card_colorClass [Fintype V] [DecidableEq α] (c : G.Coloring α)
    (i : α) : #(c.fiber i) = Fintype.card (c.colorClass i) := by
  rw [← Set.toFinset_card]; congr 1; ext v; simp only [mem_fiber, Set.mem_toFinset]; rfl

/-- Every color class fiber of a proper coloring is an independent set in `G`. -/
theorem Coloring.isIndepSet_fiber [Fintype V] [DecidableEq α] (c : G.Coloring α) (i : α) :
    G.IsIndepSet (c.fiber i : Set V) := by rw [coe_fiber]; exact c.isIndepSet_colorClass i

/-- Distinct colors have disjoint fibers. -/
theorem Coloring.disjoint_fiber [Fintype V] [DecidableEq α] (c : G.Coloring α) {i j : α}
    (hij : i ≠ j) : Disjoint (c.fiber i) (c.fiber j) :=
  Finset.disjoint_left.mpr fun _ hvi hvj ↦
    hij ((c.mem_fiber i _).mp hvi |>.symm.trans ((c.mem_fiber j _).mp hvj))

/-- The family of color class fibers of a proper coloring is pairwise disjoint. -/
theorem Coloring.pairwiseDisjoint_fiber [Fintype V] [DecidableEq α] (c : G.Coloring α) :
    (Set.univ : Set α).PairwiseDisjoint c.fiber := fun _ _ _ _ hij ↦ c.disjoint_fiber hij

@[simp]
theorem Coloring.biUnion_fiber [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    (c : G.Coloring α) : Finset.univ.biUnion c.fiber = Finset.univ := by ext v; simp

/-- The fiber cardinalities of a proper coloring over a finite color set sum to
`Fintype.card V`. -/
@[simp]
theorem Coloring.sum_card_fiber [Fintype V] [Fintype α] [DecidableEq α] (c : G.Coloring α) :
    ∑ i : α, #(c.fiber i) = Fintype.card V := by
  classical
  rw [← Finset.card_biUnion (c.pairwiseDisjoint_fiber.subset (Set.subset_univ _)),
    c.biUnion_fiber, Finset.card_univ]

@[simp]
theorem Coloring.fiber_comap_ofLE [Fintype V] [DecidableEq α] (hle : G₁ ≤ G₂)
    (c : G₂.Coloring α) (i : α) : (c.comap (.ofLE hle)).fiber i = c.fiber i := rfl

/-- Transporting a coloring along a graph isomorphism `e : G ≃g H` and color equivalence
`σ : α ≃ β` maps `c.fiber i` to `(coloringCongr e σ c).fiber (σ i)` via `e.toEquiv`. -/
theorem Coloring.fiber_coloringCongr [Fintype V] [Fintype W] [DecidableEq α] [DecidableEq β]
    (e : G ≃g H) (σ : α ≃ β) (c : G.Coloring α) (i : α) :
    (coloringCongr e σ c).fiber (σ i) = (c.fiber i).map e.toEquiv.toEmbedding := by
  ext w; simp only [mem_fiber, Finset.mem_map, Equiv.coe_toEmbedding]
  refine ⟨fun hw ↦ ⟨e.symm w, σ.injective ((rfl : (coloringCongr e σ c) w = σ (c (e.symm w))) ▸ hw),
    e.apply_symm_apply w⟩, ?_⟩
  rintro ⟨v, hv, rfl⟩; change σ (c (e.symm (e v))) = σ i; rw [e.symm_apply_apply, hv]

@[simp]
theorem Coloring.card_fiber_coloringCongr [Fintype V] [Fintype W] [DecidableEq α] [DecidableEq β]
    (e : G ≃g H) (σ : α ≃ β) (c : G.Coloring α) (i : α) :
    #((coloringCongr e σ c).fiber (σ i)) = #(c.fiber i) := by
  rw [c.fiber_coloringCongr e σ i, Finset.card_map]

end Fiber

/-! ### Equitable Vertex Colorings and Equitable Colorability -/

section EquitableColoring

variable {V W α β : Type*} {G G₁ G₂ : SimpleGraph V} {H : SimpleGraph W}

/-- A proper coloring `c : G.Coloring α` of a finite graph `G` is *equitable* if any two color
class fibers differ in cardinality by at most `1`. -/
def Coloring.IsEquitableColoring [Fintype V] [DecidableEq α] (c : G.Coloring α) : Prop :=
  ∀ i j : α, #(c.fiber i) ≤ #(c.fiber j) + 1

theorem Coloring.isEquitableColoring_def [Fintype V] [DecidableEq α] (c : G.Coloring α) :
    c.IsEquitableColoring ↔ ∀ i j : α, #(c.fiber i) ≤ #(c.fiber j) + 1 := Iff.rfl

@[simp, grind =]
theorem Coloring.isEquitableColoring_iff [Fintype V] [DecidableEq α] {c : G.Coloring α} :
    c.IsEquitableColoring ↔ ∀ i j : α, #(c.fiber i) ≤ #(c.fiber j) + 1 := Iff.rfl

/-- On a finite vertex type, `Coloring.IsEquitableColoring` is equivalent to the general
`Coloring.IsEquitable` predicate from `EquitableColoring`. -/
theorem Coloring.isEquitableColoring_iff_isEquitable [Fintype V] [DecidableEq α]
    {c : G.Coloring α} : c.IsEquitableColoring ↔ c.IsEquitable :=
  (Coloring.isEquitable_iff_card_filter (c := c)).symm

/-- Characterization of `SimpleGraph.Coloring.IsEquitableColoring` via Mathlib's
`Set.EquitableOn`. -/
theorem Coloring.isEquitableColoring_iff_equitableOn [Fintype V] [DecidableEq α]
    (c : G.Coloring α) :
    c.IsEquitableColoring ↔ (Set.univ : Set α).EquitableOn (fun i ↦ #(c.fiber i)) := by
  simp [Set.EquitableOn]

/-- Equitability of a proper coloring is preserved under graph isomorphism and color
equivalence. -/
theorem Coloring.isEquitableColoring_coloringCongr_iff [Fintype V] [Fintype W] [DecidableEq α]
    [DecidableEq β] (e : G ≃g H) (σ : α ≃ β) (c : G.Coloring α) :
    (coloringCongr e σ c).IsEquitableColoring ↔ c.IsEquitableColoring := by
  refine ⟨fun h i j ↦ by simpa only [card_fiber_coloringCongr] using h (σ i) (σ j), fun h i j ↦ ?_⟩
  have hij := h (σ.symm i) (σ.symm j)
  have hi := c.card_fiber_coloringCongr e σ (σ.symm i)
  have hj := c.card_fiber_coloringCongr e σ (σ.symm j)
  rw [σ.apply_symm_apply] at hi hj; omega

/-- When `Fintype.card V = Fintype.card α * s`, a proper coloring `c : G.Coloring α` is equitable
if and only if every fiber has cardinality `s`. -/
theorem Coloring.isEquitableColoring_iff_forall_card_fiber_eq [Fintype V] [Fintype α]
    [DecidableEq α] {s : ℕ} (c : G.Coloring α) (hV : Fintype.card V = Fintype.card α * s) :
    c.IsEquitableColoring ↔ ∀ i : α, #(c.fiber i) = s := by
  refine ⟨fun hc i ↦ ?_, fun h i j ↦ by rw [h i, h j]; omega⟩
  have hsum : ∑ j : α, #(c.fiber j) = ∑ _j : α, s := by
    rw [c.sum_card_fiber, hV, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : ∀ j ∈ (Finset.univ : Finset α), #(c.fiber j) ≤ s := fun j _ ↦ by
      have := hc j i; omega
    have := Finset.sum_lt_sum hle ⟨i, Finset.mem_univ i, hlt⟩; omega
  · have hge : ∀ j ∈ (Finset.univ : Finset α), s ≤ #(c.fiber j) := fun j _ ↦ by
      have := hc i j; omega
    have := Finset.sum_lt_sum hge ⟨i, Finset.mem_univ i, hgt⟩; omega

/-- Specialization of `isEquitableColoring_iff_forall_card_fiber_eq` to `Fin k`-colorings. -/
theorem Coloring.isEquitableColoring_fin_iff_forall_card_fiber_eq [Fintype V] {k s : ℕ}
    (c : G.Coloring (Fin k)) (hV : Fintype.card V = k * s) :
    c.IsEquitableColoring ↔ ∀ i : Fin k, #(c.fiber i) = s :=
  c.isEquitableColoring_iff_forall_card_fiber_eq (by rwa [Fintype.card_fin])

/-- Lower bound `⌊|V| / k⌋ ≤ #(c.fiber i)` for every fiber of an equitable `k`-coloring
(`1 ≤ k`). -/
theorem Coloring.IsEquitableColoring.div_le_card_fiber [Fintype V] {k : ℕ}
    {c : G.Coloring (Fin k)} (hc : c.IsEquitableColoring) (hk : 1 ≤ k) (i : Fin k) :
    Fintype.card V / k ≤ #(c.fiber i) := by
  have hk0 : 0 < k := hk
  have heq : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).EquitableOn (fun j ↦ #(c.fiber j)) := by
    rw [Finset.coe_univ]; exact (c.isEquitableColoring_iff_equitableOn).mp hc
  simpa [c.sum_card_fiber, hk0.ne'] using Finset.EquitableOn.le heq (Finset.mem_univ i)

/-- Upper bound `#(c.fiber i) ≤ ⌈|V| / k⌉ = (|V| + k - 1) / k` for every fiber of an equitable
`k`-coloring (`1 ≤ k`). -/
theorem Coloring.IsEquitableColoring.card_fiber_le_ceil_div [Fintype V] {k : ℕ}
    {c : G.Coloring (Fin k)} (hc : c.IsEquitableColoring) (hk : 1 ≤ k) (i : Fin k) :
    #(c.fiber i) ≤ (Fintype.card V + k - 1) / k := by
  have hsum : ∑ _j : Fin k, #(c.fiber i) ≤ ∑ j : Fin k, (#(c.fiber j) + if j = i then 0 else 1) :=
    Finset.sum_le_sum fun j _ ↦ by
      by_cases hji : j = i
      · simp [hji]
      · simp only [hji, ↓reduceIte]; exact hc i j
  have hite : ∑ j : Fin k, (if j = i then 0 else 1) = k - 1 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]; simp only [↓reduceIte, add_zero]
    have h1 : ∀ j ∈ (Finset.univ : Finset (Fin k)).erase i, (if j = i then 0 else 1) = 1 :=
      fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_add_distrib,
    c.sum_card_fiber, hite] at hsum
  calc #(c.fiber i) = k * #(c.fiber i) / k := (Nat.mul_div_cancel_left _ hk).symm
    _ ≤ (Fintype.card V + k - 1) / k := Nat.div_le_div_right (by omega)

/-- On a finite graph, `EquitablyColorable` is equivalent to the existence of a coloring satisfying
`Coloring.IsEquitableColoring`. -/
theorem equitablyColorable_iff_isEquitableColoring [Fintype V] {k : ℕ} :
    G.EquitablyColorable k ↔ ∃ c : G.Coloring (Fin k), c.IsEquitableColoring :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨c, Coloring.isEquitableColoring_iff_isEquitable.mpr hc⟩,
   fun ⟨c, hc⟩ ↦ ⟨c, Coloring.isEquitableColoring_iff_isEquitable.mp hc⟩⟩

/-- Equitable `k`-colorability is downward monotone with respect to subgraph inclusion
`G₁ ≤ G₂`. -/
theorem EquitablyColorable.anti_left (hle : G₁ ≤ G₂) {k : ℕ}
    (h : G₂.EquitablyColorable k) : G₁.EquitablyColorable k :=
  h.mono hle

/-- When `Fintype.card V = k * s`, `G` is equitably `k`-colorable if and only if it admits a
proper `Fin k`-coloring whose fibers all have cardinality `s`. -/
theorem equitablyColorable_iff_exists_card_fiber_eq [Fintype V] {k s : ℕ}
    (hV : Fintype.card V = k * s) :
    G.EquitablyColorable k ↔ ∃ c : G.Coloring (Fin k), ∀ i : Fin k, #(c.fiber i) = s := by
  simp_rw [equitablyColorable_iff_isEquitableColoring,
    Coloring.isEquitableColoring_fin_iff_forall_card_fiber_eq _ hV]

/-- A graph is equitably `1`-colorable if and only if it is edgeless (`G = ⊥`). -/
theorem equitablyColorable_one_iff : G.EquitablyColorable 1 ↔ G = ⊥ :=
  ⟨fun h ↦ colorable_one_iff.mp h.colorable, fun h ↦
    let ⟨c⟩ := colorable_one_iff.mpr h
    ⟨c, fun i j ↦ by rw [Subsingleton.elim i j]; exact le_self_add⟩⟩

/-- Every finite graph on at most `k` vertices is equitably `k`-colorable. -/
theorem equitablyColorable_of_card_le [Fintype V] {k : ℕ} (hV : Fintype.card V ≤ k) :
    G.EquitablyColorable k := by
  rw [equitablyColorable_iff_isEquitableColoring]
  let emb : V ↪ Fin k := (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb hV)
  let c : G.Coloring (Fin k) := Coloring.mk emb fun hadj hEq ↦ hadj.ne (emb.injective hEq)
  refine ⟨c, fun i j ↦ ?_⟩
  have hi : #(c.fiber i) ≤ 1 := Finset.card_le_one_iff.mpr fun {u v} hu hv ↦
    emb.injective (((c.mem_fiber i u).mp hu).trans ((c.mem_fiber i v).mp hv).symm)
  omega

end EquitableColoring

/-! ### Private Kierstead–Kostochka Proof Infrastructure -/

section KiersteadKostochka

universe u
variable {V : Type u} {G : SimpleGraph V} {r s : ℕ} {P P₁ P₂ : Fin r → Finset V}

private lemma card_neighborFinset_inter_eq_sum [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (y : V) (X : Finset V) : #(G.neighborFinset y ∩ X) = ∑ x ∈ X, if G.Adj y x then 1 else 0 := by
  rw [← Finset.card_filter]; congr 1; ext x; simp [mem_neighborFinset, and_comm]

private lemma sum_card_neighborFinset_inter [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (X Y : Finset V) : ∑ y ∈ Y, #(G.neighborFinset y ∩ X) = ∑ x ∈ X, #(G.neighborFinset x ∩ Y) := by
  simp_rw [card_neighborFinset_inter_eq_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp only [adj_comm]

private abbrev NoEqCol (G : SimpleGraph V) [Fintype V] (r s : ℕ) : Prop :=
  ¬ ∃ c : G.Coloring (Fin r), ∀ i : Fin r, #(c.fiber i) = s

private lemma coloring_of_indep_partition [Fintype V] {Q : Fin r → Finset V}
    (hdisj : (Set.univ : Set (Fin r)).PairwiseDisjoint Q) (hcov : ∀ v : V, ∃ i : Fin r, v ∈ Q i)
    (hind : ∀ i : Fin r, G.IsIndepSet (Q i : Set V)) (hcard : ∀ i : Fin r, #(Q i) = s) :
    ∃ c : G.Coloring (Fin r), ∀ i : Fin r, #(c.fiber i) = s := by
  classical
  let col : V → Fin r := fun v ↦ Classical.choose (hcov v)
  have hmem : ∀ v : V, v ∈ Q (col v) := fun v ↦ Classical.choose_spec (hcov v)
  let c : G.Coloring (Fin r) := Coloring.mk col fun {u v} hadj hEq ↦
    hind (col u) (hmem u) (hEq ▸ hmem v) hadj.ne hadj
  refine ⟨c, fun i ↦ ?_⟩
  have hfib : c.fiber i = Q i := by
    ext v; simp only [Coloring.mem_fiber]; refine ⟨fun hv ↦ hv ▸ hmem v, fun hvi ↦ ?_⟩
    by_contra hne; exact Finset.disjoint_left.mp (hdisj trivial trivial hne) (hmem v) hvi
  rw [hfib, hcard i]

private lemma isIndepSet_insert_of_forall_not_adj [DecidableEq V] {S : Finset V} {x : V}
    (hS : G.IsIndepSet (S : Set V)) (hx : ∀ z ∈ S, ¬ G.Adj x z) :
    G.IsIndepSet (insert x S : Finset V) := fun a ha b hb hab hadj ↦ by
  rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
  exacts [hab rfl, hx b hb' hadj, hx a ha' hadj.symm, hS ha' hb' hab hadj]

private structure IsAlmostEquitable (G : SimpleGraph V) {r : ℕ} (s : ℕ)
    (P : Fin r → Finset V) (i₀ : Fin r) (x₀ : V) : Prop where
  notMem : ∀ i : Fin r, x₀ ∉ P i
  pairwiseDisjoint : (Set.univ : Set (Fin r)).PairwiseDisjoint P
  cover : ∀ v : V, v ≠ x₀ → ∃ i : Fin r, v ∈ P i
  isIndepSet : ∀ i : Fin r, G.IsIndepSet (P i : Set V)
  card_target : #(P i₀) = s - 1
  card_other : ∀ i : Fin r, i ≠ i₀ → #(P i) = s

private lemma false_of_isAlmostEquitable_of_no_adj [Fintype V] (hs : 1 ≤ s) (hno : NoEqCol G r s)
    {u : Fin r} {x₀ : V} (hcfg : IsAlmostEquitable G s P u x₀)
    (hx₀ : ∀ z ∈ P u, ¬ G.Adj x₀ z) : False := by
  classical
  let Q : Fin r → Finset V := fun i ↦ if i = u then insert x₀ (P u) else P i
  refine hno (coloring_of_indep_partition (Q := Q) ?_ ?_ ?_ ?_)
  · intro i _ j _ hij; refine Finset.disjoint_left.mpr fun v hvi hvj ↦ ?_
    have hmem : ∀ k, v ∈ Q k → (v = x₀ ∧ k = u) ∨ v ∈ P k := fun k hvk ↦ by
      dsimp only [Q] at hvk; split_ifs at hvk with hku
      exacts [(Finset.mem_insert.mp hvk).elim (fun h ↦ Or.inl ⟨h, hku⟩)
        (fun h ↦ Or.inr (hku ▸ h)), Or.inr hvk]
    rcases hmem i hvi with ⟨rfl, rfl⟩ | hviP <;> rcases hmem j hvj with ⟨hvx, rfl⟩ | hvjP
    exacts [hij rfl, hcfg.notMem j hvjP, hcfg.notMem i (hvx ▸ hviP),
      Finset.disjoint_left.mp (hcfg.pairwiseDisjoint trivial trivial hij) hviP hvjP]
  · intro v; by_cases hv : v = x₀
    · exact ⟨u, by simp [Q, hv]⟩
    · obtain ⟨i, hi⟩ := hcfg.cover v hv; refine ⟨i, ?_⟩; dsimp only [Q]; split_ifs with hiu
      exacts [hiu ▸ Finset.mem_insert_of_mem hi, hi]
  · intro i; dsimp only [Q]; split_ifs with hiu
    exacts [isIndepSet_insert_of_forall_not_adj (hcfg.isIndepSet u) hx₀, hcfg.isIndepSet i]
  · intro i; dsimp only [Q]; split_ifs with hiu
    · rw [Finset.card_insert_of_notMem (hcfg.notMem u), hcfg.card_target]; omega
    · exact hcfg.card_other i hiu

private lemma move_almostEquitable [DecidableEq V] (hs : 1 ≤ s) {u w : Fin r} {x₀ x : V}
    (hcfg : IsAlmostEquitable G s P u x₀) (hwu : w ≠ u) (hxw : x ∈ P w)
    (hxnadj : ∀ z ∈ P u, ¬ G.Adj x z) :
    ∃ P' : Fin r → Finset V, IsAlmostEquitable G s P' w x₀ ∧ P' w = (P w).erase x ∧
      (∀ c, c ≠ w → c ≠ u → P' c = P c) := by
  let P' : Fin r → Finset V := fun c ↦
    if c = w then (P w).erase x else if c = u then insert x (P u) else P c
  have hx_mem : ∀ c, x ∈ P' c → c = u := fun c hxc ↦ by
    by_contra hnu; by_cases hcw : c = w
    · simp only [P', hcw, ↓reduceIte, Finset.mem_erase] at hxc; exact hxc.1 rfl
    · simp only [P', hcw, hnu, ↓reduceIte] at hxc
      exact Finset.disjoint_left.mp (hcfg.pairwiseDisjoint trivial trivial (Ne.symm hcw)) hxw hxc
  have hsub : ∀ c, P' c ⊆ insert x (P c) := fun c z hz ↦ by
    dsimp only [P'] at hz; split_ifs at hz with hcw hcu
    exacts [Finset.mem_insert_of_mem (hcw ▸ Finset.mem_of_mem_erase hz), hcu ▸ hz,
      Finset.mem_insert_of_mem hz]
  refine ⟨P', ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by simp [P'], fun c hcw hcu ↦ by simp [P', hcw, hcu]⟩
  · intro c; dsimp only [P']; split_ifs with hcw hcu
    exacts [fun h ↦ hcfg.notMem w (Finset.mem_of_mem_erase h),
      fun h ↦ (Finset.mem_insert.mp h).elim (fun hx ↦ hcfg.notMem w (hx ▸ hxw)) (hcfg.notMem u),
      hcfg.notMem c]
  · intro c₁ _ c₂ _ hne; refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    rcases Finset.mem_insert.mp (hsub c₁ hz₁) with rfl | hz₁P
    · exact hne ((hx_mem c₁ hz₁).trans (hx_mem c₂ hz₂).symm)
    · rcases Finset.mem_insert.mp (hsub c₂ hz₂) with rfl | hz₂P
      exacts [hne ((hx_mem c₁ hz₁).trans (hx_mem c₂ hz₂).symm),
        Finset.disjoint_left.mp (hcfg.pairwiseDisjoint trivial trivial hne) hz₁P hz₂P]
  · intro v hv; by_cases hvx : v = x
    · exact ⟨u, by simp [P', hvx, hwu.symm]⟩
    · obtain ⟨c, hc⟩ := hcfg.cover v hv; refine ⟨c, ?_⟩; dsimp only [P']; split_ifs with hcw hcu
      exacts [Finset.mem_erase.mpr ⟨hvx, hcw ▸ hc⟩, Finset.mem_insert_of_mem (hcu ▸ hc), hc]
  · intro c; dsimp only [P']; split_ifs with hcw hcu
    exacts [(hcfg.isIndepSet w).mono fun _ hz ↦ Finset.mem_of_mem_erase hz,
      isIndepSet_insert_of_forall_not_adj (hcfg.isIndepSet u) hxnadj, hcfg.isIndepSet c]
  · simp only [P', ↓reduceIte, Finset.card_erase_of_mem hxw, hcfg.card_other w hwu]
  · intro c hcw; simp only [P', hcw, ↓reduceIte]; split_ifs with hcu
    · rw [Finset.card_insert_of_notMem
        (Finset.disjoint_left.mp (hcfg.pairwiseDisjoint trivial trivial hwu) hxw),
        hcfg.card_target]; omega
    · exact hcfg.card_other c hcu

private def AuxAdj (G : SimpleGraph V) {r : ℕ} (P : Fin r → Finset V) (i j : Fin r) : Prop :=
  i ≠ j ∧ ∃ x ∈ P i, ∀ w ∈ P j, ¬ G.Adj x w

private inductive AuxWalk (G : SimpleGraph V) {r : ℕ} (P : Fin r → Finset V)
    (S : Finset (Fin r)) : Fin r → Fin r → List (Fin r) → Prop
  | nil {u : Fin r} (hu : u ∈ S) : AuxWalk G P S u u [u]
  | cons {u w v : Fin r} {L : List (Fin r)} (hu : u ∈ S) (hadj : AuxAdj G P u w)
      (hw : AuxWalk G P S w v L) : AuxWalk G P S u v (u :: L)

private lemma AuxWalk.start_mem_list {S : Finset (Fin r)} {u v : Fin r} {L : List (Fin r)}
    (hw : AuxWalk G P S u v L) : u ∈ L := by cases hw <;> simp

private lemma AuxWalk.start_mem {S : Finset (Fin r)} {u v : Fin r} {L : List (Fin r)}
    (hw : AuxWalk G P S u v L) : u ∈ S := by cases hw <;> assumption

private lemma AuxWalk.end_mem {S : Finset (Fin r)} {u v : Fin r} {L : List (Fin r)}
    (hw : AuxWalk G P S u v L) : v ∈ S := by induction hw <;> assumption

private lemma AuxWalk.mem_of_mem_list {S : Finset (Fin r)} {u v z : Fin r} {L : List (Fin r)}
    (hw : AuxWalk G P S u v L) (hz : z ∈ L) : z ∈ S := by
  induction hw with
  | nil hu => exact List.mem_singleton.mp hz ▸ hu
  | cons ha _ _ ih => exact (List.mem_cons.mp hz).elim (· ▸ ha) ih

private lemma AuxWalk.of_forall_mem {S₁ S₂ : Finset (Fin r)} {u v : Fin r} {L : List (Fin r)}
    (hw : AuxWalk G P S₁ u v L) (hall : ∀ z ∈ L, z ∈ S₂) : AuxWalk G P S₂ u v L := by
  induction hw with
  | nil _ => exact .nil (hall _ (List.mem_singleton_self _))
  | cons _ hadj _ ih =>
    exact .cons (hall _ List.mem_cons_self) hadj (ih fun z hz ↦ hall z (List.mem_cons_of_mem _ hz))

private lemma AuxWalk.of_forall_auxAdj {S : Finset (Fin r)} {u v : Fin r} {L : List (Fin r)}
    (hw : AuxWalk G P₁ S u v L) (hadj_imp : ∀ a ∈ S, ∀ b ∈ S, AuxAdj G P₁ a b → AuxAdj G P₂ a b) :
    AuxWalk G P₂ S u v L := by
  induction hw with
  | nil hu => exact .nil hu
  | cons hu hadj htail ih => exact .cons hu (hadj_imp _ hu _ htail.start_mem hadj) ih

private lemma AuxWalk.suffix_of_mem {S : Finset (Fin r)} {u v z : Fin r} {L : List (Fin r)}
    (hw : AuxWalk G P S u v L) (hz : z ∈ L) :
    ∃ M : List (Fin r), List.Sublist M L ∧ AuxWalk G P S z v M := by
  induction hw with
  | @nil u₀ hu => rw [List.mem_singleton] at hz; subst hz; exact ⟨[z], List.Sublist.refl _, .nil hu⟩
  | @cons a _ _ tail ha hadj htail ih =>
    rcases List.mem_cons.mp hz with rfl | hmem
    · exact ⟨z :: tail, List.Sublist.refl _, .cons ha hadj htail⟩
    · obtain ⟨M, hsub, hM⟩ := ih hmem; exact ⟨M, List.sublist_cons_of_sublist a hsub, hM⟩

private lemma AuxWalk.toNodup {S : Finset (Fin r)} {u v : Fin r} {L : List (Fin r)}
    (hw : AuxWalk G P S u v L) :
    ∃ M : List (Fin r), List.Sublist M L ∧ M.Nodup ∧ AuxWalk G P S u v M := by
  induction hw with
  | @nil u₀ hu => exact ⟨[u₀], List.Sublist.refl _, List.nodup_singleton u₀, .nil hu⟩
  | @cons a _ _ _ ha hadj _ ih =>
    obtain ⟨M, hsub, hnd, hM⟩ := ih
    exact if haM : a ∈ M then let ⟨M', hsub', hM'⟩ := hM.suffix_of_mem haM
      ⟨M', hsub'.trans (List.sublist_cons_of_sublist a hsub), hnd.sublist hsub', hM'⟩
    else ⟨a :: M, hsub.cons_cons a, List.nodup_cons.mpr ⟨haM, hnd⟩, .cons ha hadj hM⟩

private def ReachableIn (G : SimpleGraph V) {r : ℕ} (P : Fin r → Finset V)
    (S : Finset (Fin r)) (u v : Fin r) : Prop :=
  ∃ L : List (Fin r), L.Nodup ∧ AuxWalk G P S u v L

private lemma ReachableIn.refl {S : Finset (Fin r)} {u : Fin r} (hu : u ∈ S) :
    ReachableIn G P S u u := ⟨[u], List.nodup_singleton u, .nil hu⟩

private lemma ReachableIn.mono {S₁ S₂ : Finset (Fin r)} (hsub : S₁ ⊆ S₂) {u v : Fin r}
    (h : ReachableIn G P S₁ u v) : ReachableIn G P S₂ u v :=
  let ⟨L, hnd, hw⟩ := h; ⟨L, hnd, hw.of_forall_mem fun _ hz ↦ hsub (hw.mem_of_mem_list hz)⟩

private lemma ReachableIn.step_left {S : Finset (Fin r)} {u w v : Fin r} (hu : u ∈ S)
    (hadj : AuxAdj G P u w) (hw : ReachableIn G P S w v) : ReachableIn G P S u v :=
  let ⟨_, _, hL⟩ := hw; let ⟨M, _, hnd, hM⟩ := (AuxWalk.cons hu hadj hL).toNodup; ⟨M, hnd, hM⟩

private lemma shift_auxWalk (hs : 1 ≤ s) {S : Finset (Fin r)} {u i₀ : Fin r} {x₀ : V}
    {L : List (Fin r)} (hw : AuxWalk G P S u i₀ L) (hcfg : IsAlmostEquitable G s P i₀ x₀)
    (hnd : L.Nodup) : ∃ P' : Fin r → Finset V,
      IsAlmostEquitable G s P' u x₀ ∧ P' u ⊆ P u ∧ ∀ c, c ∉ L → P' c = P c := by
  classical
  induction hw with
  | nil _ => exact ⟨P, hcfg, Finset.Subset.refl _, fun _ _ ↦ rfl⟩
  | @cons a b _ tail _ hadj htail ih =>
    obtain ⟨ha_not, htail_nd⟩ := List.nodup_cons.mp hnd
    obtain ⟨P₁, hcfg₁, hsub₁, heq₁⟩ := ih hcfg htail_nd
    obtain ⟨hab, x, hxa, hxnadj⟩ := hadj
    obtain ⟨P', hcfg', hP'a, hP'other⟩ := move_almostEquitable hs hcfg₁ hab
      (heq₁ a ha_not ▸ hxa) (fun z hz ↦ hxnadj z (hsub₁ hz))
    refine ⟨P', hcfg', hP'a ▸ heq₁ a ha_not ▸ Finset.erase_subset _ _, fun c hc ↦ ?_⟩
    have hctail : c ∉ tail := fun h ↦ hc (List.mem_cons_of_mem a h)
    rw [hP'other c (fun h ↦ hc (h ▸ List.mem_cons_self))
      (fun h ↦ hctail (h ▸ htail.start_mem_list)), heq₁ c hctail]

private noncomputable def reachSet (G : SimpleGraph V) {r : ℕ}
    (P : Fin r → Finset V) (i₀ : Fin r) : Finset (Fin r) := by
  classical exact Finset.univ.filter (fun i ↦ ReachableIn G P Finset.univ i i₀)

@[simp]
private lemma mem_reachSet {i₀ i : Fin r} :
    i ∈ reachSet G P i₀ ↔ ReachableIn G P Finset.univ i i₀ := by simp [reachSet]

private noncomputable def nonReachSet (G : SimpleGraph V) {r : ℕ}
    (P : Fin r → Finset V) (i₀ : Fin r) : Finset (Fin r) := Finset.univ \ reachSet G P i₀

@[simp]
private lemma mem_nonReachSet {i₀ i : Fin r} : i ∈ nonReachSet G P i₀ ↔ i ∉ reachSet G P i₀ := by
  simp [nonReachSet]

private lemma i₀_mem_reachSet (G : SimpleGraph V) (P : Fin r → Finset V) (i₀ : Fin r) :
    i₀ ∈ reachSet G P i₀ := mem_reachSet.mpr (.refl (Finset.mem_univ i₀))

private lemma card_reachSet_add_card_nonReachSet (P : Fin r → Finset V) (i₀ : Fin r) :
    #(reachSet G P i₀) + #(nonReachSet G P i₀) = r := by
  rw [nonReachSet, ← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
    Finset.union_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]

private lemma reachableIn_univ_iff_reachSet {i₀ u : Fin r} :
    ReachableIn G P Finset.univ u i₀ ↔ ReachableIn G P (reachSet G P i₀) u i₀ :=
  ⟨fun ⟨L, hnd, hw⟩ ↦ ⟨L, hnd, hw.of_forall_mem fun _ hz ↦
    let ⟨M, hsub, hM⟩ := hw.suffix_of_mem hz; mem_reachSet.mpr ⟨M, hnd.sublist hsub, hM⟩⟩,
   fun h ↦ h.mono (Finset.subset_univ _)⟩

private noncomputable def bVerts [DecidableEq V] (G : SimpleGraph V) {r : ℕ}
    (P : Fin r → Finset V) (i₀ : Fin r) (x₀ : V) : Finset V :=
  insert x₀ ((nonReachSet G P i₀).biUnion P)

@[simp]
private lemma mem_bVerts [DecidableEq V] {i₀ : Fin r} {x₀ y : V} :
    y ∈ bVerts G P i₀ x₀ ↔ y = x₀ ∨ ∃ c ∈ nonReachSet G P i₀, y ∈ P c := by simp [bVerts]

private lemma disjoint_bVerts_biUnion_reachSet [DecidableEq V] {i₀ : Fin r} {x₀ : V}
    (hcfg : IsAlmostEquitable G s P i₀ x₀) :
    Disjoint (bVerts G P i₀ x₀) ((reachSet G P i₀).biUnion P) := by
  rw [Finset.disjoint_left]; intro y hyB hyA; obtain ⟨j, hjA, hyj⟩ := Finset.mem_biUnion.mp hyA
  rcases mem_bVerts.mp hyB with rfl | ⟨c, hcB, hyc⟩
  · exact hcfg.notMem j hyj
  · exact Finset.disjoint_left.mp (hcfg.pairwiseDisjoint trivial trivial
      fun (h : c = j) ↦ (mem_nonReachSet.mp hcB) (h ▸ hjA)) hyc hyj

private lemma bVerts_union_biUnion_reachSet [Fintype V] [DecidableEq V] {i₀ : Fin r} {x₀ : V}
    (hcfg : IsAlmostEquitable G s P i₀ x₀) :
    bVerts G P i₀ x₀ ∪ (reachSet G P i₀).biUnion P = Finset.univ := by
  ext v; simp only [Finset.mem_union, mem_bVerts, Finset.mem_biUnion, Finset.mem_univ, iff_true]
  exact if hv : v = x₀ then Or.inl (Or.inl hv) else let ⟨c, hc⟩ := hcfg.cover v hv
    if hcA : c ∈ reachSet G P i₀ then Or.inr ⟨c, hcA, hc⟩
    else Or.inl (Or.inr ⟨c, mem_nonReachSet.mpr hcA, hc⟩)

private lemma card_bVerts [DecidableEq V] {i₀ : Fin r} {x₀ : V}
    (hcfg : IsAlmostEquitable G s P i₀ x₀) :
    #(bVerts G P i₀ x₀) = #(nonReachSet G P i₀) * s + 1 := by
  have hx₀_not : x₀ ∉ (nonReachSet G P i₀).biUnion P := by
    simp only [Finset.mem_biUnion, not_exists, not_and]; exact fun c _ ↦ hcfg.notMem c
  rw [bVerts, Finset.card_insert_of_notMem hx₀_not,
    Finset.card_biUnion (hcfg.pairwiseDisjoint.subset (Set.subset_univ _)),
    Finset.sum_congr rfl (fun c hc ↦ hcfg.card_other c
      fun h ↦ (mem_nonReachSet.mp hc) (h ▸ i₀_mem_reachSet G P i₀)),
    Finset.sum_const, smul_eq_mul]

private lemma nonempty_neighborFinset_inter_of_mem_bVerts [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hs : 1 ≤ s) (hno : NoEqCol G r s) {i₀ j : Fin r} {x₀ y : V}
    (hcfg : IsAlmostEquitable G s P i₀ x₀) (hy : y ∈ bVerts G P i₀ x₀) (hj : j ∈ reachSet G P i₀) :
    (G.neighborFinset y ∩ P j).Nonempty := by
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hnadj : ∀ z ∈ P j, ¬ G.Adj y z := fun z hz hadj ↦
    Finset.notMem_empty z (hemp ▸ Finset.mem_inter.mpr ⟨(mem_neighborFinset G y z).mpr hadj, hz⟩)
  rcases mem_bVerts.mp hy with rfl | ⟨c, hcB, hyc⟩
  · obtain ⟨L, hnd, hw⟩ := mem_reachSet.mp hj
    obtain ⟨P', hcfg', hsub', _⟩ := shift_auxWalk hs hw hcfg hnd
    exact false_of_isAlmostEquitable_of_no_adj hs hno hcfg' fun z hz ↦ hnadj z (hsub' hz)
  · exact (mem_nonReachSet.mp hcB) (mem_reachSet.mpr (ReachableIn.step_left (Finset.mem_univ c)
      ⟨fun h ↦ (mem_nonReachSet.mp hcB) (h ▸ hj), y, hyc, hnadj⟩ (mem_reachSet.mp hj)))

private lemma degree_split_bVerts_reachSet [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {i₀ : Fin r} {x₀ v : V} (hcfg : IsAlmostEquitable G s P i₀ x₀) :
    #(G.neighborFinset v ∩ bVerts G P i₀ x₀) +
      #(G.neighborFinset v ∩ (reachSet G P i₀).biUnion P) = G.degree v := by
  rw [← Finset.card_union_of_disjoint ((disjoint_bVerts_biUnion_reachSet hcfg).mono
      Finset.inter_subset_right Finset.inter_subset_right),
    ← Finset.inter_union_distrib_left, bVerts_union_biUnion_reachSet hcfg,
    Finset.inter_univ, card_neighborFinset_eq_degree]

private lemma card_neighborFinset_inter_biUnion_eq_sum [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {i₀ : Fin r} {x₀ v : V} (hcfg : IsAlmostEquitable G s P i₀ x₀)
    (S : Finset (Fin r)) :
    #(G.neighborFinset v ∩ S.biUnion P) = ∑ j ∈ S, #(G.neighborFinset v ∩ P j) := by
  rw [Finset.inter_biUnion, Finset.card_biUnion]
  exact fun _ _ _ _ hne ↦ (hcfg.pairwiseDisjoint trivial trivial hne).mono
    Finset.inter_subset_right Finset.inter_subset_right

private lemma card_le_inter_biUnion_of_forall [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {i₀ : Fin r} {x₀ v : V} (hcfg : IsAlmostEquitable G s P i₀ x₀) {J S : Finset (Fin r)}
    (hJS : J ⊆ S) (hne : ∀ j ∈ J, (G.neighborFinset v ∩ P j).Nonempty) :
    #J ≤ #(G.neighborFinset v ∩ S.biUnion P) := by
  calc #J = ∑ _j ∈ J, 1 := by simp
    _ ≤ ∑ j ∈ J, #(G.neighborFinset v ∩ P j) :=
        Finset.sum_le_sum fun j hj ↦ Finset.card_pos.mpr (hne j hj)
    _ = #(G.neighborFinset v ∩ J.biUnion P) :=
        (card_neighborFinset_inter_biUnion_eq_sum hcfg J).symm
    _ ≤ #(G.neighborFinset v ∩ S.biUnion P) := Finset.card_le_card
        (Finset.inter_subset_inter_left (Finset.biUnion_subset_biUnion_of_subset_left P hJS))

private lemma card_reachSet_le_inter_of_mem_bVerts [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hs : 1 ≤ s) (hno : NoEqCol G r s) {i₀ : Fin r} {x₀ y : V}
    (hcfg : IsAlmostEquitable G s P i₀ x₀) (hy : y ∈ bVerts G P i₀ x₀) :
    #(reachSet G P i₀) ≤ #(G.neighborFinset y ∩ (reachSet G P i₀).biUnion P) :=
  card_le_inter_biUnion_of_forall hcfg (Finset.Subset.refl _) fun _ hj ↦
    nonempty_neighborFinset_inter_of_mem_bVerts hs hno hcfg hy hj

private lemma one_le_and_lt_card_nonReachSet [Fintype V] [DecidableRel G.Adj] (hs : 1 ≤ s)
    (hdeg : ∀ v, G.degree v < r) (hno : NoEqCol G r s) {i₀ : Fin r} {x₀ : V}
    (hcfg : IsAlmostEquitable G s P i₀ x₀) :
    1 ≤ #(nonReachSet G P i₀) ∧ #(nonReachSet G P i₀) < r := by
  classical
  have ha_pos : 1 ≤ #(reachSet G P i₀) := Finset.card_pos.mpr ⟨i₀, i₀_mem_reachSet G P i₀⟩
  have hab := card_reachSet_add_card_nonReachSet (G := G) P i₀
  have h1 := card_reachSet_le_inter_of_mem_bVerts hs hno hcfg (mem_bVerts.mpr (Or.inl rfl))
  have h2 := degree_split_bVerts_reachSet hcfg (v := x₀); have h3 := hdeg x₀; omega

private abbrev IndHypR (r : ℕ) : Prop :=
  ∀ b' < r, 1 ≤ b' → ∀ (s' : ℕ) {W : Type u} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
    Fintype.card W = b' * s' → (∀ w, H.degree w < b') →
    ∃ c : H.Coloring (Fin b'), ∀ i : Fin b', #(c.fiber i) = s'

private abbrev IsMinNonReach (G : SimpleGraph V) {r : ℕ} (s : ℕ)
    (P : Fin r → Finset V) (i₀ : Fin r) : Prop :=
  ∀ (P' : Fin r → Finset V) (i₀' : Fin r) (x₀' : V),
    IsAlmostEquitable G s P' i₀' x₀' → #(nonReachSet G P i₀) ≤ #(nonReachSet G P' i₀')

private lemma recolor_bVerts_erase [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (hs : 1 ≤ s)
    (ih_r : IndHypR.{u} r) (hdeg : ∀ v, G.degree v < r) (hno : NoEqCol G r s)
    {i₀ : Fin r} {x₀ y : V} (hcfg : IsAlmostEquitable G s P i₀ x₀) (hy : y ∈ bVerts G P i₀ x₀) :
    ∃ QB : Fin r → Finset V, ((nonReachSet G P i₀ : Set (Fin r)).PairwiseDisjoint QB) ∧
      (∀ v ∈ (bVerts G P i₀ x₀).erase y, ∃ c ∈ nonReachSet G P i₀, v ∈ QB c) ∧
      (∀ c ∈ nonReachSet G P i₀, QB c ⊆ (bVerts G P i₀ x₀).erase y) ∧
      (∀ c ∈ nonReachSet G P i₀, G.IsIndepSet (QB c : Set V)) ∧
      (∀ c ∈ nonReachSet G P i₀, #(QB c) = s) := by
  obtain ⟨hb_pos, hb_lt⟩ := one_le_and_lt_card_nonReachSet hs hdeg hno hcfg
  set Sy := (bVerts G P i₀ x₀).erase y
  have hSy_card : Fintype.card (Sy : Set V) = #(nonReachSet G P i₀) * s := by
    rw [← Set.toFinset_card, Finset.toFinset_coe, Finset.card_erase_of_mem hy, card_bVerts hcfg]
    exact Nat.add_sub_cancel _ 1
  have hSy_deg : ∀ u : (Sy : Set V), (G.induce (Sy : Set V)).degree u < #(nonReachSet G P i₀) :=
    fun u ↦ by
      have hle : (G.induce (Sy : Set V)).degree u ≤
          #(G.neighborFinset u.val ∩ bVerts G P i₀ x₀) := by
        rw [← card_neighborFinset_eq_degree]
        exact Finset.card_le_card_of_injOn Subtype.val (fun w hw ↦ Finset.mem_coe.mpr
          (Finset.mem_inter.mpr ⟨(mem_neighborFinset G u.val w.val).mpr
            ((mem_neighborFinset (G.induce (Sy : Set V)) u w).mp hw),
            Finset.mem_of_mem_erase w.property⟩)) fun _ _ _ _ h ↦ Subtype.ext h
      have h1 := card_reachSet_le_inter_of_mem_bVerts hs hno hcfg
          (Finset.mem_of_mem_erase u.property)
      have h2 := degree_split_bVerts_reachSet hcfg (v := u.val)
      have h3 := card_reachSet_add_card_nonReachSet (G := G) P i₀; have h4 := hdeg u.val; omega
  obtain ⟨cB, hcB⟩ := ih_r _ hb_lt hb_pos s (G.induce (Sy : Set V)) hSy_card hSy_deg
  let eB : nonReachSet G P i₀ ≃ Fin #(nonReachSet G P i₀) :=
    Fintype.equivFinOfCardEq (Fintype.card_coe (nonReachSet G P i₀))
  let QB : Fin r → Finset V := fun c ↦ if hc : c ∈ nonReachSet G P i₀ then
    (cB.fiber (eB ⟨c, hc⟩)).map ⟨Subtype.val, Subtype.val_injective⟩ else ∅
  refine ⟨QB, ?_, ?_, ?_, ?_, fun c hc ↦ by simp only [QB, hc, ↓reduceDIte, Finset.card_map, hcB]⟩
  · intro c₁ hc₁ c₂ hc₂ hne; have hc₁B : c₁ ∈ nonReachSet G P i₀ := hc₁
    have hc₂B : c₂ ∈ nonReachSet G P i₀ := hc₂
    change Disjoint (QB c₁) (QB c₂); simp only [QB, hc₁B, hc₂B, ↓reduceDIte, Finset.disjoint_map]
    exact cB.disjoint_fiber fun h ↦ hne (congrArg Subtype.val (eB.injective h))
  · intro v hv; obtain ⟨c, hc⟩ := eB.surjective (cB ⟨v, hv⟩)
    exact ⟨c.val, c.property, by simp only [QB, c.property, ↓reduceDIte, Finset.mem_map,
      Function.Embedding.coeFn_mk]; exact ⟨⟨v, hv⟩, (cB.mem_fiber _ _).mpr hc.symm, rfl⟩⟩
  · intro c hc v hv
    simp only [QB, hc, ↓reduceDIte, Finset.mem_map, Function.Embedding.coeFn_mk] at hv
    rcases hv with ⟨w, _, rfl⟩; exact w.property
  · intro c hc a ha b' hb' hab hadj
    simp only [QB, hc, ↓reduceDIte, Finset.coe_map, Function.Embedding.coeFn_mk,
      Set.mem_image] at ha hb'
    rcases ha with ⟨ua, hua, rfl⟩; rcases hb' with ⟨ub, hub, rfl⟩
    exact cB.isIndepSet_fiber _ hua hub (fun h ↦ hab (congrArg Subtype.val h)) hadj

private noncomputable def domSubtree (G : SimpleGraph V) {r : ℕ}
    (P : Fin r → Finset V) (i₀ i : Fin r) : Finset (Fin r) := by
  classical
  exact (reachSet G P i₀).filter fun u ↦ ¬ ReachableIn G P ((reachSet G P i₀).erase i) u i₀

@[simp]
private lemma mem_domSubtree {i₀ i u : Fin r} : u ∈ domSubtree G P i₀ i ↔
    u ∈ reachSet G P i₀ ∧ ¬ ReachableIn G P ((reachSet G P i₀).erase i) u i₀ := by simp [domSubtree]

private lemma domSubtree_subset_reachSet (P : Fin r → Finset V) (i₀ i : Fin r) :
    domSubtree G P i₀ i ⊆ reachSet G P i₀ := fun _ hu ↦ (mem_domSubtree.mp hu).1

private lemma domSubtree_i₀ (P : Fin r → Finset V) (i₀ : Fin r) :
    domSubtree G P i₀ i₀ = reachSet G P i₀ := by
  ext u; simp only [mem_domSubtree, and_iff_left_iff_imp]
  exact fun _ ⟨_, _, hw⟩ ↦ Finset.notMem_erase i₀ _ hw.end_mem

private lemma mem_domSubtree_self {i₀ i : Fin r} (hi : i ∈ reachSet G P i₀) :
    i ∈ domSubtree G P i₀ i :=
  mem_domSubtree.mpr ⟨hi, fun ⟨_, _, hw⟩ ↦ Finset.notMem_erase i _ hw.start_mem⟩

private lemma i₀_notMem_domSubtree {i₀ i : Fin r} (hne : i ≠ i₀) : i₀ ∉ domSubtree G P i₀ i :=
  fun h ↦ (mem_domSubtree.mp h).2 (.refl (Finset.mem_erase.mpr ⟨hne.symm, i₀_mem_reachSet G P i₀⟩))

private lemma domSubtree_subset_of_mem {i₀ u v : Fin r} (huv : u ∈ domSubtree G P i₀ v) :
    domSubtree G P i₀ u ⊆ domSubtree G P i₀ v := fun z hz ↦ by
  obtain ⟨_, huv_nr⟩ := mem_domSubtree.mp huv; obtain ⟨hzA, hzu_nr⟩ := mem_domSubtree.mp hz
  refine mem_domSubtree.mpr ⟨hzA, fun ⟨L, hnd, hw⟩ ↦ ?_⟩; by_cases huL : u ∈ L
  · obtain ⟨M, hsub, hM⟩ := hw.suffix_of_mem huL; exact huv_nr ⟨M, hnd.sublist hsub, hM⟩
  · exact hzu_nr ⟨L, hnd, hw.of_forall_mem fun w hwL ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ huL (h ▸ hwL), Finset.mem_of_mem_erase (hw.mem_of_mem_list hwL)⟩⟩

private lemma eq_of_mem_domSubtree {i₀ u v : Fin r} (huv : u ∈ domSubtree G P i₀ v)
    (hvu : v ∈ domSubtree G P i₀ u) : u = v := by
  by_contra hne; obtain ⟨hvA, hvu_nr⟩ := mem_domSubtree.mp hvu
  obtain ⟨_, huv_nr⟩ := mem_domSubtree.mp huv
  obtain ⟨L, hnd, hw⟩ := reachableIn_univ_iff_reachSet.mp (mem_reachSet.mp hvA)
  by_cases huL : u ∈ L
  · cases hw with
    | nil _ => exact hne (List.mem_singleton.mp huL)
    | @cons _ _ _ tail _ _ htail =>
      obtain ⟨hv_not_tail, htail_nd⟩ := List.nodup_cons.mp hnd
      obtain ⟨M, hsub, hM⟩ := htail.suffix_of_mem ((List.mem_cons.mp huL).resolve_left hne)
      exact huv_nr ⟨M, htail_nd.sublist hsub, hM.of_forall_mem fun z hzM ↦ Finset.mem_erase.mpr
        ⟨fun hzv ↦ hv_not_tail (hzv ▸ hsub.subset hzM), hM.mem_of_mem_list hzM⟩⟩
  · exact hvu_nr ⟨L, hnd, hw.of_forall_mem fun z hzL ↦ Finset.mem_erase.mpr
      ⟨fun hzu ↦ huL (hzu ▸ hzL), hw.mem_of_mem_list hzL⟩⟩

private lemma auxAdj_mem_domSubtree_of_ne {i₀ c w j : Fin r} (hw : w ∈ domSubtree G P i₀ c)
    (hwc : w ≠ c) (hjA : j ∈ reachSet G P i₀) (hadj : AuxAdj G P w j) :
    j ∈ domSubtree G P i₀ c :=
  mem_domSubtree.mpr ⟨hjA, fun hj_r ↦ (mem_domSubtree.mp hw).2
    (ReachableIn.step_left (Finset.mem_erase.mpr ⟨hwc, (mem_domSubtree.mp hw).1⟩) hadj hj_r)⟩

private def IsTerminalClass (G : SimpleGraph V) {r : ℕ}
    (P : Fin r → Finset V) (i₀ w : Fin r) : Prop :=
  w ∈ reachSet G P i₀ ∧ w ≠ i₀ ∧ domSubtree G P i₀ w = {w}

private lemma IsTerminalClass.reachableIn_erase {i₀ w j : Fin r}
    (hterm : IsTerminalClass G P i₀ w) (hj : j ∈ (reachSet G P i₀).erase w) :
    ReachableIn G P ((reachSet G P i₀).erase w) j i₀ := by
  by_contra hnr; have hmem : j ∈ domSubtree G P i₀ w :=
    mem_domSubtree.mpr ⟨Finset.mem_of_mem_erase hj, hnr⟩
  rw [hterm.2.2, Finset.mem_singleton] at hmem; exact (Finset.ne_of_mem_erase hj) hmem

private lemma exists_isTerminalClass_mem_domSubtree {i₀ c : Fin r} (hcA : c ∈ reachSet G P i₀)
    (hci₀ : c ≠ i₀) : ∃ w ∈ domSubtree G P i₀ c, IsTerminalClass G P i₀ w := by
  obtain ⟨w, hw_mem, hw_min⟩ := Finset.exists_min_image (domSubtree G P i₀ c)
    (fun u ↦ #(domSubtree G P i₀ u)) ⟨c, mem_domSubtree_self hcA⟩
  have hwA : w ∈ reachSet G P i₀ := domSubtree_subset_reachSet P i₀ c hw_mem
  refine ⟨w, hw_mem, hwA, fun h ↦ i₀_notMem_domSubtree hci₀ (h ▸ hw_mem), Finset.Subset.antisymm
    (fun u hu ↦ ?_) (Finset.singleton_subset_iff.mpr (mem_domSubtree_self hwA))⟩
  rw [Finset.mem_singleton]; by_contra huw
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨domSubtree_subset_of_mem hu,
    fun hEq ↦ huw (eq_of_mem_domSubtree hu (hEq ▸ mem_domSubtree_self hwA))⟩)
  have hle := hw_min u (domSubtree_subset_of_mem hw_mem hu); omega

private noncomputable def movableVerts (G : SimpleGraph V) {r : ℕ}
    (P : Fin r → Finset V) (i₀ w : Fin r) : Finset V := by
  classical exact (P w).filter fun x ↦ ∃ j ∈ (reachSet G P i₀).erase w, ∀ z ∈ P j, ¬ G.Adj x z

@[simp]
private lemma mem_movableVerts {i₀ w : Fin r} {x : V} : x ∈ movableVerts G P i₀ w ↔
    x ∈ P w ∧ ∃ j ∈ (reachSet G P i₀).erase w, ∀ z ∈ P j, ¬ G.Adj x z := by simp [movableVerts]

private noncomputable def nonMovableVerts [DecidableEq V] (G : SimpleGraph V) {r : ℕ}
    (P : Fin r → Finset V) (i₀ w : Fin r) : Finset V := P w \ movableVerts G P i₀ w

@[simp]
private lemma mem_nonMovableVerts [DecidableEq V] {i₀ w : Fin r} {x : V} :
    x ∈ nonMovableVerts G P i₀ w ↔ x ∈ P w ∧ x ∉ movableVerts G P i₀ w := by simp [nonMovableVerts]

private noncomputable def soloB [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (P : Fin r → Finset V) (i₀ : Fin r) (x₀ : V) (w : Fin r) (z : V) :
    Finset V := (bVerts G P i₀ x₀).filter fun y ↦ G.neighborFinset y ∩ P w = {z}

@[simp]
private lemma mem_soloB [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {i₀ w : Fin r}
    {x₀ z y : V} :
    y ∈ soloB G P i₀ x₀ w z ↔ y ∈ bVerts G P i₀ x₀ ∧ G.neighborFinset y ∩ P w = {z} := by
  simp [soloB]

private lemma nonempty_movableVerts {i₀ w : Fin r} (hwA : w ∈ reachSet G P i₀) (hwi₀ : w ≠ i₀) :
    (movableVerts G P i₀ w).Nonempty := by
  obtain ⟨L, _, hw⟩ := reachableIn_univ_iff_reachSet.mp (mem_reachSet.mp hwA)
  cases hw with
  | nil _ => exact (hwi₀ rfl).elim
  | @cons _ j _ _ _ hadj htail =>
    obtain ⟨hwj, x, hxw, hxnadj⟩ := hadj
    exact ⟨x, mem_movableVerts.mpr ⟨hxw, j, Finset.mem_erase.mpr ⟨hwj.symm, htail.start_mem⟩,
      hxnadj⟩⟩

private lemma replace_bVerts_isAlmostEquitable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hs : 1 ≤ s) (ih_r : IndHypR.{u} r) (hdeg : ∀ v, G.degree v < r) (hno : NoEqCol G r s)
    {PA : Fin r → Finset V} {i₀ t w : Fin r} {x₀ z u : V}
    (hcfg : IsAlmostEquitable G s P i₀ x₀) (hPA : IsAlmostEquitable G s PA t x₀)
    (hPAB : ∀ c ∈ nonReachSet G P i₀, PA c = P c) (hwA : w ∈ reachSet G P i₀) (hwt : w ≠ t)
    (hzw : z ∈ PA w) (hsubw : PA w ⊆ P w) (huS : u ∈ soloB G P i₀ x₀ w z) :
    ∃ QB : Fin r → Finset V,
      (∀ v ∈ (bVerts G P i₀ x₀).erase u, ∃ c ∈ nonReachSet G P i₀, v ∈ QB c) ∧
      IsAlmostEquitable G s (fun c ↦ if c ∈ nonReachSet G P i₀ then QB c
        else if c = w then insert u ((PA w).erase z) else PA c) t z := by
  obtain ⟨huB, hu_solo⟩ := mem_soloB.mp huS
  obtain ⟨QB, hQB_disj, hQB_cov, hQB_sub, hQB_ind, hQB_card⟩ :=
    recolor_bVerts_erase hs ih_r hdeg hno hcfg huB
  have hwB : w ∉ nonReachSet G P i₀ := fun h ↦ (mem_nonReachSet.mp h) hwA
  have hPA_disj_Bv : ∀ c, c ∉ nonReachSet G P i₀ → Disjoint (PA c) (bVerts G P i₀ x₀) :=
    fun c hc_notB ↦ Finset.disjoint_left.mpr fun v hvc hvB ↦ by
      rcases mem_bVerts.mp hvB with rfl | ⟨d, hdB, hvd⟩
      exacts [hPA.notMem c hvc, Finset.disjoint_left.mp
        (hPA.pairwiseDisjoint trivial trivial fun (h : c = d) ↦ hc_notB (h ▸ hdB))
        hvc (hPAB d hdB ▸ hvd)]
  have hzu : z ≠ u := fun h ↦ Finset.disjoint_left.mp (hPA_disj_Bv w hwB) hzw (h ▸ huB)
  have hQ_mem : ∀ c v, v ∈ (if c ∈ nonReachSet G P i₀ then QB c
      else if c = w then insert u ((PA w).erase z) else PA c) →
      (c ∈ nonReachSet G P i₀ ∧ v ∈ (bVerts G P i₀ x₀).erase u) ∨
      (c ∉ nonReachSet G P i₀ ∧ ((v = u ∧ c = w) ∨ v ∈ PA c)) := fun c v hv ↦ by
    split_ifs at hv with hcB hcw
    exacts [Or.inl ⟨hcB, hQB_sub c hcB hv⟩, Or.inr ⟨hcB, (Finset.mem_insert.mp hv).elim
      (fun h ↦ Or.inl ⟨h, hcw⟩) (fun h ↦ Or.inr (hcw ▸ Finset.mem_of_mem_erase h))⟩,
      Or.inr ⟨hcB, Or.inr hv⟩]
  refine ⟨QB, hQB_cov, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c; split_ifs with hcB hcw
    exacts [fun hzc ↦ Finset.disjoint_left.mp (hPA_disj_Bv w hwB) hzw
        (Finset.mem_of_mem_erase (hQB_sub c hcB hzc)),
      fun h ↦ (Finset.mem_insert.mp h).elim hzu fun h' ↦ (Finset.mem_erase.mp h').1 rfl,
      fun hzc ↦ Finset.disjoint_left.mp
        (hPA.pairwiseDisjoint trivial trivial (Ne.symm hcw)) hzw hzc]
  · intro c₁ _ c₂ _ hne; refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    rcases hQ_mem c₁ v hv₁ with ⟨h1B, h1v⟩ | ⟨h1nB, h1⟩ <;>
    rcases hQ_mem c₂ v hv₂ with ⟨h2B, h2v⟩ | ⟨h2nB, h2⟩
    · simp only [h1B, h2B, ↓reduceIte] at hv₁ hv₂
      exact Finset.disjoint_left.mp (hQB_disj h1B h2B hne) hv₁ hv₂
    · exact h2.elim (fun ⟨hvu, _⟩ ↦ Finset.ne_of_mem_erase h1v hvu) fun hv2P ↦
        Finset.disjoint_left.mp (hPA_disj_Bv c₂ h2nB) hv2P (Finset.mem_of_mem_erase h1v)
    · exact h1.elim (fun ⟨hvu, _⟩ ↦ Finset.ne_of_mem_erase h2v hvu) fun hv1P ↦
        Finset.disjoint_left.mp (hPA_disj_Bv c₁ h1nB) hv1P (Finset.mem_of_mem_erase h2v)
    · rcases h1 with ⟨rfl, rfl⟩ | hv1P <;> rcases h2 with ⟨hvu, rfl⟩ | hv2P
      exacts [hne rfl, Finset.disjoint_left.mp (hPA_disj_Bv c₂ h2nB) hv2P huB,
        Finset.disjoint_left.mp (hPA_disj_Bv c₁ h1nB) hv1P (hvu ▸ huB),
        Finset.disjoint_left.mp (hPA.pairwiseDisjoint trivial trivial hne) hv1P hv2P]
  · intro v hvz; by_cases hvu : v = u
    · subst hvu; exact ⟨w, by simp [hwB]⟩
    · by_cases hvBv : v ∈ bVerts G P i₀ x₀
      · obtain ⟨c, hcB, hvc⟩ := hQB_cov v (Finset.mem_erase.mpr ⟨hvu, hvBv⟩)
        exact ⟨c, by simp [hcB, hvc]⟩
      · obtain ⟨c, hvc⟩ := hPA.cover v fun h ↦ hvBv (mem_bVerts.mpr (Or.inl h))
        have hc_notB : c ∉ nonReachSet G P i₀ :=
          fun hcB ↦ hvBv (mem_bVerts.mpr (Or.inr ⟨c, hcB, hPAB c hcB ▸ hvc⟩))
        refine ⟨c, ?_⟩; simp only [hc_notB, ↓reduceIte]; split_ifs with hcw
        exacts [hcw ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvz, hvc⟩), hvc]
  · intro c; split_ifs with hcB hcw
    exacts [hQB_ind c hcB, isIndepSet_insert_of_forall_not_adj
      ((hPA.isIndepSet w).mono fun _ h ↦ Finset.mem_of_mem_erase h) fun v hv hadj ↦
        Finset.ne_of_mem_erase hv (Finset.mem_singleton.mp (hu_solo ▸ Finset.mem_inter.mpr
          ⟨(mem_neighborFinset G u v).mpr hadj, hsubw (Finset.mem_of_mem_erase hv)⟩)),
      hPA.isIndepSet c]
  · have htB : t ∉ nonReachSet G P i₀ := fun htB ↦ by
      have h1 := hcfg.card_other t fun h ↦ (mem_nonReachSet.mp htB) (h ▸ i₀_mem_reachSet G P i₀)
      have h2 := hPA.card_target; rw [hPAB t htB] at h2; omega
    simp only [htB, hwt.symm, ↓reduceIte, hPA.card_target]
  · intro c hct; split_ifs with hcB hcw
    · exact hQB_card c hcB
    · rw [Finset.card_insert_of_notMem (fun hu' ↦ Finset.disjoint_left.mp (hPA_disj_Bv w hwB)
        (Finset.mem_of_mem_erase hu') huB), Finset.card_erase_of_mem hzw,
        hPA.card_other w hwt]; omega
    · exact hPA.card_other c hct

private lemma not_mem_soloB_of_mem_movableVerts [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hs : 1 ≤ s) (ih_r : IndHypR.{u} r) (hdeg : ∀ v, G.degree v < r) (hno : NoEqCol G r s)
    {i₀ w : Fin r} {x₀ x y : V} (hcfg : IsAlmostEquitable G s P i₀ x₀)
    (hterm : IsTerminalClass G P i₀ w) (hxM : x ∈ movableVerts G P i₀ w)
    (hyS : y ∈ soloB G P i₀ x₀ w x) : False := by
  obtain ⟨hxw, j, hjAw, hxnadj⟩ := mem_movableVerts.mp hxM
  obtain ⟨L, hnd, hwL⟩ := hterm.reachableIn_erase hjAw
  obtain ⟨P₁, hcfg₁, hsub₁, heq₁⟩ := shift_auxWalk hs hwL hcfg hnd
  have hP₁w : P₁ w = P w := heq₁ w fun h ↦ Finset.notMem_erase w _ (hwL.mem_of_mem_list h)
  obtain ⟨_, _, hcfg'⟩ := replace_bVerts_isAlmostEquitable hs ih_r hdeg hno hcfg hcfg₁
    (fun c hc ↦ heq₁ c fun hL ↦ (mem_nonReachSet.mp hc)
      (Finset.mem_of_mem_erase (hwL.mem_of_mem_list hL)))
    hterm.1 (Finset.ne_of_mem_erase hjAw).symm (hP₁w ▸ hxw) (hP₁w ▸ Finset.Subset.refl _) hyS
  refine false_of_isAlmostEquitable_of_no_adj hs hno hcfg' fun z hz ↦ ?_
  simp only [show j ∉ nonReachSet G P i₀ from
    fun h ↦ (mem_nonReachSet.mp h) (Finset.mem_of_mem_erase hjAw),
    Finset.ne_of_mem_erase hjAw, ↓reduceIte] at hz
  exact hxnadj z (hsub₁ hz)

private lemma not_forall_card_inter_bVerts_le_two_mul [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hs : 1 ≤ s) (ih_r : IndHypR.{u} r) (hdeg : ∀ v, G.degree v < r)
    (hno : NoEqCol G r s) {i₀ w : Fin r} {x₀ : V} (hcfg : IsAlmostEquitable G s P i₀ x₀)
    (hterm : IsTerminalClass G P i₀ w)
    (hM_le : ∀ x ∈ movableVerts G P i₀ w,
      #(G.neighborFinset x ∩ bVerts G P i₀ x₀) ≤ 2 * #(nonReachSet G P i₀)) : False := by
  have hM_sub : movableVerts G P i₀ w ⊆ P w := fun _ hx ↦ (mem_movableVerts.mp hx).1
  have hPw_card : #(P w) = s := hcfg.card_other w hterm.2.1
  have hm_le_s : #(movableVerts G P i₀ w) ≤ s := hPw_card ▸ Finset.card_le_card hM_sub
  have hN_deg : ∀ z ∈ nonMovableVerts G P i₀ w,
      #(G.neighborFinset z ∩ bVerts G P i₀ x₀) ≤ #(nonReachSet G P i₀) := fun z hz ↦ by
    obtain ⟨hzw, hz_notM⟩ := mem_nonMovableVerts.mp hz
    have hA_ge := card_le_inter_biUnion_of_forall (v := z) hcfg (Finset.erase_subset w _)
      fun j hj ↦ by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        exact hz_notM (mem_movableVerts.mpr ⟨hzw, j, hj, fun u hu hadj ↦
          Finset.notMem_empty u (hemp ▸ Finset.mem_inter.mpr
            ⟨(mem_neighborFinset G z u).mpr hadj, hu⟩)⟩)
    have hsplit := degree_split_bVerts_reachSet hcfg (v := z)
    have hab := card_reachSet_add_card_nonReachSet (G := G) P i₀
    have herase := Finset.card_erase_of_mem hterm.1
    have ha_pos : 1 ≤ #(reachSet G P i₀) := Finset.card_pos.mpr ⟨w, hterm.1⟩
    have hzdeg := hdeg z; omega
  let BN := (bVerts G P i₀ x₀).filter fun y ↦
    (G.neighborFinset y ∩ nonMovableVerts G P i₀ w).Nonempty
  let BM := bVerts G P i₀ x₀ \ BN
  have hBN_card : #BN ≤ (s - #(movableVerts G P i₀ w)) * #(nonReachSet G P i₀) := by
    calc #BN = ∑ _y ∈ BN, 1 := by simp
      _ ≤ ∑ y ∈ BN, #(G.neighborFinset y ∩ nonMovableVerts G P i₀ w) :=
          Finset.sum_le_sum fun _ hy ↦ Finset.card_pos.mpr (Finset.mem_filter.mp hy).2
      _ ≤ ∑ y ∈ bVerts G P i₀ x₀, #(G.neighborFinset y ∩ nonMovableVerts G P i₀ w) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = ∑ z ∈ nonMovableVerts G P i₀ w, #(G.neighborFinset z ∩ bVerts G P i₀ x₀) :=
          sum_card_neighborFinset_inter _ _
      _ ≤ ∑ _z ∈ nonMovableVerts G P i₀ w, #(nonReachSet G P i₀) := Finset.sum_le_sum hN_deg
      _ = (s - #(movableVerts G P i₀ w)) * #(nonReachSet G P i₀) := by
          rw [Finset.sum_const, nonMovableVerts, Finset.card_sdiff_of_subset hM_sub, hPw_card,
            smul_eq_mul]
  have hBM_two : ∀ y ∈ BM, 2 ≤ #(G.neighborFinset y ∩ movableVerts G P i₀ w) := fun y hy ↦ by
    obtain ⟨hyB, hy_notBN⟩ := Finset.mem_sdiff.mp hy
    have hyN_emp : G.neighborFinset y ∩ nonMovableVerts G P i₀ w = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp fun h ↦ hy_notBN (Finset.mem_filter.mpr ⟨hyB, h⟩)
    have hPM : G.neighborFinset y ∩ P w = G.neighborFinset y ∩ movableVerts G P i₀ w := by
      rw [← Finset.union_sdiff_of_subset hM_sub, ← nonMovableVerts,
        Finset.inter_union_distrib_left, hyN_emp, Finset.union_empty]
    have hpos : 1 ≤ #(G.neighborFinset y ∩ movableVerts G P i₀ w) := hPM ▸
      Finset.card_pos.mpr (nonempty_neighborFinset_inter_of_mem_bVerts hs hno hcfg hyB hterm.1)
    by_contra hlt; obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp
      (by omega : #(G.neighborFinset y ∩ movableVerts G P i₀ w) = 1)
    exact not_mem_soloB_of_mem_movableVerts hs ih_r hdeg hno hcfg hterm
      (Finset.mem_inter.mp (hx_eq ▸ Finset.mem_singleton_self x)).2
      (mem_soloB.mpr ⟨hyB, hPM.trans hx_eq⟩)
  have hBM_card : 2 * #BM ≤ 2 * (#(movableVerts G P i₀ w) * #(nonReachSet G P i₀)) :=
    calc 2 * #BM = ∑ _y ∈ BM, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ y ∈ BM, #(G.neighborFinset y ∩ movableVerts G P i₀ w) := Finset.sum_le_sum hBM_two
      _ ≤ ∑ y ∈ bVerts G P i₀ x₀, #(G.neighborFinset y ∩ movableVerts G P i₀ w) :=
          Finset.sum_le_sum_of_subset Finset.sdiff_subset
      _ = ∑ x ∈ movableVerts G P i₀ w, #(G.neighborFinset x ∩ bVerts G P i₀ x₀) :=
          sum_card_neighborFinset_inter _ _
      _ ≤ ∑ _x ∈ movableVerts G P i₀ w, 2 * #(nonReachSet G P i₀) := Finset.sum_le_sum hM_le
      _ = 2 * (#(movableVerts G P i₀ w) * #(nonReachSet G P i₀)) := by
          rw [Finset.sum_const, smul_eq_mul, mul_left_comm]
  have hBv_split : #BN + #BM = #(nonReachSet G P i₀) * s + 1 := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.filter_subset _ _), card_bVerts hcfg]
  have hprod : (s - #(movableVerts G P i₀ w)) * #(nonReachSet G P i₀) +
      #(movableVerts G P i₀ w) * #(nonReachSet G P i₀) = #(nonReachSet G P i₀) * s := by
    rw [← add_mul, Nat.sub_add_cancel hm_le_s, mul_comm]
  omega

private lemma isClique_soloB_of_min [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (hs : 1 ≤ s)
    (ih_r : IndHypR.{u} r) (hdeg : ∀ v, G.degree v < r) (hno : NoEqCol G r s)
    {i₀ w : Fin r} {x₀ z : V} (hcfg : IsAlmostEquitable G s P i₀ x₀)
    (hmin : IsMinNonReach G s P i₀) (hterm : IsTerminalClass G P i₀ w) (hzw : z ∈ P w) :
    G.IsClique (soloB G P i₀ x₀ w z : Set V) := by
  intro u hu y hy huy; by_contra hnadj; obtain ⟨hyB, hy_solo⟩ := mem_soloB.mp hy
  obtain ⟨x', hx'M⟩ := nonempty_movableVerts hterm.1 hterm.2.1
  have hx'z : x' ≠ z := fun h ↦
    not_mem_soloB_of_mem_movableVerts hs ih_r hdeg hno hcfg hterm (h ▸ hx'M) hu
  obtain ⟨hx'w, j₀, hj₀Aw, hx'nadj⟩ := mem_movableVerts.mp hx'M
  obtain ⟨QB, hQB_cov, hcfg'⟩ := replace_bVerts_isAlmostEquitable hs ih_r hdeg hno hcfg hcfg
    (fun _ _ ↦ rfl) hterm.1 hterm.2.1 hzw (Finset.Subset.refl _) hu
  let P' : Fin r → Finset V := fun c ↦
    if c ∈ nonReachSet G P i₀ then QB c else if c = w then insert u ((P w).erase z) else P c
  have hwB : w ∉ nonReachSet G P i₀ := fun h ↦ (mem_nonReachSet.mp h) hterm.1
  have hP'_eq_Aw : ∀ c ∈ (reachSet G P i₀).erase w, P' c = P c := fun c hc ↦ by
    simp [P', show c ∉ nonReachSet G P i₀ from
      fun h ↦ (mem_nonReachSet.mp h) (Finset.mem_of_mem_erase hc), Finset.ne_of_mem_erase hc]
  have hAw_reach : ∀ j ∈ (reachSet G P i₀).erase w, j ∈ reachSet G P' i₀ := fun j hj ↦
    let ⟨L, hnd, hwL⟩ := hterm.reachableIn_erase hj
    mem_reachSet.mpr (ReachableIn.mono (Finset.subset_univ _)
      ⟨L, hnd, hwL.of_forall_auxAdj fun a ha b' hb' ⟨hab, q, hqa, hqn⟩ ↦
        ⟨hab, q, (hP'_eq_Aw a ha).symm ▸ hqa, fun v hv ↦ hqn v (hP'_eq_Aw b' hb' ▸ hv)⟩⟩)
  have hw_reach : w ∈ reachSet G P' i₀ := mem_reachSet.mpr
    (ReachableIn.step_left (Finset.mem_univ w) ⟨(Finset.ne_of_mem_erase hj₀Aw).symm, x', by
      simp only [P', hwB, ↓reduceIte]
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx'z, hx'w⟩),
      fun v hv ↦ hx'nadj v (hP'_eq_Aw j₀ hj₀Aw ▸ hv)⟩ (mem_reachSet.mp (hAw_reach j₀ hj₀Aw)))
  obtain ⟨cStar, hcStarB, hycStar⟩ := hQB_cov y (Finset.mem_erase.mpr ⟨huy.symm, hyB⟩)
  have hcStar_reach : cStar ∈ reachSet G P' i₀ := by
    refine mem_reachSet.mpr (ReachableIn.step_left (Finset.mem_univ cStar)
      ⟨fun (h : cStar = w) ↦ hwB (h ▸ hcStarB), y, by simp [P', hcStarB, hycStar], ?_⟩
      (mem_reachSet.mp hw_reach))
    simp only [P', hwB, ↓reduceIte]; intro v hv hadj
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact hnadj hadj.symm
    · have hv_inter : v ∈ G.neighborFinset y ∩ P w :=
        Finset.mem_inter.mpr ⟨(mem_neighborFinset G y v).mpr hadj, Finset.mem_of_mem_erase hv'⟩
      rw [hy_solo, Finset.mem_singleton] at hv_inter; exact (Finset.ne_of_mem_erase hv') hv_inter
  have hcard_gt : #(reachSet G P i₀) + 1 ≤ #(reachSet G P' i₀) := by
    rw [← Finset.card_insert_of_notMem (mem_nonReachSet.mp hcStarB)]
    refine Finset.card_le_card fun c hc ↦ (Finset.mem_insert.mp hc).elim (· ▸ hcStar_reach)
      fun hcA ↦ if hcw : c = w then hcw ▸ hw_reach
        else hAw_reach c (Finset.mem_erase.mpr ⟨hcw, hcA⟩)
  have hab := card_reachSet_add_card_nonReachSet (G := G) P i₀
  have hab' := card_reachSet_add_card_nonReachSet (G := G) P' i₀
  have hmin_le := hmin P' i₀ z hcfg'; omega

private lemma card_soloB_le_inter_bVerts_add_one [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hs : 1 ≤ s) (ih_r : IndHypR.{u} r) (hdeg : ∀ v, G.degree v < r) (hno : NoEqCol G r s)
    {i₀ w : Fin r} {x₀ z y : V} (hcfg : IsAlmostEquitable G s P i₀ x₀)
    (hmin : IsMinNonReach G s P i₀) (hterm : IsTerminalClass G P i₀ w) (hzw : z ∈ P w)
    (hy : y ∈ soloB G P i₀ x₀ w z) :
    #(soloB G P i₀ x₀ w z) ≤ #(G.neighborFinset y ∩ bVerts G P i₀ x₀) + 1 := by
  have hcl := isClique_soloB_of_min hs ih_r hdeg hno hcfg hmin hterm hzw
  have hle := Finset.card_le_card (show (soloB G P i₀ x₀ w z).erase y ⊆
      G.neighborFinset y ∩ bVerts G P i₀ x₀ from fun u hu ↦
    let ⟨huy, huS⟩ := Finset.mem_erase.mp hu
    Finset.mem_inter.mpr ⟨(mem_neighborFinset G y u).mpr (hcl hy huS huy.symm),
      (mem_soloB.mp huS).1⟩)
  rw [Finset.card_erase_of_mem hy] at hle
  have hpos : 1 ≤ #(soloB G P i₀ x₀ w z) := Finset.card_pos.mpr ⟨y, hy⟩; omega

private noncomputable def chargeWeight [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (P : Fin r → Finset V) (i₀ : Fin r) (x₀ : V) (M : ℕ)
    (c : Fin r) (z y : V) : ℕ :=
  if y ∈ soloB G P i₀ x₀ c z then M / #(soloB G P i₀ x₀ c z) else 0

private lemma lower_bound_charge_at_vertex [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {M : ℕ}
    (hs : 1 ≤ s) (ih_r : IndHypR.{u} r) (hdeg : ∀ v, G.degree v < r) (hno : NoEqCol G r s)
    {i₀ : Fin r} {x₀ y : V} (hcfg : IsAlmostEquitable G s P i₀ x₀) (hmin : IsMinNonReach G s P i₀)
    (hM_dvd : ∀ n, 0 < n → n ≤ #(nonReachSet G P i₀) → n ∣ M)
    {K : Finset (Fin r)} (hk_ge_b : #(nonReachSet G P i₀) ≤ #K)
    (hK_sub_A : K ⊆ reachSet G P i₀) (hK_term : ∀ c ∈ K, IsTerminalClass G P i₀ c)
    (hyB : y ∈ bVerts G P i₀ x₀) : #K * M ≤ #(nonReachSet G P i₀) *
      ∑ c ∈ K, ∑ z ∈ nonMovableVerts G P i₀ c, chargeWeight G P i₀ x₀ M c z y := by
  have hab := card_reachSet_add_card_nonReachSet (G := G) P i₀
  let dB := #(G.neighborFinset y ∩ bVerts G P i₀ x₀)
  let K₁ := K.filter fun c ↦ #(G.neighborFinset y ∩ P c) = 1; let K₂ := K \ K₁
  have hK₂_sub : K₂ ⊆ reachSet G P i₀ := Finset.sdiff_subset.trans hK_sub_A
  have hK_split : #K₁ + #K₂ = #K := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
  have hdA_ge : #K₂ + #(reachSet G P i₀) ≤ #(G.neighborFinset y ∩ (reachSet G P i₀).biUnion P) := by
    rw [card_neighborFinset_inter_biUnion_eq_sum hcfg]
    have hsum : ∑ c ∈ reachSet G P i₀, (1 + if c ∈ K₂ then 1 else 0) ≤
        ∑ c ∈ reachSet G P i₀, #(G.neighborFinset y ∩ P c) := Finset.sum_le_sum fun c hcA ↦ by
      have hpos : 1 ≤ #(G.neighborFinset y ∩ P c) :=
        Finset.card_pos.mpr (nonempty_neighborFinset_inter_of_mem_bVerts hs hno hcfg hyB hcA)
      split_ifs with hc₂
      · obtain ⟨hcK, hc_not1⟩ := Finset.mem_sdiff.mp hc₂
        have hne1 : #(G.neighborFinset y ∩ P c) ≠ 1 :=
          fun h1 ↦ hc_not1 (Finset.mem_filter.mpr ⟨hcK, h1⟩)
        omega
      · omega
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_boole,
      Nat.cast_id, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hK₂_sub] at hsum; omega
  have hdB_le : #K₂ + dB + 1 ≤ #(nonReachSet G P i₀) := by
    have hsp := degree_split_bVerts_reachSet hcfg (v := y)
    change dB + _ = _ at hsp; have hdy := hdeg y; omega
  have hmul_ineq : #K * (dB + 1) ≤ #K₁ * #(nonReachSet G P i₀) := by
    have h1 : #K₂ * #(nonReachSet G P i₀) ≤ #K * (#(nonReachSet G P i₀) - (dB + 1)) :=
      (Nat.mul_le_mul_right _ (by omega : #K₂ ≤ #(nonReachSet G P i₀) - (dB + 1))).trans
        (by rw [mul_comm]; exact Nat.mul_le_mul_right _ hk_ge_b)
    have h2 : #K * (#(nonReachSet G P i₀) - (dB + 1)) + #K * (dB + 1) =
        #K * #(nonReachSet G P i₀) := by rw [← mul_add, Nat.sub_add_cancel (by omega)]
    have h3 : #K₁ * #(nonReachSet G P i₀) + #K₂ * #(nonReachSet G P i₀) =
        #K * #(nonReachSet G P i₀) := by rw [← add_mul, hK_split]
    omega
  have hc_ge : ∀ c ∈ K₁, M ≤ (dB + 1) *
      ∑ z ∈ nonMovableVerts G P i₀ c, chargeWeight G P i₀ x₀ M c z y := fun c hc₁ ↦ by
    obtain ⟨hcK, hc_eq1⟩ := Finset.mem_filter.mp hc₁
    have hterm := hK_term c hcK; obtain ⟨z₀, hz₀_eq⟩ := Finset.card_eq_one.mp hc_eq1
    have hz₀_mem : z₀ ∈ P c := (Finset.mem_inter.mp (hz₀_eq ▸ Finset.mem_singleton_self z₀)).2
    have hy_solo : y ∈ soloB G P i₀ x₀ c z₀ := mem_soloB.mpr ⟨hyB, hz₀_eq⟩
    have hz₀_N : z₀ ∈ nonMovableVerts G P i₀ c := mem_nonMovableVerts.mpr
      ⟨hz₀_mem, fun hzM ↦ not_mem_soloB_of_mem_movableVerts hs ih_r hdeg hno hcfg hterm hzM hy_solo⟩
    have hsolo_le := card_soloB_le_inter_bVerts_add_one hs ih_r hdeg hno hcfg hmin hterm
      hz₀_mem hy_solo
    have hdvd := hM_dvd _ (Finset.card_pos.mpr ⟨y, hy_solo⟩) (hsolo_le.trans (by omega))
    have hsingle := Finset.single_le_sum (f := fun z ↦ chargeWeight G P i₀ x₀ M c z y)
      (fun _ _ ↦ Nat.zero_le _) hz₀_N
    calc M = #(soloB G P i₀ x₀ c z₀) * (M / #(soloB G P i₀ x₀ c z₀)) :=
            (Nat.mul_div_cancel' hdvd).symm
      _ ≤ (dB + 1) * (M / #(soloB G P i₀ x₀ c z₀)) := Nat.mul_le_mul_right _ hsolo_le
      _ = (dB + 1) * chargeWeight G P i₀ x₀ M c z₀ y := by simp [chargeWeight, hy_solo]
      _ ≤ (dB + 1) * ∑ z ∈ nonMovableVerts G P i₀ c, chargeWeight G P i₀ x₀ M c z y :=
            Nat.mul_le_mul_left _ hsingle
  have hsum_K₁ : #K₁ * M ≤ (dB + 1) *
      ∑ c ∈ K, ∑ z ∈ nonMovableVerts G P i₀ c, chargeWeight G P i₀ x₀ M c z y :=
    calc #K₁ * M = ∑ _c ∈ K₁, M := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ c ∈ K₁, (dB + 1) * ∑ z ∈ nonMovableVerts G P i₀ c, chargeWeight G P i₀ x₀ M c z y :=
          Finset.sum_le_sum hc_ge
      _ = (dB + 1) * ∑ c ∈ K₁, ∑ z ∈ nonMovableVerts G P i₀ c, chargeWeight G P i₀ x₀ M c z y :=
          Finset.mul_sum .. |>.symm
      _ ≤ (dB + 1) * ∑ c ∈ K, ∑ z ∈ nonMovableVerts G P i₀ c, chargeWeight G P i₀ x₀ M c z y :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  set S := ∑ c ∈ K, ∑ z ∈ nonMovableVerts G P i₀ c, chargeWeight G P i₀ x₀ M c z y
  refine Nat.le_of_mul_le_mul_left (c := dB + 1) ?_ (Nat.succ_pos dB)
  calc (dB + 1) * (#K * M) = (#K * (dB + 1)) * M := by rw [← mul_assoc, mul_comm (dB + 1) #K]
    _ ≤ (#K₁ * #(nonReachSet G P i₀)) * M := Nat.mul_le_mul_right M hmul_ineq
    _ = #(nonReachSet G P i₀) * (#K₁ * M) := by rw [mul_comm #K₁, mul_assoc]
    _ ≤ #(nonReachSet G P i₀) * ((dB + 1) * S) := Nat.mul_le_mul_left _ hsum_K₁
    _ = (dB + 1) * (#(nonReachSet G P i₀) * S) := by
        rw [← mul_assoc, mul_comm #(nonReachSet G P i₀), mul_assoc]

private lemma false_of_all_children_terminal [Fintype V] [DecidableRel G.Adj] (hs : 1 ≤ s)
    (ih_r : IndHypR.{u} r) (hdeg : ∀ v, G.degree v < r) (hno : NoEqCol G r s)
    {i₀ : Fin r} {x₀ : V} (hcfg : IsAlmostEquitable G s P i₀ x₀) (hmin : IsMinNonReach G s P i₀)
    (hb_pos : 1 ≤ #(nonReachSet G P i₀)) {K : Finset (Fin r)}
    (hk_ge_b : #(nonReachSet G P i₀) ≤ #K) (hK_sub_A : K ⊆ reachSet G P i₀)
    (hK_term : ∀ c ∈ K, IsTerminalClass G P i₀ c) : False := by
  classical
  obtain ⟨M, hM_pos, hM_dvd⟩ :
      ∃ M : ℕ, 0 < M ∧ ∀ n, 0 < n → n ≤ #(nonReachSet G P i₀) → n ∣ M :=
    ⟨(#(nonReachSet G P i₀))!, Nat.factorial_pos _, fun _ ↦ Nat.dvd_factorial⟩
  have hsum_z : ∀ c ∈ K, ∀ z ∈ nonMovableVerts G P i₀ c,
      ∑ y ∈ bVerts G P i₀ x₀, chargeWeight G P i₀ x₀ M c z y ≤ M := fun c _ z _ ↦ by
    have hsub : soloB G P i₀ x₀ c z ⊆ bVerts G P i₀ x₀ := fun _ hy ↦ (mem_soloB.mp hy).1
    have hval : ∀ y ∈ soloB G P i₀ x₀ c z,
        chargeWeight G P i₀ x₀ M c z y = M / #(soloB G P i₀ x₀ c z) :=
      fun y hy ↦ by simp only [chargeWeight, hy, ↓reduceIte]
    rw [← Finset.sum_subset hsub (fun y _ hy ↦ by simp only [chargeWeight, hy, ↓reduceIte]),
      Finset.sum_congr rfl hval, Finset.sum_const, smul_eq_mul]
    exact Nat.mul_div_le M _
  have hN_le : ∀ c ∈ K, #(nonMovableVerts G P i₀ c) ≤ s - 1 := fun c hcK ↦ by
    have hterm := hK_term c hcK
    have hM_pos := Finset.card_pos.mpr (nonempty_movableVerts hterm.1 hterm.2.1)
    rw [nonMovableVerts, Finset.card_sdiff_of_subset (fun _ hx ↦ (mem_movableVerts.mp hx).1),
      hcfg.card_other c hterm.2.1]; omega
  have htot_upper : ∑ c ∈ K, ∑ z ∈ nonMovableVerts G P i₀ c,
      ∑ y ∈ bVerts G P i₀ x₀, chargeWeight G P i₀ x₀ M c z y ≤ #K * ((s - 1) * M) :=
    calc _ ≤ ∑ c ∈ K, ∑ _z ∈ nonMovableVerts G P i₀ c, M :=
          Finset.sum_le_sum fun c hc ↦ Finset.sum_le_sum (hsum_z c hc)
      _ ≤ ∑ _c ∈ K, (s - 1) * M := Finset.sum_le_sum fun c hc ↦ by
          rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right M (hN_le c hc)
      _ = #K * ((s - 1) * M) := by rw [Finset.sum_const, smul_eq_mul]
  have htot_lower : (#(nonReachSet G P i₀) * s + 1) * (#K * M) ≤ #(nonReachSet G P i₀) *
      ∑ c ∈ K, ∑ z ∈ nonMovableVerts G P i₀ c,
        ∑ y ∈ bVerts G P i₀ x₀, chargeWeight G P i₀ x₀ M c z y :=
    calc (#(nonReachSet G P i₀) * s + 1) * (#K * M)
        = ∑ _y ∈ bVerts G P i₀ x₀, #K * M := by rw [Finset.sum_const, card_bVerts hcfg, smul_eq_mul]
      _ ≤ ∑ y ∈ bVerts G P i₀ x₀, #(nonReachSet G P i₀) *
            ∑ c ∈ K, ∑ z ∈ nonMovableVerts G P i₀ c, chargeWeight G P i₀ x₀ M c z y :=
          Finset.sum_le_sum fun y hyB ↦ lower_bound_charge_at_vertex hs ih_r hdeg hno hcfg hmin
            hM_dvd hk_ge_b hK_sub_A hK_term hyB
      _ = #(nonReachSet G P i₀) * ∑ y ∈ bVerts G P i₀ x₀,
            ∑ c ∈ K, ∑ z ∈ nonMovableVerts G P i₀ c, chargeWeight G P i₀ x₀ M c z y :=
          Finset.mul_sum .. |>.symm
      _ = #(nonReachSet G P i₀) * ∑ c ∈ K, ∑ z ∈ nonMovableVerts G P i₀ c,
            ∑ y ∈ bVerts G P i₀ x₀, chargeWeight G P i₀ x₀ M c z y := by
          congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
  have hstrict : #(nonReachSet G P i₀) * (#K * ((s - 1) * M)) <
      (#(nonReachSet G P i₀) * s + 1) * (#K * M) :=
    calc #(nonReachSet G P i₀) * (#K * ((s - 1) * M))
        ≤ #(nonReachSet G P i₀) * (#K * (s * M)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right M (Nat.sub_le s 1)))
      _ = (#(nonReachSet G P i₀) * s) * (#K * M) := by simp only [mul_assoc, mul_left_comm #K s]
      _ < (#(nonReachSet G P i₀) * s + 1) * (#K * M) := Nat.mul_lt_mul_of_pos_right
          (Nat.lt_succ_self _) (Nat.mul_pos (lt_of_lt_of_le hb_pos hk_ge_b) hM_pos)
  exact not_lt_of_ge (htot_lower.trans (Nat.mul_le_mul_left _ htot_upper)) hstrict

private lemma false_of_exists_isAlmostEquitable [Fintype V] [DecidableRel G.Adj] (hs : 1 ≤ s)
    (ih_r : IndHypR.{u} r) (hdeg : ∀ v, G.degree v < r) (hno : NoEqCol G r s)
    {P₀ : Fin r → Finset V} {i₀₀ : Fin r} {x₀₀ : V}
    (hcfg₀ : IsAlmostEquitable G s P₀ i₀₀ x₀₀) : False := by
  classical
  have hex : ∃ b, ∃ (P : Fin r → Finset V) (i₀ : Fin r) (x₀ : V),
      IsAlmostEquitable G s P i₀ x₀ ∧ #(nonReachSet G P i₀) = b :=
    ⟨#(nonReachSet G P₀ i₀₀), P₀, i₀₀, x₀₀, hcfg₀, rfl⟩
  obtain ⟨P, i₀, x₀, hcfg, hb_eq⟩ := Nat.find_spec hex
  have hmin : IsMinNonReach G s P i₀ :=
    fun P' i₀' x₀' h' ↦ hb_eq ▸ Nat.find_min' hex ⟨P', i₀', x₀', h', rfl⟩
  obtain ⟨hb_pos, hb_lt⟩ := one_le_and_lt_card_nonReachSet hs hdeg hno hcfg
  have ha_pos : 1 ≤ #(reachSet G P i₀) := Finset.card_pos.mpr ⟨i₀, i₀_mem_reachSet G P i₀⟩
  have hab := card_reachSet_add_card_nonReachSet (G := G) P i₀
  by_cases ha1 : #(reachSet G P i₀) = 1
  · have hBv_sum : #(nonReachSet G P i₀) * s + 1 ≤
        ∑ x ∈ P i₀, #(G.neighborFinset x ∩ bVerts G P i₀ x₀) := by
      rw [← sum_card_neighborFinset_inter, ← card_bVerts hcfg]
      calc #(bVerts G P i₀ x₀) = ∑ _y ∈ bVerts G P i₀ x₀, 1 := by simp
        _ ≤ ∑ y ∈ bVerts G P i₀ x₀, #(G.neighborFinset y ∩ P i₀) := Finset.sum_le_sum fun y hy ↦
            Finset.card_pos.mpr (nonempty_neighborFinset_inter_of_mem_bVerts hs hno hcfg hy
              (i₀_mem_reachSet G P i₀))
    have hPi₀_sum : ∑ x ∈ P i₀, #(G.neighborFinset x ∩ bVerts G P i₀ x₀) ≤
        (s - 1) * #(nonReachSet G P i₀) :=
      calc _ ≤ ∑ _x ∈ P i₀, #(nonReachSet G P i₀) := Finset.sum_le_sum fun x _ ↦ by
            have h1 := degree_split_bVerts_reachSet hcfg (v := x); have h2 := hdeg x; omega
        _ = (s - 1) * #(nonReachSet G P i₀) := by simp [hcfg.card_target]
    have hmul_le : (s - 1) * #(nonReachSet G P i₀) ≤ #(nonReachSet G P i₀) * s := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.sub_le s 1)
    omega
  · by_cases ha_le : #(reachSet G P i₀) ≤ #(nonReachSet G P i₀) + 1
    · obtain ⟨c, hc⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem (i₀_mem_reachSet G P i₀)]; omega :
          0 < #((reachSet G P i₀).erase i₀))
      obtain ⟨w, _, hterm⟩ := exists_isTerminalClass_mem_domSubtree
        (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc)
      exact not_forall_card_inter_bVerts_le_two_mul hs ih_r hdeg hno hcfg hterm fun x _ ↦ by
        have h1 := degree_split_bVerts_reachSet hcfg (v := x); have h2 := hdeg x; omega
    · obtain ⟨vStar, hvStar_big, hvStar_min⟩ := Finset.exists_min_image
        ((reachSet G P i₀).filter fun v ↦ #(nonReachSet G P i₀) + 1 ≤ #(domSubtree G P i₀ v))
        (fun v ↦ #(domSubtree G P i₀ v))
        ⟨i₀, Finset.mem_filter.mpr ⟨i₀_mem_reachSet G P i₀, by rw [domSubtree_i₀]; omega⟩⟩
      obtain ⟨hvStarA, hvStar_card⟩ := Finset.mem_filter.mp hvStar_big
      let K := (domSubtree G P i₀ vStar).erase vStar
      have hk_ge_b : #(nonReachSet G P i₀) ≤ #K := by
        rw [Finset.card_erase_of_mem (mem_domSubtree_self hvStarA)]; omega
      have hK_card_le : ∀ c ∈ K, #(domSubtree G P i₀ c) ≤ #(nonReachSet G P i₀) := fun c hc ↦ by
        obtain ⟨hcv, hcvD⟩ := Finset.mem_erase.mp hc
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨domSubtree_subset_of_mem hcvD,
            fun hEq ↦ hcv (eq_of_mem_domSubtree hcvD (hEq ▸ mem_domSubtree_self hvStarA))⟩)
        by_contra hgt; exact not_le_of_gt hlt (hvStar_min c (Finset.mem_filter.mpr
          ⟨domSubtree_subset_reachSet P i₀ vStar hcvD, by omega⟩))
      have hK_ne_i₀ : ∀ c ∈ K, c ≠ i₀ := fun c hcK h ↦ by
        have hle := hK_card_le c hcK; rw [h, domSubtree_i₀] at hle; omega
      by_cases hex2 : ∃ c ∈ K, 2 ≤ #(domSubtree G P i₀ c)
      · obtain ⟨c, hcK, hc2⟩ := hex2
        obtain ⟨w, hwD, hterm⟩ := exists_isTerminalClass_mem_domSubtree
          (domSubtree_subset_reachSet P i₀ vStar (Finset.mem_of_mem_erase hcK)) (hK_ne_i₀ c hcK)
        have hwc : w ≠ c := fun h ↦ by rw [← h, hterm.2.2] at hc2; simp at hc2
        refine not_forall_card_inter_bVerts_le_two_mul hs ih_r hdeg hno hcfg hterm fun x hxM ↦ ?_
        have hJ_card : #(reachSet G P i₀) - #(nonReachSet G P i₀) ≤
            #(reachSet G P i₀ \ domSubtree G P i₀ c) := by
          rw [Finset.card_sdiff_of_subset (domSubtree_subset_reachSet P i₀ c)]
          have hle := hK_card_le c hcK; omega
        have hA_ge := hJ_card.trans (card_le_inter_biUnion_of_forall (v := x) hcfg
          Finset.sdiff_subset fun j hj ↦ by
            obtain ⟨hjA, hj_notD⟩ := Finset.mem_sdiff.mp hj
            by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
            exact hj_notD (auxAdj_mem_domSubtree_of_ne hwD hwc hjA
              ⟨fun h ↦ hj_notD (h ▸ hwD), x, (mem_movableVerts.mp hxM).1, fun u hu hadj ↦
                Finset.notMem_empty u (hemp ▸ Finset.mem_inter.mpr
                  ⟨(mem_neighborFinset G x u).mpr hadj, hu⟩)⟩))
        have h1 := degree_split_bVerts_reachSet hcfg (v := x); have h2 := hdeg x; omega
      · refine false_of_all_children_terminal hs ih_r hdeg hno hcfg hmin hb_pos hk_ge_b
          ((Finset.erase_subset _ _).trans (domSubtree_subset_reachSet P i₀ vStar)) fun c hcK ↦ ?_
        have hcA := domSubtree_subset_reachSet P i₀ vStar (Finset.mem_of_mem_erase hcK)
        have hle1 : #(domSubtree G P i₀ c) ≤ 1 := by by_contra hgt; exact hex2 ⟨c, hcK, by omega⟩
        have hc_self := mem_domSubtree_self hcA
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp
          (le_antisymm hle1 (Finset.card_pos.mpr ⟨c, hc_self⟩))
        rw [hu, Finset.mem_singleton] at hc_self; exact ⟨hcA, hK_ne_i₀ c hcK, hc_self ▸ hu⟩

private theorem exists_coloring_card_fiber_eq_of_forall_degree_lt :
    ∀ (r : ℕ), 1 ≤ r → ∀ (s : ℕ) {W : Type u} [Fintype W]
      (G : SimpleGraph W) [DecidableRel G.Adj], Fintype.card W = r * s → (∀ v, G.degree v < r) →
      ∃ c : G.Coloring (Fin r), ∀ i : Fin r, #(c.fiber i) = s := by
  intro r; refine Nat.strong_induction_on r fun r ih_r hr s W _ G _ hW hdeg ↦ ?_
  by_cases hr1 : r = 1
  · subst hr1
    refine (equitablyColorable_iff_exists_card_fiber_eq hW).mp (equitablyColorable_one_iff.mpr ?_)
    ext u v; simp only [bot_adj, iff_false]; intro hadj
    have h1 : 1 ≤ G.degree u := Finset.card_pos.mpr ⟨v, (mem_neighborFinset G u v).mpr hadj⟩
    have h2 := hdeg u; omega
  · cases s with
    | zero =>
      rw [mul_zero] at hW; have : IsEmpty W := Fintype.card_eq_zero_iff.mp hW
      exact ⟨Coloring.ofIsEmpty, fun _ ↦ Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _)⟩
    | succ s₀ =>
      let s := s₀ + 1; have hs : 1 ≤ s := Nat.succ_pos s₀; classical
      suffices h_edges : ∀ (m : ℕ) (H : SimpleGraph W) [DecidableRel H.Adj],
          #H.edgeFinset = m → (∀ v, H.degree v < r) →
          ∃ c : H.Coloring (Fin r), ∀ i : Fin r, #(c.fiber i) = s from
        h_edges #G.edgeFinset G rfl hdeg
      intro m; induction m with
      | zero =>
        intro H _ hm _
        have hHbot : H = ⊥ := by
          ext u v; simp only [bot_adj, iff_false]; intro hadj
          have hmem : s(u, v) ∈ H.edgeFinset := mem_edgeFinset.mpr hadj
          exact Finset.notMem_empty _ (Finset.card_eq_zero.mp hm ▸ hmem)
        let e : W ≃ Fin r × Fin s := (Fintype.equivFinOfCardEq hW).trans finProdFinEquiv.symm
        let c : H.Coloring (Fin r) :=
          Coloring.mk (fun v ↦ (e v).1) fun hadj _ ↦ by rw [hHbot] at hadj; exact hadj
        refine ⟨c, fun i ↦ ?_⟩
        have hfib : c.fiber i = (Finset.univ : Finset (Fin s)).map
            ⟨fun q ↦ e.symm (i, q), fun _ _ h ↦ (Prod.ext_iff.mp (e.symm.injective h)).2⟩ := by
          ext v; simp only [Coloring.mem_fiber, Finset.mem_map, Finset.mem_univ, true_and]
          change (e v).1 = i ↔ ∃ a : Fin s, e.symm (i, a) = v
          exact ⟨fun hv ↦ ⟨(e v).2, by rw [← hv, Prod.eta, e.symm_apply_apply]⟩,
            by rintro ⟨q, rfl⟩; simp⟩
        rw [hfib, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      | succ m ih_m =>
        intro H _ hm hHdeg
        obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < #H.edgeFinset)
        induction e₀ using Sym2.ind with | _ u₀ v₀ =>
          let H₀ := H.deleteEdges (({s(u₀, v₀)} : Finset (Sym2 W)) : Set (Sym2 W))
          have hm₀ : #H₀.edgeFinset = m := by
            dsimp only [H₀]; rw [edgeFinset_deleteEdges, Finset.sdiff_singleton_eq_erase,
              Finset.card_erase_of_mem he₀, hm]; rfl
          obtain ⟨c₀, hc₀⟩ := ih_m H₀ hm₀ fun v ↦
            (degree_le_of_le (deleteEdges_le _) : H₀.degree v ≤ H.degree v).trans_lt (hHdeg v)
          by_cases hsame : c₀ u₀ = c₀ v₀
          · by_contra hno; let i₀ := c₀ u₀
            let P : Fin r → Finset W :=
              fun i ↦ if i = i₀ then (c₀.fiber i₀).erase u₀ else c₀.fiber i
            have hsubP : ∀ i, P i ⊆ c₀.fiber i := fun i ↦ by
              dsimp only [P]; split_ifs with hi
              exacts [hi ▸ Finset.erase_subset _ _, Finset.Subset.refl _]
            have hnotu₀ : ∀ i, u₀ ∉ P i := fun i ↦ by
              dsimp only [P]; split_ifs with hi
              exacts [Finset.notMem_erase u₀ _, fun h ↦ hi ((c₀.mem_fiber i u₀).mp h).symm]
            refine false_of_exists_isAlmostEquitable (P₀ := P) (i₀₀ := i₀) (x₀₀ := u₀) hs
              (fun b' hb' hb'1 s' {W'} _ H' _ hW' hH' ↦ ih_r b' hb' hb'1 s' H' hW' hH') hHdeg hno
              ⟨hnotu₀, fun i₁ _ i₂ _ hne ↦ (c₀.disjoint_fiber hne).mono (hsubP i₁) (hsubP i₂),
               fun v hvu₀ ↦ ⟨c₀ v, by
                 dsimp only [P]; split_ifs with hi
                 exacts [Finset.mem_erase.mpr ⟨hvu₀, (c₀.mem_fiber i₀ v).mpr hi⟩,
                   (c₀.mem_fiber (c₀ v) v).mpr rfl]⟩,
               fun i a ha b hb hab hadj ↦ c₀.isIndepSet_fiber i (hsubP i ha) (hsubP i hb) hab
                 (deleteEdges_adj.mpr ⟨hadj, by simp [show s(a, b) ≠ s(u₀, v₀) from fun he ↦
                   (Sym2.eq_iff.mp he).elim (fun h ↦ hnotu₀ i (h.1 ▸ ha))
                     (fun h ↦ hnotu₀ i (h.2 ▸ hb))]⟩),
               by simp only [P, ↓reduceIte, Finset.card_erase_of_mem
                    ((c₀.mem_fiber i₀ u₀).mpr rfl), hc₀ i₀],
               fun i hi ↦ by simp only [P, hi, ↓reduceIte, hc₀ i]⟩
          · refine ⟨Coloring.mk c₀ fun {a b} hab hEq ↦ ?_, hc₀⟩
            by_cases he : s(a, b) = s(u₀, v₀)
            · exact (Sym2.eq_iff.mp he).elim (fun ⟨h1, h2⟩ ↦ hsame (h1 ▸ h2 ▸ hEq))
                (fun ⟨h1, h2⟩ ↦ hsame (h1 ▸ h2 ▸ hEq).symm)
            · exact c₀.valid (deleteEdges_adj.mpr ⟨hab, by simp [he]⟩) hEq

end KiersteadKostochka

/-! ### The Hajnal–Szemerédi Theorem and Equitable Independent-Set Partitions -/

section HajnalSzemeredi

variable {V : Type*}

/-- **Hajnal–Szemerédi Theorem** (pointwise-degree form, Hajnal–Szemerédi 1970;
Kierstead–Kostochka 2008): if `1 ≤ r` and every vertex of a finite graph `G` has degree strictly
less than `r`, then `G` is equitably `r`-colorable. -/
theorem equitablyColorable_of_forall_degree_lt {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (hdeg : ∀ v, G.degree v < r) :
    G.EquitablyColorable r := by
  classical
  let n := Fintype.card V; let s := (n + r - 1) / r; let t := r * s - n
  have hdiv : r * s + (n + r - 1) % r = n + r - 1 := Nat.div_add_mod (n + r - 1) r
  have hmod : (n + r - 1) % r < r := Nat.mod_lt (n + r - 1) hr
  have ht_lt : t < r := by dsimp only [t]; omega
  let G' : SimpleGraph (V ⊕ Fin t) := G ⊕g (⊤ : SimpleGraph (Fin t))
  have hcard' : Fintype.card (V ⊕ Fin t) = r * s := by
    rw [Fintype.card_sum, Fintype.card_fin]; change n + t = r * s; dsimp only [t]; omega
  have hdeg' : ∀ x : V ⊕ Fin t, @degree _ G' x (Fintype.ofFinite _) < r := fun x ↦ by
    have hdeg_eq : @degree _ G' x (Fintype.ofFinite _) = #(Finset.univ.filter (G'.Adj x)) := by
      have : DecidableRel G'.Adj := Classical.decRel G'.Adj
      rw [← card_neighborFinset_eq_degree (G := G')]; congr 1; ext y; simp [mem_neighborFinset]
    rw [hdeg_eq]; cases x with
    | inl v =>
      rw [show Finset.univ.filter (G'.Adj (.inl v)) =
          (G.neighborFinset v).map ⟨Sum.inl, Sum.inl_injective⟩ from by
        ext (v' | j') <;> simp [G', mem_neighborFinset], Finset.card_map,
        card_neighborFinset_eq_degree]
      exact hdeg v
    | inr j =>
      rw [show Finset.univ.filter (G'.Adj (.inr j)) =
          ((Finset.univ : Finset (Fin t)).erase j).map ⟨Sum.inr, Sum.inr_injective⟩ from by
        ext (v' | j') <;> simp [G', eq_comm], Finset.card_map,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      omega
  obtain ⟨c', hc'⟩ := @exists_coloring_card_fiber_eq_of_forall_degree_lt r hr s (V ⊕ Fin t) _ G'
    (Classical.decRel G'.Adj) hcard' (fun x ↦ by convert hdeg' x)
  let c : G.Coloring (Fin r) := c'.sumLeft
  have hfib_split : ∀ i : Fin r, #(c.fiber i) + #(c'.sumRight.fiber i) = s := fun i ↦ by
    rw [← Finset.card_disjSum, show (c.fiber i).disjSum (c'.sumRight.fiber i) = c'.fiber i from by
      ext (v | j) <;> simp [c, Coloring.sumLeft, Coloring.sumRight], hc' i]
  have hright_le : ∀ i : Fin r, #(c'.sumRight.fiber i) ≤ 1 := fun i ↦
    Finset.card_le_one_iff.mpr fun {a b} ha hb ↦ by
      by_contra hab; exact c'.sumRight.valid (hab : (⊤ : SimpleGraph (Fin t)).Adj a b)
        (((c'.sumRight.mem_fiber i a).mp ha).trans ((c'.sumRight.mem_fiber i b).mp hb).symm)
  refine equitablyColorable_iff_isEquitableColoring.mpr ⟨c, fun i j ↦ ?_⟩
  have := hfib_split i; have := hfib_split j; have := hright_le i; have := hright_le j; omega

/-- **Hajnal–Szemerédi Theorem** (`maxDegree ≤ d` form): every finite simple graph `G` with
`G.maxDegree ≤ d` is equitably `(d + 1)`-colorable. -/
theorem equitablyColorable_succ_of_maxDegree_le {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {d : ℕ} (hΔ : G.maxDegree ≤ d) :
    G.EquitablyColorable (d + 1) :=
  equitablyColorable_of_forall_degree_lt (Nat.succ_pos d) fun v ↦
    Nat.lt_succ_of_le ((G.degree_le_maxDegree v).trans hΔ)

/-- **Hajnal–Szemerédi Theorem** (`maxDegree < k` form): every finite simple graph `G` with
`G.maxDegree < k` is equitably `k`-colorable. -/
theorem equitablyColorable_of_maxDegree_lt {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {k : ℕ} (hk : G.maxDegree < k) :
    G.EquitablyColorable k :=
  equitablyColorable_of_forall_degree_lt (by omega) fun v ↦
    (G.degree_le_maxDegree v).trans_lt hk

/-- **Hajnal–Szemerédi Theorem** (1970): every finite simple graph `G` is equitably
`(G.maxDegree + 1)`-colorable. -/
theorem hajnal_szemeredi {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] :
    G.EquitablyColorable (G.maxDegree + 1) :=
  equitablyColorable_succ_of_maxDegree_le le_rfl

/-- **Equitable Independent-Set Partition Corollary**: if `G.maxDegree < k`, the vertex set `V`
can be partitioned into `k` pairwise disjoint `G`-independent finsets `S : Fin k → Finset V` whose
sizes differ by at most `1` and lie between `⌊|V| / k⌋` and `⌈|V| / k⌉`. -/
theorem exists_equitable_indepSet_partition_of_maxDegree_lt {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {k : ℕ} (hk : G.maxDegree < k) :
    ∃ S : Fin k → Finset V,
      (Set.univ : Set (Fin k)).PairwiseDisjoint S ∧
      Finset.univ.biUnion S = Finset.univ ∧
      (∀ i : Fin k, G.IsIndepSet (S i : Set V)) ∧
      (∀ i j : Fin k, #(S i) ≤ #(S j) + 1) ∧
      (∀ i : Fin k, Fintype.card V / k ≤ #(S i)) ∧
      (∀ i : Fin k, #(S i) ≤ (Fintype.card V + k - 1) / k) := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨c, hc⟩ := equitablyColorable_iff_isEquitableColoring.mp
    (equitablyColorable_of_maxDegree_lt hk)
  exact ⟨c.fiber, c.pairwiseDisjoint_fiber, c.biUnion_fiber, c.isIndepSet_fiber, hc,
    hc.div_le_card_fiber hk1, hc.card_fiber_le_ceil_div hk1⟩

end HajnalSzemeredi

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness for `Coloring.IsEquitableColoring`: the canonical `4`-coloring `selfColoring`
of `K₄` is equitable. -/
theorem isEquitableColoring_selfColoring_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).selfColoring.IsEquitableColoring := fun i j ↦ by
  have hcard : ∀ a : Fin 4, #((⊤ : SimpleGraph (Fin 4)).selfColoring.fiber a) = 1 := fun a ↦ by
    rw [show (⊤ : SimpleGraph (Fin 4)).selfColoring.fiber a = {a} from by
      ext v; simp only [Coloring.mem_fiber, Finset.mem_singleton]; rfl, Finset.card_singleton]
  rw [hcard i, hcard j]; omega

/-- Negative witness for `Coloring.IsEquitableColoring`: the constant `0`-coloring of `⊥` on
`Fin 2` with `2` colors has fiber sizes `2` and `0`, hence is not equitable. -/
theorem not_isEquitableColoring_const_bot_fin_two :
    ¬ (Coloring.mk (G := (⊥ : SimpleGraph (Fin 2))) (fun _ ↦ (0 : Fin 2))
        (by intro _ _ h; exact False.elim h)).IsEquitableColoring := fun heq ↦ by
  let c : (⊥ : SimpleGraph (Fin 2)).Coloring (Fin 2) :=
    Coloring.mk (fun _ ↦ 0) (by intro _ _ h; exact False.elim h)
  have h0 : #(c.fiber 0) = 2 := by
    rw [show c.fiber 0 = Finset.univ from by
      ext v; simp only [Coloring.mem_fiber, Finset.mem_univ, iff_true]; rfl]; simp
  have h1 : #(c.fiber 1) = 0 := by
    rw [show c.fiber 1 = ∅ from by
      ext v; simp only [Coloring.mem_fiber, Finset.notMem_empty, iff_false]
      change (0 : Fin 2) ≠ 1; decide]; simp
  have hle : #(c.fiber 0) ≤ #(c.fiber 1) + 1 := heq 0 1; omega

/-- Positive witness on `K₄`: `K₄` (`maxDegree = 3`) is equitably `4`-colorable. -/
theorem equitablyColorable_top_fin_four : (⊤ : SimpleGraph (Fin 4)).EquitablyColorable 4 :=
  equitablyColorable_of_card_le (by simp)

/-- Sharpness witness on `K₄`: `K₄` (`maxDegree = 3`) is not equitably `3`-colorable. -/
theorem not_equitablyColorable_top_fin_four_three :
    ¬ (⊤ : SimpleGraph (Fin 4)).EquitablyColorable 3 := fun h ↦
  (h.colorable.cliqueFree (by omega : 3 < 4)) Finset.univ ⟨fun _ _ _ _ hne ↦ hne, by simp⟩

/-- The complete bipartite graph `K_{3,3}` has `maxDegree = 3`. -/
theorem maxDegree_completeBipartiteGraph_fin_three_three
    [DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj] :
    (completeBipartiteGraph (Fin 3) (Fin 3)).maxDegree = 3 := by
  have hdeg : ∀ x : Fin 3 ⊕ Fin 3, (completeBipartiteGraph (Fin 3) (Fin 3)).degree x = 3 := by
    rintro (v | w)
    · rw [← card_neighborFinset_eq_degree, show (completeBipartiteGraph (Fin 3) (Fin 3)
          ).neighborFinset (.inl v) = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ from by
        ext (a | b) <;> simp [mem_neighborFinset]]; simp
    · rw [← card_neighborFinset_eq_degree, show (completeBipartiteGraph (Fin 3) (Fin 3)
          ).neighborFinset (.inr w) = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ from by
        ext (a | b) <;> simp [mem_neighborFinset]]; simp
  refine le_antisymm ((completeBipartiteGraph (Fin 3) (Fin 3)).maxDegree_le_of_forall_degree_le 3
    fun x ↦ (hdeg x).le) ?_
  have h0 := degree_le_maxDegree (completeBipartiteGraph (Fin 3) (Fin 3)) (Sum.inl 0)
  rw [hdeg (Sum.inl 0)] at h0; exact h0

/-- Sharpness witness separating ordinary and equitable colorability: `K_{3,3}` is bipartite
(`2`- and `3`-colorable) with `maxDegree = 3`, yet is **not** equitably `3`-colorable. -/
theorem not_equitablyColorable_completeBipartiteGraph_fin_three_three :
    ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).EquitablyColorable 3 := by
  intro h
  obtain ⟨c, hc⟩ := equitablyColorable_iff_isEquitableColoring.mp h
  have hfib2 : ∀ i : Fin 3, #(c.fiber i) = 2 :=
    (c.isEquitableColoring_fin_iff_forall_card_fiber_eq
      (by simp : Fintype.card (Fin 3 ⊕ Fin 3) = 3 * 2)).mp hc
  let leftColors : Finset (Fin 3) := Finset.univ.image (fun v : Fin 3 ↦ c (.inl v))
  have hleft_sub : ∀ i ∈ leftColors, c.fiber i ⊆
      (Finset.univ : Finset (Fin 3)).map ⟨Sum.inl, Sum.inl_injective⟩ := fun i hi x hx ↦ by
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hi
    cases x with
    | inl u => simp
    | inr w => exact (c.valid
        (by simp : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inl v) (.inr w))
        (hv.trans ((c.mem_fiber i (.inr w)).mp hx).symm)).elim
  have hsum_le : leftColors.card * 2 ≤ 3 := by
    calc leftColors.card * 2 = ∑ i ∈ leftColors, #(c.fiber i) := by
            rw [Finset.sum_congr rfl fun i _ ↦ hfib2 i, Finset.sum_const, smul_eq_mul]
      _ = #(leftColors.biUnion c.fiber) :=
          (Finset.card_biUnion (c.pairwiseDisjoint_fiber.subset (Set.subset_univ _))).symm
      _ ≤ #((Finset.univ : Finset (Fin 3)).map ⟨Sum.inl, Sum.inl_injective⟩) :=
          Finset.card_le_card (Finset.biUnion_subset.mpr hleft_sub)
      _ = 3 := by simp
  have hne : leftColors.Nonempty := ⟨c (.inl 0), Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (le_antisymm (by omega) (Finset.card_pos.mpr hne))
  have hall_inl : (Finset.univ : Finset (Fin 3)).map ⟨Sum.inl, Sum.inl_injective⟩ ⊆ c.fiber i₀ := by
    rintro x hx; obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx
    have hmem : c (.inl v) ∈ leftColors := Finset.mem_image_of_mem _ (Finset.mem_univ v)
    rw [hi₀, Finset.mem_singleton] at hmem; exact (c.mem_fiber i₀ (.inl v)).mpr hmem
  have hge3 : 3 ≤ #(c.fiber i₀) := by simpa using Finset.card_le_card hall_inl
  have heq2 := hfib2 i₀; omega

/-- Positive witness on `K_{3,3}` matching `maxDegree + 1 = 4`: `K_{3,3}` is equitably
`4`-colorable and `3`-colorable (though not equitably `3`-colorable). -/
theorem equitablyColorable_completeBipartiteGraph_fin_three_three_four :
    (completeBipartiteGraph (Fin 3) (Fin 3)).EquitablyColorable 4 ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).Colorable 3 := by
  classical
  refine ⟨?_, ⟨Coloring.mk (fun x : Fin 3 ⊕ Fin 3 ↦ Sum.elim (fun _ ↦ (0 : Fin 3)) (fun _ ↦ 1) x)
    fun {a b} hab ↦ by rcases a with a | a <;> rcases b with b | b <;> simp at hab ⊢⟩⟩
  have hΔ := maxDegree_completeBipartiteGraph_fin_three_three
  rw [show (4 : ℕ) = (completeBipartiteGraph (Fin 3) (Fin 3)).maxDegree + 1 by omega]
  exact hajnal_szemeredi

end Witnesses

end SimpleGraph
