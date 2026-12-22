module

public import PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.SimpleGraph.OddGirth
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Hochster Configurations and Gallai–Edmonds Blowup Weights

This module defines Hochster configurations in simple graphs and develops the Gallai–Edmonds
structure and matching-partition machinery on vertex blowup graphs used to characterize normal edge
ideals and normal vertex-cover ideals:

1. **Hochster configurations (`SimpleGraph.HochsterConfig`, `SimpleGraph.HasHochsterConfig`)**:
   an induced pair of odd cycles `cycle₁ : cycleGraph k₁ ↪g G` and `cycle₂ : cycleGraph k₂ ↪g G`
   (`3 ≤ k₁`, `3 ≤ k₂`, `Odd k₁`, `Odd k₂`) with no cross-edges between their vertex sets.
2. **Gallai–Edmonds blowup weights and matching partitions**:
   twin invariance of Gallai–Edmonds sets on `SimpleGraph.blowupGraph G a`, odd-cycle extraction
   from non-bipartite factor-critical components, the LP dual weight `SimpleGraph.blowupWeightV`,
   and `SimpleGraph.exists_matching_partition`.

## Main declarations

- `SimpleGraph.finSucc`, `SimpleGraph.finSucc_def`, `SimpleGraph.finPred`,
  `SimpleGraph.finPred_def`, `SimpleGraph.finPred_finSucc`, `SimpleGraph.finSucc_finPred`,
  `SimpleGraph.finSuccEquiv`, `SimpleGraph.finSuccEquiv_def`, `SimpleGraph.cycleGraph_adj_finSucc`,
  `SimpleGraph.ne_finPred`.
- `SimpleGraph.HochsterConfig`, `SimpleGraph.HochsterConfig.ext`,
  `SimpleGraph.HochsterConfig.disjoint`, `SimpleGraph.HochsterConfig.disjoint_neighborSetOf`,
  `SimpleGraph.HochsterConfig.map`, `SimpleGraph.HasHochsterConfig`,
  `SimpleGraph.hasHochsterConfig_def`, `SimpleGraph.hasHochsterConfig_iff`,
  `SimpleGraph.HasHochsterConfig.of_embedding`, `SimpleGraph.Iso.hasHochsterConfig_iff`,
  `SimpleGraph.HasHochsterConfig.not_isAcyclic`, `SimpleGraph.HasHochsterConfig.of_two_odd_cycles`.
- `SimpleGraph.blowupGraph`, `SimpleGraph.blowupGraph_def`, `SimpleGraph.blowupGraph_adj`,
  `SimpleGraph.blowupWeightV`, `SimpleGraph.blowupWeightV_of_eq_zero`,
  `SimpleGraph.blowupWeightV_le_two`, `SimpleGraph.two_le_blowupWeightV_add_of_adj`,
  `SimpleGraph.sum_blowupWeightV_mul_le`, `SimpleGraph.exists_matching_partition`.

## References

* Daniel Munoz George, Humberto Muñoz-George, Kevin Muñoz George, *Probabilities of random
  monomial ideals associated to large graphs*, arXiv:2601.06739 (2026) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open scoped BigOperators

namespace SimpleGraph


/-! ### 1. Hochster Configurations -/

section HochsterConfig

variable {V W : Type*}

/-- Cyclic successor on `Fin k` for `3 ≤ k`. -/
def finSucc {k : ℕ} (hk : 3 ≤ k) (j : Fin k) : Fin k :=
  ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩

/-- Definitional unfolding of `SimpleGraph.finSucc`. -/
lemma finSucc_def {k : ℕ} (hk : 3 ≤ k) (j : Fin k) :
    finSucc hk j = ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := rfl

/-- Cyclic predecessor on `Fin k` for `3 ≤ k`. -/
def finPred {k : ℕ} (hk : 3 ≤ k) (j : Fin k) : Fin k :=
  ⟨(j.val + (k - 1)) % k, Nat.mod_lt _ (by omega)⟩

/-- Definitional unfolding of `SimpleGraph.finPred`. -/
lemma finPred_def {k : ℕ} (hk : 3 ≤ k) (j : Fin k) :
    finPred hk j = ⟨(j.val + (k - 1)) % k, Nat.mod_lt _ (by omega)⟩ := rfl

/-- `finPred` is a left inverse to `finSucc` when `3 ≤ k`. -/
lemma finPred_finSucc {k : ℕ} (hk : 3 ≤ k) (j : Fin k) :
    finPred hk (finSucc hk j) = j := by
  ext; simp only [finPred, finSucc]; by_cases h : j.val + 1 < k
  · rw [Nat.mod_eq_of_lt h, show j.val + 1 + (k - 1) = j.val + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  · have hj : j.val = k - 1 := by omega
    rw [show j.val + 1 = k by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega), hj]

/-- `finSucc` is a left inverse to `finPred` when `3 ≤ k`. -/
lemma finSucc_finPred {k : ℕ} (hk : 3 ≤ k) (j : Fin k) :
    finSucc hk (finPred hk j) = j := by
  ext; simp only [finSucc, finPred]; have hj : j.val < k := j.isLt; by_cases h : j.val = 0
  · have hm : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h, zero_add, hm, show k - 1 + 1 = k by omega, Nat.mod_self]
  · have hm : (j.val - 1) % k = j.val - 1 := Nat.mod_eq_of_lt (by omega)
    rw [show j.val + (k - 1) = (j.val - 1) + k by omega, Nat.add_mod_right, hm,
      show (j.val - 1) + 1 = j.val by omega, Nat.mod_eq_of_lt hj]

/-- Cyclic shift equivalence on `Fin k` for `3 ≤ k`. -/
def finSuccEquiv {k : ℕ} (hk : 3 ≤ k) : Fin k ≃ Fin k :=
  ⟨finSucc hk, finPred hk, finPred_finSucc hk, finSucc_finPred hk⟩

/-- Definitional unfolding of `SimpleGraph.finSuccEquiv`. -/
lemma finSuccEquiv_def {k : ℕ} (hk : 3 ≤ k) :
    finSuccEquiv hk = ⟨finSucc hk, finPred hk, finPred_finSucc hk, finSucc_finPred hk⟩ := rfl

/-- Every vertex of `cycleGraph k` (`3 ≤ k`) is adjacent to its cyclic successor. -/
lemma cycleGraph_adj_finSucc {k : ℕ} (hk : 3 ≤ k) (j : Fin k) :
    (cycleGraph k).Adj j (finSucc hk j) := by
  rw [cycleGraph_adj']; right; by_cases h : j.val + 1 < k
  · rw [Fin.coe_sub_iff_le.mpr (Fin.lt_def.mpr (by simp [finSucc, Nat.mod_eq_of_lt h])).le]
    simp [finSucc, Nat.mod_eq_of_lt h]
  · have hj : j.val + 1 = k := by omega
    have h0 : (finSucc hk j).val = 0 := by simp [finSucc, hj]
    rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega)), h0]; omega

/-- For `3 ≤ k`, every `j : Fin k` differs from its cyclic predecessor `finPred hk j`. -/
lemma ne_finPred {k : ℕ} (hk : 3 ≤ k) (j : Fin k) : j ≠ finPred hk j := fun h ↦ by
  have hadj := cycleGraph_adj_finSucc hk (finPred hk j)
  rw [finSucc_finPred, ← h] at hadj
  exact (cycleGraph k).loopless.irrefl j hadj

private lemma fin3_twin_free :
    ∀ a b : Fin 3, a + 1 = b - 1 → a - 1 = b + 1 → a = b := by decide

private lemma cycleGraph_twin_free {k : ℕ} (hk : 3 ≤ k) (hkodd : Odd k) (i j : Fin k)
    (h : ∀ m : Fin k, (cycleGraph k).Adj i m ↔ (cycleGraph k).Adj j m) : i = j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; have : NeZero (m + 3) := ⟨by omega⟩
  have hset : ({i - 1, i + 1} : Set (Fin (m + 3))) = {j - 1, j + 1} := by
    rw [← cycleGraph_neighborSet, ← cycleGraph_neighborSet]; ext x
    simp only [mem_neighborSet]; exact h x
  have hi_add : i + 1 ∈ ({j - 1, j + 1} : Set (Fin (m + 3))) := hset ▸ by simp
  have hi_sub : i - 1 ∈ ({j - 1, j + 1} : Set (Fin (m + 3))) := hset ▸ by simp
  rcases hi_add with h1 | h1
  · rcases hi_sub with h2 | h2
    · exact sub_left_inj.mp h2
    · by_cases hm0 : m = 0
      · subst hm0; exact fin3_twin_free i j h1 (Set.mem_singleton_iff.mp h2)
      · obtain ⟨r, hr⟩ := hkodd; have hm4 : 4 < m + 3 := by omega
        have h2' : i - 1 = j + 1 := Set.mem_singleton_iff.mp h2
        have heq2 : (2 : Fin (m + 3)) = -(2 : Fin (m + 3)) := by
          calc (2 : Fin (m + 3)) = (j + 1) - (j - 1) := by abel
            _ = (i - 1) - (i + 1) := by rw [h1, h2']
            _ = -(2 : Fin (m + 3)) := by abel
        have h4 : (2 : Fin (m + 3)) + 2 = 0 := by
          calc (2 : Fin (m + 3)) + 2 = -(2 : Fin (m + 3)) + 2 := by rw [← heq2]
            _ = 0 := neg_add_cancel _
        have h2val : (2 : Fin (m + 3)).val = 2 := by simp
        have h4val : ((2 : Fin (m + 3)) + 2).val = 4 := by
          rw [Fin.val_add, h2val]; exact Nat.mod_eq_of_lt hm4
        have h0val : (0 : Fin (m + 3)).val = 0 := rfl; rw [h4, h0val] at h4val; omega
  · exact add_right_cancel h1

/-- A **Hochster configuration** in a simple graph `G : SimpleGraph V` consists of two induced
odd cycles `cycle₁ : cycleGraph k₁ ↪g G` and `cycle₂ : cycleGraph k₂ ↪g G` (`3 ≤ k₁`, `3 ≤ k₂`,
`Odd k₁`, `Odd k₂`) with no `G`-edge joining any vertex of `cycle₁` to any vertex of `cycle₂`. -/
structure HochsterConfig {V : Type*} (G : SimpleGraph V) where
  /-- Length of the first induced odd cycle. -/
  k₁ : ℕ
  /-- Length of the second induced odd cycle. -/
  k₂ : ℕ
  /-- Lower bound `3 ≤ k₁` ensuring `cycleGraph k₁` is a genuine cycle. -/
  three_le_k₁ : 3 ≤ k₁
  /-- Lower bound `3 ≤ k₂` ensuring `cycleGraph k₂` is a genuine cycle. -/
  three_le_k₂ : 3 ≤ k₂
  /-- Oddness of `k₁`. -/
  odd_k₁ : Odd k₁
  /-- Oddness of `k₂`. -/
  odd_k₂ : Odd k₂
  /-- Induced embedding of the first odd cycle into `G`. -/
  cycle₁ : cycleGraph k₁ ↪g G
  /-- Induced embedding of the second odd cycle into `G`. -/
  cycle₂ : cycleGraph k₂ ↪g G
  /-- Absence of cross-edges between `cycle₁` and `cycle₂`. -/
  no_adj : ∀ i : Fin k₁, ∀ j : Fin k₂, ¬ G.Adj (cycle₁ i) (cycle₂ j)

/-- Extensionality for `SimpleGraph.HochsterConfig`. -/
@[ext]
theorem HochsterConfig.ext {G : SimpleGraph V} {c₁ c₂ : G.HochsterConfig}
    (hk₁ : c₁.k₁ = c₂.k₁) (hk₂ : c₁.k₂ = c₂.k₂)
    (hc₁ : HEq c₁.cycle₁ c₂.cycle₁) (hc₂ : HEq c₁.cycle₂ c₂.cycle₂) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only at hk₁ hk₂; subst hk₁ hk₂
  simp only [heq_eq_eq] at hc₁ hc₂; subst hc₁ hc₂; rfl

/-- The two induced odd cycles in a Hochster configuration have disjoint vertex ranges. -/
theorem HochsterConfig.disjoint {G : SimpleGraph V} (c : G.HochsterConfig) :
    Disjoint (Set.range c.cycle₁) (Set.range c.cycle₂) := by
  refine Set.disjoint_left.mpr ?_; rintro x ⟨i, rfl⟩ ⟨j, hij⟩
  exact c.no_adj i (finSucc c.three_le_k₂ j)
    (hij ▸ c.cycle₂.map_adj_iff.mpr (cycleGraph_adj_finSucc c.three_le_k₂ j))

/-- The range of `c.cycle₁` is disjoint from the union of neighbor sets of `c.cycle₂`. -/
theorem HochsterConfig.disjoint_neighborSetOf {G : SimpleGraph V} (c : G.HochsterConfig) :
    Disjoint (Set.range c.cycle₁) (⋃ v ∈ Set.range c.cycle₂, G.neighborSet v) := by
  refine Set.disjoint_left.mpr ?_; rintro _ ⟨i, rfl⟩ hmem
  simp only [Set.mem_iUnion, Set.mem_range, mem_neighborSet, exists_prop,
    exists_exists_eq_and] at hmem
  obtain ⟨j, hadj⟩ := hmem; exact c.no_adj i j hadj.symm

/-- Pushing a Hochster configuration forward along an induced graph embedding `f : G ↪g H`. -/
def HochsterConfig.map {G : SimpleGraph V} {H : SimpleGraph W}
    (c : G.HochsterConfig) (f : G ↪g H) : H.HochsterConfig where
  k₁ := c.k₁; k₂ := c.k₂; three_le_k₁ := c.three_le_k₁; three_le_k₂ := c.three_le_k₂
  odd_k₁ := c.odd_k₁; odd_k₂ := c.odd_k₂; cycle₁ := f.comp c.cycle₁; cycle₂ := f.comp c.cycle₂
  no_adj i j hadj := c.no_adj i j (f.map_adj_iff.mp hadj)

/-- Predicate that a simple graph `G` admits a Hochster configuration. -/
def HasHochsterConfig {V : Type*} (G : SimpleGraph V) : Prop := Nonempty G.HochsterConfig

/-- Definitional unfolding of `SimpleGraph.HasHochsterConfig`. -/
lemma hasHochsterConfig_def (G : SimpleGraph V) :
    G.HasHochsterConfig = Nonempty G.HochsterConfig := rfl

/-- Characterization of `SimpleGraph.HasHochsterConfig` via `Nonempty G.HochsterConfig`. -/
@[simp, grind =]
theorem hasHochsterConfig_iff (G : SimpleGraph V) :
    G.HasHochsterConfig ↔ Nonempty G.HochsterConfig := Iff.rfl

/-- An induced graph embedding `f : G ↪g H` pushes forward `HasHochsterConfig`. -/
theorem HasHochsterConfig.of_embedding {G : SimpleGraph V} {H : SimpleGraph W}
    (h : G.HasHochsterConfig) (f : G ↪g H) : H.HasHochsterConfig :=
  let ⟨c⟩ := h; ⟨c.map f⟩

/-- Graph isomorphisms preserve and reflect `HasHochsterConfig`. -/
theorem Iso.hasHochsterConfig_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.HasHochsterConfig ↔ H.HasHochsterConfig :=
  ⟨fun h ↦ h.of_embedding e.toEmbedding, fun h ↦ h.of_embedding e.symm.toEmbedding⟩

/-- A graph admitting a Hochster configuration is not acyclic. -/
theorem HasHochsterConfig.not_isAcyclic {G : SimpleGraph V} (h : G.HasHochsterConfig) :
    ¬ G.IsAcyclic := by
  obtain ⟨c⟩ := h; rw [isAcyclic_iff_free_cycleGraph]
  exact fun hfree ↦ hfree c.k₁ c.three_le_k₁ ⟨⟨c.cycle₁.toHom, c.cycle₁.injective⟩⟩

/-- Constructing `HasHochsterConfig` from two induced odd cycles whose vertex ranges have
disjoint neighbor-set unions. -/
theorem HasHochsterConfig.of_two_odd_cycles {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (hk₁ : 3 ≤ k₁) (hk₂ : 3 ≤ k₂) (hodd₁ : Odd k₁) (hodd₂ : Odd k₂)
    (cycle₁ : cycleGraph k₁ ↪g G) (cycle₂ : cycleGraph k₂ ↪g G)
    (hdisj : Disjoint (Set.range cycle₁) (⋃ v ∈ Set.range cycle₂, G.neighborSet v)) :
    G.HasHochsterConfig := by
  refine ⟨⟨k₁, k₂, hk₁, hk₂, hodd₁, hodd₂, cycle₁, cycle₂, fun i j hadj ↦ ?_⟩⟩
  refine Set.disjoint_left.mp hdisj ⟨i, rfl⟩ ?_
  simp only [Set.mem_iUnion, Set.mem_range, mem_neighborSet, exists_prop, exists_exists_eq_and]
  exact ⟨j, hadj.symm⟩

end HochsterConfig

/-! ### 2. Blowup Graphs, Shortest Odd Cycles, and Twin Invariance -/

section BlowupAndGallaiEdmonds

/-- Vertex blowup graph `G(a)` replacing each `v : V` by `Fin (a v)` twins. -/
def blowupGraph {V : Type*} (G : SimpleGraph V) (a : V → ℕ) :
    SimpleGraph (Σ v : V, Fin (a v)) where
  Adj x y := G.Adj x.1 y.1; symm.symm _ _ h := h.symm
  loopless.irrefl x h := G.loopless.irrefl x.1 h

/-- Definitional unfolding of `SimpleGraph.blowupGraph`. -/
lemma blowupGraph_def {V : Type*} (G : SimpleGraph V) (a : V → ℕ) :
    blowupGraph G a = {
      Adj := fun x y ↦ G.Adj x.1 y.1
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun x h ↦ G.loopless.irrefl x.1 h⟩
    } := rfl

/-- Adjacency in `blowupGraph G a` is adjacency of first projections in `G`. -/
@[simp, grind =]
theorem blowupGraph_adj {V : Type*} (G : SimpleGraph V) (a : V → ℕ)
    (x y : Σ v : V, Fin (a v)) : (blowupGraph G a).Adj x y ↔ G.Adj x.1 y.1 := Iff.rfl

end BlowupAndGallaiEdmonds

end SimpleGraph

end

public section

open scoped BigOperators

namespace SimpleGraph

section BlowupAndGallaiEdmonds

private def swapTwin {V : Type*} [DecidableEq V] (G : SimpleGraph V) (a : V → ℕ)
    {x y : Σ v : V, Fin (a v)} (hxy : x.1 = y.1) : blowupGraph G a ≃g blowupGraph G a where
  toEquiv := Equiv.swap x y
  map_rel_iff' {p q} := by
    have hfst : ∀ z : Σ v : V, Fin (a v), (Equiv.swap x y z).1 = z.1 := fun z ↦ by
      rw [Equiv.swap_apply_def]; split_ifs <;> simp_all
    change G.Adj (Equiv.swap x y p).1 (Equiv.swap x y q).1 ↔ G.Adj p.1 q.1; rw [hfst p, hfst q]

private def conjMatch {W : Type*} {H : SimpleGraph W} (φ : H ≃g H) (m : W → Option W) :
    W → Option W := fun w ↦ (m (φ.symm w)).map φ

private lemma isMatchOn_conjMatch {W : Type*} [Fintype W] {H : SimpleGraph W} (φ : H ≃g H)
    {m : W → Option W} (hm : H.IsMatchOn Finset.univ m) :
    H.IsMatchOn Finset.univ (conjMatch φ m) := by
  rw [isMatchOn_def] at hm ⊢; refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
  · obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp huv
    refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
    simpa only [φ.apply_symm_apply] using φ.map_adj_iff.mpr (hm.1 (φ.symm u) v' hv').2.2
  · obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp huv
    change (m (φ.symm (φ v'))).map φ = some u
    rw [φ.symm_apply_apply, hm.2 (φ.symm u) v' hv', Option.map_some, φ.apply_symm_apply]

private lemma matchedOn_conjMatch {W : Type*} [Fintype W] {H : SimpleGraph W} (φ : H ≃g H)
    (m : W → Option W) :
    matchedOn (Finset.univ : Finset W) (conjMatch φ m) = matchedOn (Finset.univ : Finset W) m := by
  rw [matchedOn_def, matchedOn_def]
  refine Finset.card_bij (s := Finset.univ.filter fun w ↦ (conjMatch φ m w).isSome)
    (t := Finset.univ.filter fun w ↦ (m w).isSome) (fun w _ ↦ φ.symm w)
    (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [conjMatch] using (Finset.mem_filter.mp hw).2⟩)
    (fun _ _ _ _ h ↦ φ.symm.injective h)
    (fun w hw ↦ ⟨φ w, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [conjMatch] using (Finset.mem_filter.mp hw).2⟩, φ.symm_apply_apply w⟩⟩)

private lemma twin_mem_gallaiEdmondsD_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (a : V → ℕ) {x y : Σ v : V, Fin (a v)} (hxy : x.1 = y.1) :
    x ∈ (blowupGraph G a).gallaiEdmondsD Finset.univ ↔
      y ∈ (blowupGraph G a).gallaiEdmondsD Finset.univ := by
  classical
  suffices h : ∀ u v : Σ v : V, Fin (a v), u.1 = v.1 →
      u ∈ (blowupGraph G a).gallaiEdmondsD Finset.univ →
      v ∈ (blowupGraph G a).gallaiEdmondsD Finset.univ from ⟨h x y hxy, h y x hxy.symm⟩
  intro u v huv huD; rw [mem_gallaiEdmondsD] at huD ⊢
  obtain ⟨_, m, hm, hmmax, hmu⟩ := huD; let φ := swapTwin G a huv
  refine ⟨Finset.mem_univ v, conjMatch φ m, isMatchOn_conjMatch φ hm,
    (matchedOn_conjMatch φ m).trans hmmax, ?_⟩
  have hsymm : φ.symm v = u := by simp [φ, swapTwin]
  simp [conjMatch, hsymm, hmu]

private lemma twin_mem_gallaiEdmondsA_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (a : V → ℕ) {x y : Σ v : V, Fin (a v)} (hxy : x.1 = y.1) :
    x ∈ (blowupGraph G a).gallaiEdmondsA Finset.univ ↔
      y ∈ (blowupGraph G a).gallaiEdmondsA Finset.univ := by
  classical
  simp only [mem_gallaiEdmondsA, twin_mem_gallaiEdmondsD_iff G a hxy]
  refine and_congr (by simp) (and_congr_right fun _ ↦ exists_congr fun u ↦
    and_congr_right fun _ ↦ ?_)
  change G.Adj u.1 x.1 ↔ G.Adj u.1 y.1; rw [hxy]

private lemma step_adj_of_walk {W : Type*} {H : SimpleGraph W} {u : W} (p : H.Walk u u)
    (hp_len : 0 < p.length) {a b : Fin p.length} (hba : (b - a).val = 1) :
    H.Adj (p.getVert a.val) (p.getVert b.val) := by
  have : NeZero p.length := ⟨by omega⟩; rcases Nat.lt_or_ge a.val b.val with hab | hab
  · have hsub := Fin.coe_sub_iff_le.mpr hab.le
    rw [show b.val = a.val + 1 by omega]; exact p.adj_getVert_succ (by omega)
  · have hne : a.val ≠ b.val := fun heq ↦ by
      have hab_eq : a = b := Fin.ext heq; rw [hab_eq, sub_self, Fin.val_zero] at hba; omega
    have hsub := Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (lt_of_le_of_ne hab hne.symm))
    rw [show a.val = p.length - 1 by omega, show b.val = 0 by omega, Walk.getVert_zero]
    exact p.adj_penultimate (Walk.not_nil_iff_lt_length.mpr hp_len)

private lemma exists_induced_odd_cycle_of_not_isBipartite {V : Type*} {G : SimpleGraph V}
    {a : V → ℕ} {C : Finset (Σ v : V, Fin (a v))}
    (hnb : ¬ ((blowupGraph G a).induce (C : Set (Σ v : V, Fin (a v)))).IsBipartite) :
    ∃ k : ℕ, 3 ≤ k ∧ Odd k ∧ ∃ γ : cycleGraph k ↪g G,
      Set.range γ ⊆ Sigma.fst '' (C : Set (Σ v : V, Fin (a v))) := by
  let HC := (blowupGraph G a).induce (C : Set (Σ v : V, Fin (a v)))
  let P : ℕ → Prop := fun n ↦ ∃ (u : (C : Set (Σ v : V, Fin (a v)))) (p : HC.Walk u u),
    p.IsCycle ∧ Odd p.length ∧ p.length = n
  have hex : ∃ n, P n := by
    by_contra hno; rw [isBipartite_iff_not_exists_odd_isCycle] at hnb
    push Not at hnb; obtain ⟨u, p, hp, hodd⟩ := hnb; exact hno ⟨p.length, u, p, hp, hodd, rfl⟩
  classical
  let k := Nat.find hex; obtain ⟨u, p, hp_cyc, hp_odd, hp_len⟩ := Nat.find_spec hex
  have hk_eq : k = p.length := hp_len.symm
  have hk3 : 3 ≤ k := hk_eq ▸ hp_cyc.three_le_length; have hkodd : Odd k := hk_eq ▸ hp_odd
  let γ₀ : Fin k → V := fun i ↦ (p.getVert i.val).val.1
  have hadj : ∀ i j : Fin k, G.Adj (γ₀ i) (γ₀ j) ↔ (cycleGraph k).Adj i j := fun i j ↦ by
    change HC.Adj (p.getVert i.val) (p.getVert j.val) ↔ (cycleGraph k).Adj i j; constructor
    · intro hHC; by_contra hncyc
      have hij_ne : i ≠ j := fun heq ↦ HC.loopless.irrefl _ (heq ▸ hHC)
      wlog hij_lt : i.val < j.val generalizing i j
      · exact this j i hHC.symm (fun h ↦ hncyc h.symm) hij_ne.symm
          (lt_of_le_of_ne (not_lt.mp hij_lt) (Fin.val_ne_iff.mpr hij_ne.symm))
      have hij2 : i.val + 2 ≤ j.val := by_contra fun hlt2 ↦ hncyc (cycleGraph_adj'.mpr
        (Or.inr (by rw [Fin.coe_sub_iff_le.mpr hij_lt.le]; omega)))
      have hji_le : j.val - i.val ≤ k - 2 := by_contra fun hgt ↦ hncyc (cycleGraph_adj'.mpr
        (Or.inl (by rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hij_lt)]; omega)))
      let q₁ := p.take i.val; let q₃ := p.drop j.val
      let q₂ : HC.Walk (p.getVert i.val) (p.getVert j.val) :=
        ((p.drop i.val).take (j.val - i.val)).copy rfl
          (by rw [Walk.drop_getVert, Nat.add_sub_cancel' hij_lt.le])
      have hq₁ : q₁.length = i.val := by
        rw [Walk.take_length, ← hk_eq]; exact min_eq_left (by omega)
      have hq₂ : q₂.length = j.val - i.val := by
        rw [Walk.length_copy, Walk.take_length, Walk.drop_length, ← hk_eq]
        exact min_eq_left (by omega)
      have hq₃ : q₃.length = k - j.val := by rw [Walk.drop_length, ← hk_eq]
      have hw1 : (q₂.concat hHC.symm).length = (j.val - i.val) + 1 := by
        rw [Walk.length_concat, hq₂]
      have hw2 : (q₁.append (Walk.cons hHC q₃)).length = i.val + 1 + (k - j.val) := by
        rw [Walk.length_append, Walk.length_cons, hq₁, hq₃]; omega
      have hcontra : ∀ {v : (C : Set (Σ v : V, Fin (a v)))} (w : HC.Walk v v),
          Odd w.length → w.length < k → False := fun w hw hlt ↦ by
        obtain ⟨v', c', hc', hcodd', hcle', _⟩ := Walk.exists_isCycle_odd_length_le hw
        exact Nat.find_min hex (hcle'.trans_lt hlt) ⟨v', c', hc', hcodd', rfl⟩
      by_cases hodd1 : Odd (q₂.concat hHC.symm).length
      · exact hcontra _ hodd1 (by omega)
      · obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp hodd1
        obtain ⟨s, hs⟩ := show Odd ((q₂.concat hHC.symm).length +
          (q₁.append (Walk.cons hHC q₃)).length) by
          rw [show (q₂.concat hHC.symm).length + (q₁.append (Walk.cons hHC q₃)).length = k + 2
            by omega]
          exact hkodd.add_even (by decide)
        exact hcontra (q₁.append (Walk.cons hHC q₃)) ⟨s - r, by omega⟩ (by omega)
    · intro hcyc; rw [cycleGraph_adj'] at hcyc
      have hpos : 0 < p.length := hk_eq ▸ (by omega)
      let a' : Fin p.length := ⟨i.val, hk_eq ▸ i.isLt⟩
      let b' : Fin p.length := ⟨j.val, hk_eq ▸ j.isLt⟩; rcases hcyc with hij | hji
      · refine (step_adj_of_walk p hpos (a := b') (b := a') ?_).symm
        rw [Fin.val_sub]; change (p.length - j.val + i.val) % p.length = 1; rw [← hk_eq]; exact hij
      · refine step_adj_of_walk p hpos (a := a') (b := b') ?_
        rw [Fin.val_sub]; change (p.length - i.val + j.val) % p.length = 1; rw [← hk_eq]; exact hji
  refine ⟨k, hk3, hkodd, ⟨⟨γ₀, fun i j hij ↦ cycleGraph_twin_free hk3 hkodd i j fun m ↦ by
    rw [← hadj i m, ← hadj j m, hij]⟩, hadj _ _⟩, ?_⟩
  rintro x ⟨i, rfl⟩; exact ⟨(p.getVert i.val).val, (p.getVert i.val).property, rfl⟩

private lemma at_most_one_nonbipartite_comp {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hno : ¬ G.HasHochsterConfig) (a : V → ℕ)
    {C₁ C₂ : Finset (Σ v : V, Fin (a v))}
    (hC₁ : C₁ ∈ (blowupGraph G a).gallaiEdmondsComps Finset.univ)
    (hC₂ : C₂ ∈ (blowupGraph G a).gallaiEdmondsComps Finset.univ)
    (hnb₁ : ¬ ((blowupGraph G a).induce (C₁ : Set (Σ v : V, Fin (a v)))).IsBipartite)
    (hnb₂ : ¬ ((blowupGraph G a).induce (C₂ : Set (Σ v : V, Fin (a v)))).IsBipartite) :
    C₁ = C₂ := by
  classical
  by_contra hne; let H := blowupGraph G a
  obtain ⟨hCbasic, hCclosed, hCdisj, _⟩ := H.gallaiEdmondsComps_props Finset.univ
  obtain ⟨k₁, hk₁_3, hk₁_odd, γ₁, hsub₁⟩ := exists_induced_odd_cycle_of_not_isBipartite hnb₁
  obtain ⟨k₂, hk₂_3, hk₂_odd, γ₂, hsub₂⟩ := exists_induced_odd_cycle_of_not_isBipartite hnb₂
  apply hno; refine ⟨⟨k₁, k₂, hk₁_3, hk₂_3, hk₁_odd, hk₂_odd, γ₁, γ₂, fun i j hadj ↦ ?_⟩⟩
  obtain ⟨x, hxC₁, hxi⟩ := hsub₁ ⟨i, rfl⟩; obtain ⟨y, hyC₂, hyj⟩ := hsub₂ ⟨j, rfl⟩
  exact Finset.disjoint_left.mp (hCdisj hC₁ hC₂ hne)
    (hCclosed C₁ hC₁ x hxC₁ y ((hCbasic C₂ hC₂).2.1 hyC₂)
      (show H.Adj x y by change G.Adj x.1 y.1; rw [hxi, hyj]; exact hadj)) hyC₂

private lemma fin2_eq_of_ne_of_ne {a b c : Fin 2} (hac : a ≠ c) (hbc : b ≠ c) : a = b := by
  revert a b c hac hbc; decide

private noncomputable def bipColor {W : Type*} {H : SimpleGraph W} (C : Finset W) : W → Fin 2 := by
  classical
  exact if h : (H.induce (C : Set W)).IsBipartite then
    let col := Classical.choice h; fun x ↦ if hx : x ∈ C then col ⟨x, hx⟩ else 0
  else fun _ ↦ 0

private lemma bipColor_adj_ne {W : Type*} {H : SimpleGraph W} {C : Finset W}
    (hbip : (H.induce (C : Set W)).IsBipartite) {x y : W} (hx : x ∈ C) (hy : y ∈ C)
    (hadj : H.Adj x y) : bipColor (H := H) C x ≠ bipColor (H := H) C y := by
  classical
  simp only [bipColor, dite_eq_left hbip, dite_eq_left hx, dite_eq_left hy]
  exact (Classical.choice hbip).valid (show (H.induce (C : Set W)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hadj)

private lemma bipColor_twin_eq {V : Type*} {G : SimpleGraph V} {a : V → ℕ}
    {C : Finset (Σ v : V, Fin (a v))}
    (hconn : ((blowupGraph G a).induce (C : Set (Σ v : V, Fin (a v)))).Connected)
    (hbip : ((blowupGraph G a).induce (C : Set (Σ v : V, Fin (a v)))).IsBipartite)
    {x y : Σ v : V, Fin (a v)} (hx : x ∈ C) (hy : y ∈ C) (hxy : x.1 = y.1) :
    bipColor (H := blowupGraph G a) C x = bipColor (H := blowupGraph G a) C y := by
  classical
  by_cases hxeq : x = y
  · subst hxeq; rfl
  · obtain ⟨p⟩ := hconn ⟨x, hx⟩ ⟨y, hy⟩
    generalize hy' : (⟨y, hy⟩ : (C : Set (Σ v : V, Fin (a v)))) = y' at p
    cases p with
    | nil => exact False.elim (hxeq (Subtype.ext_iff.mp hy').symm)
    | @cons _ z _ hxz _ =>
      exact fin2_eq_of_ne_of_ne (bipColor_adj_ne hbip hx z.property hxz)
        (bipColor_adj_ne hbip hy z.property
          (show (blowupGraph G a).Adj y z.val by change G.Adj y.1 z.val.1; rw [← hxy]; exact hxz))

private noncomputable def bipSmallPart {W : Type*} (H : SimpleGraph W) (C : Finset W) : Finset W :=
  let B₀ := C.filter fun x ↦ bipColor (H := H) C x = 0
  let B₁ := C.filter fun x ↦ bipColor (H := H) C x = 1
  if B₁.card < B₀.card then B₁ else B₀

private lemma bipSmallPart_props {W : Type*} (H : SimpleGraph W)
    {C : Finset W} (hodd : Odd C.card) (hbip : (H.induce (C : Set W)).IsBipartite) :
    bipSmallPart H C ⊆ C ∧ 2 * (bipSmallPart H C).card + 1 ≤ C.card ∧
      ∀ x y : W, x ∈ C → y ∈ C → H.Adj x y → x ∈ bipSmallPart H C ∨ y ∈ bipSmallPart H C := by
  classical
  have hfin2 : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
  let B₀ := C.filter fun x ↦ bipColor (H := H) C x = 0
  let B₁ := C.filter fun x ↦ bipColor (H := H) C x = 1
  have hdisj : Disjoint B₀ B₁ := Finset.disjoint_left.mpr fun x hx₀ hx₁ ↦
    absurd ((Finset.mem_filter.mp hx₀).2.symm.trans (Finset.mem_filter.mp hx₁).2) (by decide)
  have hun : B₀ ∪ B₁ = C := by
    ext x; simp only [Finset.mem_union, B₀, B₁, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
    rcases hfin2 (bipColor (H := H) C x) with hc | hc
    · exact Or.inl ⟨hx, hc⟩
    · exact Or.inr ⟨hx, hc⟩
  have hcard : B₀.card + B₁.card = C.card := by rw [← Finset.card_union_of_disjoint hdisj, hun]
  have hne : B₀.card ≠ B₁.card := fun heq ↦ (Nat.not_even_iff_odd.mpr hodd) ⟨B₀.card, by omega⟩
  have hsub : bipSmallPart H C ⊆ C := by
    change (if B₁.card < B₀.card then B₁ else B₀) ⊆ C; split_ifs <;> exact Finset.filter_subset _ C
  have hsmall_card : 2 * (bipSmallPart H C).card + 1 ≤ C.card := by
    change 2 * (if B₁.card < B₀.card then B₁ else B₀).card + 1 ≤ C.card; split_ifs <;> omega
  refine ⟨hsub, hsmall_card, fun x y hx hy hadj ↦ ?_⟩
  have hcol_ne := bipColor_adj_ne hbip hx hy hadj
  change x ∈ (if B₁.card < B₀.card then B₁ else B₀) ∨ y ∈ (if B₁.card < B₀.card then B₁ else B₀)
  rcases hfin2 (bipColor (H := H) C x) with hcx | hcx <;>
    rcases hfin2 (bipColor (H := H) C y) with hcy | hcy
  · exact False.elim (hcol_ne (hcx.trans hcy.symm))
  · split_ifs <;> [exact Or.inr (Finset.mem_filter.mpr ⟨hy, hcy⟩);
      exact Or.inl (Finset.mem_filter.mpr ⟨hx, hcx⟩)]
  · split_ifs <;> [exact Or.inl (Finset.mem_filter.mpr ⟨hx, hcx⟩);
      exact Or.inr (Finset.mem_filter.mpr ⟨hy, hcy⟩)]
  · exact False.elim (hcol_ne (hcx.trans hcy.symm))

private noncomputable def blowupWeightW {V : Type*} [Fintype V]
    (G : SimpleGraph V) (a : V → ℕ) (x : Σ v : V, Fin (a v)) : ℕ := by
  classical
  let H := blowupGraph G a; exact if x ∈ H.gallaiEdmondsA Finset.univ then 2
    else if x ∉ H.gallaiEdmondsD Finset.univ then 1
    else
      let C := ((H.gallaiEdmondsComps Finset.univ).filter fun K ↦ x ∈ K).biUnion id
      if (H.induce (C : Set (Σ v : V, Fin (a v)))).IsBipartite then
        if x ∈ bipSmallPart H C then 2 else 0
      else 1

private lemma comp_filter_biUnion_eq {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    {C : Finset W} (hC : C ∈ H.gallaiEdmondsComps Finset.univ) {x : W} (hx : x ∈ C) :
    ((H.gallaiEdmondsComps Finset.univ).filter fun K ↦ x ∈ K).biUnion id = C := by
  obtain ⟨_, _, hCdisj, _⟩ := H.gallaiEdmondsComps_props Finset.univ
  have hfilt : (H.gallaiEdmondsComps Finset.univ).filter (fun K ↦ x ∈ K) = {C} := by
    ext K; simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hK, hxK⟩ ↦ by_contra fun hne ↦
      Finset.disjoint_left.mp (hCdisj hK hC hne) hxK hx, fun h ↦ h ▸ ⟨hC, hx⟩⟩
  rw [hfilt]; simp

private lemma blowupWeightW_of_mem_A {V : Type*} [Fintype V]
    {G : SimpleGraph V} {a : V → ℕ} {x : Σ v : V, Fin (a v)}
    (hxA : x ∈ (blowupGraph G a).gallaiEdmondsA Finset.univ) : blowupWeightW G a x = 2 := by
  classical
  change (if x ∈ (blowupGraph G a).gallaiEdmondsA Finset.univ then 2 else _) = 2
  rw [ite_eq_left hxA]

private lemma blowupWeightW_of_notMem_DA {V : Type*} [Fintype V]
    {G : SimpleGraph V} {a : V → ℕ} {x : Σ v : V, Fin (a v)}
    (hxA : x ∉ (blowupGraph G a).gallaiEdmondsA Finset.univ)
    (hxD : x ∉ (blowupGraph G a).gallaiEdmondsD Finset.univ) : blowupWeightW G a x = 1 := by
  classical
  change (if x ∈ (blowupGraph G a).gallaiEdmondsA Finset.univ then 2
    else if x ∉ (blowupGraph G a).gallaiEdmondsD Finset.univ then 1 else _) = 1
  rw [ite_eq_right hxA, ite_eq_left hxD]

private lemma blowupWeightW_of_mem_comp_bip {V : Type*} [Fintype V]
    {G : SimpleGraph V} {a : V → ℕ} {x : Σ v : V, Fin (a v)}
    {C : Finset (Σ v : V, Fin (a v))}
    [Decidable (x ∈ bipSmallPart (blowupGraph G a) C)]
    (hC : C ∈ (blowupGraph G a).gallaiEdmondsComps Finset.univ) (hxC : x ∈ C)
    (hbip : ((blowupGraph G a).induce (C : Set (Σ v : V, Fin (a v)))).IsBipartite) :
    blowupWeightW G a x = if x ∈ bipSmallPart (blowupGraph G a) C then 2 else 0 := by
  classical
  let H := blowupGraph G a; obtain ⟨hCbasic, _, _, _⟩ := H.gallaiEdmondsComps_props Finset.univ
  have hxD := (hCbasic C hC).2.1 hxC
  have hxA := Finset.disjoint_left.mp (H.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ) hxD
  change (if x ∈ H.gallaiEdmondsA Finset.univ then 2
    else if x ∉ H.gallaiEdmondsD Finset.univ then 1 else _) = _
  rw [ite_eq_right hxA, ite_eq_right (not_not.mpr hxD), comp_filter_biUnion_eq H hC hxC,
    ite_eq_left hbip]
  by_cases hsm : x ∈ bipSmallPart H C
  · rw [ite_eq_left hsm, ite_eq_left hsm]
  · rw [ite_eq_right hsm, ite_eq_right hsm]

private lemma blowupWeightW_of_mem_comp_not_bip {V : Type*} [Fintype V]
    {G : SimpleGraph V} {a : V → ℕ} {x : Σ v : V, Fin (a v)}
    {C : Finset (Σ v : V, Fin (a v))}
    (hC : C ∈ (blowupGraph G a).gallaiEdmondsComps Finset.univ) (hxC : x ∈ C)
    (hnb : ¬ ((blowupGraph G a).induce (C : Set (Σ v : V, Fin (a v)))).IsBipartite) :
    blowupWeightW G a x = 1 := by
  classical
  let H := blowupGraph G a; obtain ⟨hCbasic, _, _, _⟩ := H.gallaiEdmondsComps_props Finset.univ
  have hxD := (hCbasic C hC).2.1 hxC
  have hxA := Finset.disjoint_left.mp (H.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ) hxD
  change (if x ∈ H.gallaiEdmondsA Finset.univ then 2
    else if x ∉ H.gallaiEdmondsD Finset.univ then 1 else _) = 1
  rw [ite_eq_right hxA, ite_eq_right (not_not.mpr hxD), comp_filter_biUnion_eq H hC hxC,
    ite_eq_right hnb]

private lemma singleton_comp_of_twin_ne {V : Type*} [Fintype V]
    {G : SimpleGraph V} {a : V → ℕ} {Cx Cy : Finset (Σ v : V, Fin (a v))}
    (hCx : Cx ∈ (blowupGraph G a).gallaiEdmondsComps Finset.univ)
    (hCy : Cy ∈ (blowupGraph G a).gallaiEdmondsComps Finset.univ)
    {x y : Σ v : V, Fin (a v)} (hxCx : x ∈ Cx) (hyCy : y ∈ Cy)
    (hxy : x.1 = y.1) (hCne : Cx ≠ Cy) : Cx = {x} := by
  classical
  let H := blowupGraph G a
  obtain ⟨hCbasic, hCclosed, _, _⟩ := H.gallaiEdmondsComps_props Finset.univ
  by_contra hnsing; obtain ⟨z, hzCx, hzx⟩ : ∃ z ∈ Cx, z ≠ x := by
    by_contra hno; push Not at hno
    exact hnsing (Finset.eq_singleton_iff_unique_mem.mpr ⟨hxCx, hno⟩)
  obtain ⟨p⟩ := (hCbasic Cx hCx).2.2 ⟨x, hxCx⟩ ⟨z, hzCx⟩
  cases p with
  | nil => exact hzx rfl
  | @cons _ w _ hxw _ =>
    have hyCx : y ∈ Cx := hCclosed Cx hCx w.val w.property y ((hCbasic Cy hCy).2.1 hyCy)
      (show H.Adj w.val y by change G.Adj w.val.1 y.1; rw [← hxy]; exact hxw.symm)
    exact hCne ((comp_filter_biUnion_eq H hCx hyCx).symm.trans (comp_filter_biUnion_eq H hCy hyCy))

private lemma blowupWeightW_twin_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) (a : V → ℕ) {x y : Σ v : V, Fin (a v)} (hxy : x.1 = y.1) :
    blowupWeightW G a x = blowupWeightW G a y := by
  classical
  let H := blowupGraph G a
  let D := H.gallaiEdmondsD Finset.univ; let A := H.gallaiEdmondsA Finset.univ
  have hA := twin_mem_gallaiEdmondsA_iff G a hxy; have hD := twin_mem_gallaiEdmondsD_iff G a hxy
  by_cases hxA : x ∈ A
  · rw [blowupWeightW_of_mem_A hxA, blowupWeightW_of_mem_A (hA.mp hxA)]
  · have hyA : y ∉ A := mt hA.mpr hxA
    by_cases hxD : x ∈ D
    · obtain ⟨hCbasic, _, _, hCun⟩ := H.gallaiEdmondsComps_props Finset.univ
      obtain ⟨Cx, hCx, hxCx⟩ := Finset.mem_biUnion.mp (by rw [hCun]; exact hxD)
      obtain ⟨Cy, hCy, hyCy⟩ := Finset.mem_biUnion.mp (by rw [hCun]; exact hD.mp hxD)
      change x ∈ Cx at hxCx; change y ∈ Cy at hyCy; by_cases hCeq : Cx = Cy
      · subst hCeq
        by_cases hbip : (H.induce (Cx : Set (Σ v : V, Fin (a v)))).IsBipartite
        · rw [blowupWeightW_of_mem_comp_bip hCx hxCx hbip,
            blowupWeightW_of_mem_comp_bip hCx hyCy hbip]
          have hcol := bipColor_twin_eq (hCbasic Cx hCx).2.2 hbip hxCx hyCy hxy
          have hsmall : x ∈ bipSmallPart H Cx ↔ y ∈ bipSmallPart H Cx := by
            simp only [bipSmallPart]; split_ifs <;> simp [hxCx, hyCy, hcol]
          by_cases hx : x ∈ bipSmallPart H Cx
          · rw [ite_eq_left hx, ite_eq_left (hsmall.mp hx)]
          · rw [ite_eq_right hx, ite_eq_right (mt hsmall.mpr hx)]
        · rw [blowupWeightW_of_mem_comp_not_bip hCx hxCx hbip,
            blowupWeightW_of_mem_comp_not_bip hCx hyCy hbip]
      · have hsing : ∀ {C : Finset (Σ v : V, Fin (a v))} {z : Σ v : V, Fin (a v)},
            C ∈ H.gallaiEdmondsComps Finset.univ → z ∈ C → C = {z} →
            blowupWeightW G a z = 0 := fun {C} {z} hC hzC hC_sing ↦ by
          subst hC_sing; have : Subsingleton (({z} : Finset (Σ v : V, Fin (a v))) :
              Set (Σ v : V, Fin (a v))) := ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ Subtype.ext (by
              simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
              exact hu.trans hv.symm)⟩
          have hbip : (H.induce (({z} : Finset (Σ v : V, Fin (a v))) :
              Set (Σ v : V, Fin (a v)))).IsBipartite :=
            (IsAcyclic.of_subsingleton (G := H.induce (({z} : Finset (Σ v : V, Fin (a v))) :
              Set (Σ v : V, Fin (a v))))).isBipartite
          have hodd1 : Odd (({z} : Finset (Σ v : V, Fin (a v))).card) := by
            rw [Finset.card_singleton]; exact odd_one
          have hnot : z ∉ bipSmallPart H {z} := fun hsm ↦ by
            have h1 : 1 ≤ (bipSmallPart H {z}).card := Finset.card_pos.mpr ⟨z, hsm⟩
            have h2 := (bipSmallPart_props H hodd1 hbip).2.1
            rw [Finset.card_singleton] at h2; omega
          rw [blowupWeightW_of_mem_comp_bip hC hzC hbip, ite_eq_right hnot]
        rw [hsing hCx hxCx (singleton_comp_of_twin_ne hCx hCy hxCx hyCy hxy hCeq),
          hsing hCy hyCy (singleton_comp_of_twin_ne hCy hCx hyCy hxCx hxy.symm (Ne.symm hCeq))]
    · rw [blowupWeightW_of_notMem_DA hxA hxD, blowupWeightW_of_notMem_DA hyA (mt hD.mpr hxD)]

private lemma blowupWeightW_le_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) (a : V → ℕ) (x : Σ v : V, Fin (a v)) : blowupWeightW G a x ≤ 2 := by
  classical
  dsimp only [blowupWeightW]; split_ifs <;> omega

private lemma two_le_blowupWeightW_add_of_adj {V : Type*} [Fintype V]
    (G : SimpleGraph V) (a : V → ℕ) {x y : Σ v : V, Fin (a v)}
    (hadj : (blowupGraph G a).Adj x y) : 2 ≤ blowupWeightW G a x + blowupWeightW G a y := by
  classical
  let H := blowupGraph G a
  let D := H.gallaiEdmondsD Finset.univ; let A := H.gallaiEdmondsA Finset.univ
  by_cases hxA : x ∈ A
  · rw [blowupWeightW_of_mem_A hxA]; omega
  · by_cases hyA : y ∈ A
    · rw [blowupWeightW_of_mem_A hyA]; omega
    · by_cases hxD : x ∈ D
      · have hyD : y ∈ D := by_contra fun hyNotD ↦
          hyA (mem_gallaiEdmondsA.mpr ⟨Finset.mem_univ y, hyNotD, x, hxD, hadj⟩)
        obtain ⟨_, hCclosed, _, hCun⟩ := H.gallaiEdmondsComps_props Finset.univ
        obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp (by rw [hCun]; exact hxD)
        change x ∈ C at hxC; have hyC := hCclosed C hC x hxC y hyD hadj
        by_cases hbip : (H.induce (C : Set (Σ v : V, Fin (a v)))).IsBipartite
        · rw [blowupWeightW_of_mem_comp_bip hC hxC hbip,
            blowupWeightW_of_mem_comp_bip hC hyC hbip]
          obtain ⟨hodd, _⟩ := H.gallai_edmonds_structure Finset.univ
          rcases (bipSmallPart_props H (hodd C hC) hbip).2.2 x y hxC hyC hadj with h | h
          · rw [ite_eq_left h]; omega
          · rw [ite_eq_left h]; omega
        · rw [blowupWeightW_of_mem_comp_not_bip hC hxC hbip,
            blowupWeightW_of_mem_comp_not_bip hC hyC hbip]
      · have hyD : y ∉ D := fun hyD ↦
          hxA (mem_gallaiEdmondsA.mpr ⟨Finset.mem_univ x, hxD, y, hyD, hadj.symm⟩)
        rw [blowupWeightW_of_notMem_DA hxA hxD, blowupWeightW_of_notMem_DA hyA hyD]

private lemma sum_blowupWeightW_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hno : ¬ G.HasHochsterConfig) (a : V → ℕ) :
    ∑ x : Σ v : V, Fin (a v), blowupWeightW G a x ≤
      (blowupGraph G a).maxMatchedOn Finset.univ + 1 := by
  classical
  let H := blowupGraph G a
  let D := H.gallaiEdmondsD Finset.univ; let A := H.gallaiEdmondsA Finset.univ
  let Comps := H.gallaiEdmondsComps Finset.univ
  have hH_max : H.maxMatchedOn Finset.univ = (blowupGraph G a).maxMatchedOn Finset.univ := rfl
  let R : Finset (Σ v : V, Fin (a v)) := Finset.univ \ (D ∪ A)
  obtain ⟨hodd, hstruc⟩ := H.gallai_edmonds_structure Finset.univ
  obtain ⟨hCbasic, _, hCdisj, hCun⟩ := H.gallaiEdmondsComps_props Finset.univ
  have hdisj_DA := H.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ
  have hdisj_DA_R : Disjoint (D ∪ A) R := disjoint_sdiff_self_right
  have hun_all : (D ∪ A) ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hsum_split : ∑ x : Σ v : V, Fin (a v), blowupWeightW G a x =
      (∑ x ∈ D, blowupWeightW G a x) + (∑ x ∈ A, blowupWeightW G a x) +
        ∑ x ∈ R, blowupWeightW G a x := by
    rw [← Finset.sum_union hdisj_DA, ← Finset.sum_union hdisj_DA_R, hun_all]
  have hsum_A : ∑ x ∈ A, blowupWeightW G a x = 2 * A.card := by
    rw [Finset.sum_congr rfl fun x hx ↦ blowupWeightW_of_mem_A hx, Finset.sum_const,
      smul_eq_mul, mul_comm]
  have hsum_R : ∑ x ∈ R, blowupWeightW G a x = R.card := by
    rw [Finset.sum_congr rfl fun x hx ↦ blowupWeightW_of_notMem_DA
        (fun h ↦ (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right D h))
        (fun h ↦ (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left A h)),
      Finset.sum_const, smul_eq_mul, mul_one]
  have hcomp_sum : ∀ C ∈ Comps, (∑ x ∈ C, blowupWeightW G a x) + 1 ≤
      C.card + if (H.induce (C : Set (Σ v : V, Fin (a v)))).IsBipartite then 0 else 1 := by
    intro C hC; by_cases hbip : (H.induce (C : Set (Σ v : V, Fin (a v)))).IsBipartite
    · rw [ite_eq_left hbip, add_zero]
      obtain ⟨hsub, hsmall_le, _⟩ := bipSmallPart_props H (hodd C hC) hbip
      rw [Finset.sum_congr rfl fun x hx ↦ blowupWeightW_of_mem_comp_bip hC hx hbip,
        ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
        Finset.sum_const, smul_eq_mul, mul_comm]; exact hsmall_le
    · rw [ite_eq_right hbip, Finset.sum_congr rfl fun x hx ↦
        blowupWeightW_of_mem_comp_not_bip hC hx hbip, Finset.sum_const, smul_eq_mul, mul_one]
  let nbComps : Finset (Finset (Σ v : V, Fin (a v))) :=
    Comps.filter fun C ↦ ¬ (H.induce (C : Set (Σ v : V, Fin (a v)))).IsBipartite
  have hnb_le1 : nbComps.card ≤ 1 := Finset.card_le_one.mpr fun C₁ h₁ C₂ h₂ ↦
    at_most_one_nonbipartite_comp hno a (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1
      (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  have hD_sum : ∑ x ∈ D, blowupWeightW G a x = ∑ C ∈ Comps, ∑ x ∈ C, blowupWeightW G a x := by
    rw [show D = Comps.biUnion id from hCun.symm]; exact Finset.sum_biUnion hCdisj
  have hD_card : D.card = ∑ C ∈ Comps, C.card := by
    rw [show D = Comps.biUnion id from hCun.symm]; exact Finset.card_biUnion hCdisj
  have hD_bound : (∑ x ∈ D, blowupWeightW G a x) + Comps.card ≤ D.card + 1 := by
    rw [hD_sum, hD_card]; have hsum_le := Finset.sum_le_sum hcomp_sum
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_le
    have h1_sum : (∑ _ ∈ Comps, 1) = Comps.card := by simp
    have hnb_sum : (∑ C ∈ Comps,
        if (H.induce (C : Set (Σ v : V, Fin (a v)))).IsBipartite then 0 else 1) =
        nbComps.card := by
      have hcongr : ∀ C ∈ Comps,
          (if (H.induce (C : Set (Σ v : V, Fin (a v)))).IsBipartite then 0 else 1) =
            if C ∈ nbComps then 1 else 0 := fun C hC ↦ by
        by_cases h : (H.induce (C : Set (Σ v : V, Fin (a v)))).IsBipartite <;> simp [nbComps, hC, h]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]; rfl
    omega
  have hcard_all : D.card + A.card + R.card = (Finset.univ : Finset (Σ v : V, Fin (a v))).card := by
    rw [← Finset.card_union_of_disjoint hdisj_DA,
      ← Finset.card_union_of_disjoint hdisj_DA_R, hun_all]
  have hComps_le_D : Comps.card ≤ D.card := by
    rw [hD_card, show Comps.card = ∑ _ ∈ Comps, 1 by simp]
    exact Finset.sum_le_sum fun C hC ↦ Finset.card_pos.mpr (hCbasic C hC).1
  have hstruc' : (Finset.univ : Finset (Σ v : V, Fin (a v))).card + A.card =
      H.maxMatchedOn Finset.univ + Comps.card := hstruc
  omega

/-- Gallai–Edmonds vertex weight `w'(v) ∈ {0, 1, 2}` on `G` induced from `blowupGraph G a`. -/
noncomputable def blowupWeightV {V : Type*} [Fintype V]
    (G : SimpleGraph V) (a : V → ℕ) (v : V) : ℕ :=
  if h : 0 < a v then blowupWeightW G a ⟨v, ⟨0, h⟩⟩ else 2

private lemma blowupWeightV_eq_blowupWeightW {V : Type*} [Fintype V]
    (G : SimpleGraph V) (a : V → ℕ) (x : Σ v : V, Fin (a v)) :
    blowupWeightV G a x.1 = blowupWeightW G a x := by
  rw [blowupWeightV, dite_eq_left (Fin.pos x.2)]; exact blowupWeightW_twin_eq G a rfl

/-- For any vertex `v` with multiplicity `a v = 0`, `blowupWeightV G a v = 2`. -/
lemma blowupWeightV_of_eq_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) (a : V → ℕ) {v : V} (hv : a v = 0) : blowupWeightV G a v = 2 := by
  rw [blowupWeightV, dite_eq_right (by omega)]

/-- The Gallai–Edmonds blowup weight `blowupWeightV G a v` is at most `2`. -/
lemma blowupWeightV_le_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) (a : V → ℕ) (v : V) : blowupWeightV G a v ≤ 2 := by
  by_cases h : 0 < a v
  · rw [blowupWeightV, dite_eq_left h]; exact blowupWeightW_le_two G a _
  · rw [blowupWeightV, dite_eq_right h]

/-- Adjacent vertices in `G` have Gallai–Edmonds blowup weights summing to at least `2`. -/
lemma two_le_blowupWeightV_add_of_adj {V : Type*} [Fintype V]
    (G : SimpleGraph V) (a : V → ℕ) {u v : V} (hadj : G.Adj u v) :
    2 ≤ blowupWeightV G a u + blowupWeightV G a v := by
  by_cases hu : 0 < a u <;> by_cases hv : 0 < a v
  · simp only [blowupWeightV, dite_eq_left hu, dite_eq_left hv]
    exact two_le_blowupWeightW_add_of_adj G a (x := ⟨u, ⟨0, hu⟩⟩) (y := ⟨v, ⟨0, hv⟩⟩) hadj
  · simp only [blowupWeightV, dite_eq_right hv]; omega
  · simp only [blowupWeightV, dite_eq_right hu]; omega
  · simp only [blowupWeightV, dite_eq_right hu, dite_eq_right hv]; omega

/-- When `¬ G.HasHochsterConfig`, `∑ v, blowupWeightV G a v * a v ≤ 2ν(G(a)) + 1`. -/
lemma sum_blowupWeightV_mul_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hno : ¬ G.HasHochsterConfig) (a : V → ℕ) :
    ∑ v : V, blowupWeightV G a v * a v ≤ (blowupGraph G a).maxMatchedOn Finset.univ + 1 := by
  have hsum_eq : ∑ v : V, blowupWeightV G a v * a v =
      ∑ x : Σ v : V, Fin (a v), blowupWeightW G a x := by
    rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_congr rfl fun i _ ↦ (blowupWeightV_eq_blowupWeightW G a ⟨v, i⟩).symm,
      Finset.sum_const (blowupWeightV G a v), Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm]
  rw [hsum_eq]; exact sum_blowupWeightW_le hno a

/-- Partition of vertices of `H` into matched pairs `Mlt` (`y`) and unmatched vertices `U`. -/
lemma exists_matching_partition {W : Type*} [Fintype W] (H : SimpleGraph W) :
    ∃ (t : ℕ) (Mlt : Finset W) (y : W → W) (U : Finset W),
      H.maxMatchedOn Finset.univ = 2 * t ∧ Mlt.card = t ∧
      U.card = Fintype.card W - 2 * t ∧ (∀ x ∈ Mlt, H.Adj x (y x)) ∧
      (∀ f : W → ℕ, (∑ x ∈ Mlt, (f x + f (y x))) + ∑ u ∈ U, f u = ∑ w : W, f w) := by
  classical
  obtain ⟨m, hm, hmmax⟩ := H.exists_isMatchOn_maxMatchedOn Finset.univ
  obtain ⟨t, ht⟩ := hmmax ▸ even_matchedOn hm
  have hmax_eq : H.maxMatchedOn Finset.univ = 2 * t := by omega
  let eW := Fintype.equivFin W; let M := Finset.univ.filter fun w ↦ (m w).isSome
  let Mlt := Finset.univ.filter fun x ↦ ∃ z : W, m x = some z ∧ eW x < eW z
  let Mgt := Finset.univ.filter fun x ↦ ∃ z : W, m x = some z ∧ eW z < eW x
  let U := Finset.univ.filter fun w ↦ m w = none; let y : W → W := fun x ↦ (m x).getD x
  have hy_spec : ∀ x ∈ M, m x = some (y x) ∧ m (y x) = some x ∧ H.Adj x (y x) := fun x hx ↦ by
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hx).2
    have hy_eq : y x = z := by simp [y, hz]
    rw [hy_eq]; exact ⟨hz, hm.2 x z hz, (hm.1 x z hz).2.2⟩
  have hMlt_sub : Mlt ⊆ M := fun x hx ↦ by
    obtain ⟨z, hz, _⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by simp [hz]⟩
  have hdisj_M : Disjoint Mlt Mgt := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    obtain ⟨z1, hz1, hlt1⟩ := (Finset.mem_filter.mp hx1).2
    obtain ⟨z2, hz2, hlt2⟩ := (Finset.mem_filter.mp hx2).2
    rw [hz1] at hz2; cases hz2; exact lt_asymm hlt1 hlt2
  have hun_M : Mlt ∪ Mgt = M := by
    ext x; simp only [Finset.mem_union, Mlt, Mgt, M, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ h.elim (fun ⟨z, hz, _⟩ ↦ by simp [hz]) (fun ⟨z, hz, _⟩ ↦ by simp [hz]),
      fun hx ↦ ?_⟩
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hx
    rcases lt_or_gt_of_ne (fun heq ↦ H.ne_of_adj (hm.1 x z hz).2.2 (eW.injective heq)) with
      hlt | hgt
    · exact Or.inl ⟨z, hz, hlt⟩
    · exact Or.inr ⟨z, hz, hgt⟩
  have himg_Mgt : Mlt.image y = Mgt := by
    ext w; simp only [Finset.mem_image, Mgt, Mlt, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, ⟨z, hz, hlt⟩, rfl⟩
      have hy_eq : y x = z := by simp [y, hz]
      rw [hy_eq]; exact ⟨x, hm.2 x z hz, hlt⟩
    · rintro ⟨z, hz, hlt⟩; exact ⟨z, ⟨w, hm.2 w z hz, hlt⟩, by simp [y, hm.2 w z hz]⟩
  have hy_inj : Set.InjOn y (Mlt : Set W) := fun x1 hx1 x2 hx2 heq ↦ by
    have h1 := (hy_spec x1 (hMlt_sub hx1)).2.1; have h2 := (hy_spec x2 (hMlt_sub hx2)).2.1
    rw [heq, h2] at h1; exact Option.some.inj h1.symm
  have hM_card : M.card = 2 * t := by change matchedOn Finset.univ m = 2 * t; omega
  have hMlt_card : Mlt.card = t := by
    have hsum : Mlt.card + Mgt.card = M.card := by
      rw [← Finset.card_union_of_disjoint hdisj_M, hun_M]
    rw [← himg_Mgt, Finset.card_image_of_injOn hy_inj] at hsum; omega
  have hU_card : U.card = Fintype.card W - 2 * t := by
    have hadd := matchedOn_add_unmatchedOn (Finset.univ : Finset W) m
    change M.card + U.card = (Finset.univ : Finset W).card at hadd
    rw [Finset.card_univ] at hadd; omega
  have hdisj_MU : Disjoint M U := Finset.disjoint_left.mpr fun w hwM hwU ↦ by
    have h1 := (Finset.mem_filter.mp hwM).2
    have h2 := (Finset.mem_filter.mp hwU).2; simp [h2] at h1
  have hun_all : M ∪ U = Finset.univ := by
    ext w
    simp only [Finset.mem_union, M, U, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases m w <;> simp
  refine ⟨t, Mlt, y, U, hmax_eq, hMlt_card, hU_card,
    fun x hx ↦ (hy_spec x (hMlt_sub hx)).2.2, fun f ↦ ?_⟩
  rw [Finset.sum_add_distrib, show ∑ x ∈ Mlt, f (y x) = ∑ w ∈ Mgt, f w by
    rw [← himg_Mgt, Finset.sum_image hy_inj], ← Finset.sum_union hdisj_M, hun_M,
    ← Finset.sum_union hdisj_MU, hun_all]

end BlowupAndGallaiEdmonds

end SimpleGraph

end
