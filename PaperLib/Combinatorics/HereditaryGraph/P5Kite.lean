module

public import PaperLib.Combinatorics.HereditaryGraph.ChiBounded
public import PaperLib.Combinatorics.HereditaryGraph.Speed
public import PaperLib.Combinatorics.SimpleGraph.VertexCritical
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection

/-!
# The $(P_5, \mathrm{kite})$-Free Class, $\chi$-Binding Functions, and Tightness

This module defines the $P_4$-apex **kite graph** `SimpleGraph.kiteGraphP4`, the disjoint union
`SimpleGraph.c5PlusK1Graph` ($C_5 + K_1$), the class-level $\chi$-binding predicates
`SimpleGraph.IsChiBoundedClassWith`, `SimpleGraph.IsChiBindingFunction`, and
`SimpleGraph.IsChiBoundedClass` on `SimpleGraph.GraphClass`, the `(P_5, kite)`-free and reduced
`(2K_2, K_3 + K_1, C_5 + K_1)`-free hereditary graph classes, and the open conjecture
`SimpleGraph.P5KiteChiBoundConjecture` ($\chi(G) \le \lfloor 3\omega(G)/2 \rfloor$). It also
verifies canonical embeddings, hereditary closure, and unconditional tightness on
$\overline{n C_5}$ and $\overline{n C_5} \vee K_1$.

## Main declarations

- `SimpleGraph.kiteGraphP4`, `SimpleGraph.kiteGraphP4_adj`,
  `SimpleGraph.kiteGraphP4Embedding`, `SimpleGraph.pathGraphFourEmbeddingKiteGraphP4`,
  `SimpleGraph.diamondGraphEmbeddingKiteGraphP4`, `SimpleGraph.kiteGraphP4_free_iff`
- `SimpleGraph.c5PlusK1Graph`, `SimpleGraph.c5PlusK1Graph_def`,
  `SimpleGraph.c5PlusK1GraphEmbedding`
- `SimpleGraph.IsChiBindingFunction`, `SimpleGraph.isChiBindingFunction_def`,
  `SimpleGraph.HasChiBindingFunction`, `SimpleGraph.hasChiBindingFunction_def`,
  `SimpleGraph.p5KiteGraphClass`, `SimpleGraph.reducedP5KiteGraphClass`,
  `SimpleGraph.isHereditaryGraphClass_p5KiteGraphClass`,
  `SimpleGraph.isHereditaryGraphClass_reducedP5KiteGraphClass`,
  `SimpleGraph.isInducedSubgraphFree_twoK2_and_k3PlusP1_imp_p5Kite`
- `SimpleGraph.P5KiteChiBoundConjecture`, `SimpleGraph.p5KiteChiBoundConjecture_def`,
  `SimpleGraph.p5KiteChiBoundConjecture_iff`
- `SimpleGraph.sumCycleFive`, `SimpleGraph.complSumCycleFive`,
  `SimpleGraph.p5KiteGraphClass_complSumCycleFive`, `SimpleGraph.cliqueNum_complSumCycleFive`,
  `SimpleGraph.chromaticNumber_complSumCycleFive`,
  `SimpleGraph.p5KiteGraphClass_complSumCycleFiveJoinUnit`,
  `SimpleGraph.cliqueNum_complSumCycleFiveJoinUnit`,
  `SimpleGraph.chromaticNumber_complSumCycleFiveJoinUnit`

## References

* Shenwei Huang, Yiao Ju, T. Karthick, *Coloring ($P_5$, kite)-free graphs*, arXiv:2204.08631
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. The Kite Graph ($P_4$ with Apex) and $C_5 + K_1$ -/

section ForbiddenGraphs

variable {V : Type*} {G : SimpleGraph V}

/-- The `5`-vertex **kite** graph obtained from the `4`-vertex path `0 - 1 - 2 - 3` (`pathGraph 4`)
by adding an apex vertex `4` adjacent to `0`, `1`, and `2` (all vertices except the degree-`1`
endpoint `3`). Equivalently, a `diamond` on `{0, 1, 2, 4}` (missing edge `{0, 2}`) together
with a pendant vertex `3` attached to `2`. -/
def kiteGraphP4 : SimpleGraph (Fin 5) where
  Adj u v :=
    (u.val < 4 ∧ v.val < 4 ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
    (u = 4 ∧ v.val < 3) ∨ (v = 4 ∧ u.val < 3)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨h1, h2, h3⟩ | h | h <;> tauto⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, _, h1 | h1⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> omega⟩

/-- Decidable adjacency instance for `SimpleGraph.kiteGraphP4`. -/
instance instDecidableRelKiteGraphP4 : DecidableRel kiteGraphP4.Adj := fun u v ↦
  inferInstanceAs (Decidable
    ((u.val < 4 ∧ v.val < 4 ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
    (u = 4 ∧ v.val < 3) ∨ (v = 4 ∧ u.val < 3)))

/-- Definitional expansion of `SimpleGraph.kiteGraphP4`. -/
lemma kiteGraphP4_def :
    kiteGraphP4 =
      { Adj := fun (u v : Fin 5) ↦
          (u.val < 4 ∧ v.val < 4 ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
          (u = 4 ∧ v.val < 3) ∨ (v = 4 ∧ u.val < 3)
        symm := ⟨fun _ _ h ↦ by rcases h with ⟨h1, h2, h3⟩ | h | h <;> tauto⟩
        loopless := ⟨fun u h ↦ by
          rcases h with ⟨_, _, h1 | h1⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> omega⟩ } := rfl

/-- Adjacency characterization of `SimpleGraph.kiteGraphP4`. -/
@[simp, grind =]
theorem kiteGraphP4_adj (u v : Fin 5) :
    kiteGraphP4.Adj u v ↔
      (u.val < 4 ∧ v.val < 4 ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
      (u = 4 ∧ v.val < 3) ∨ (v = 4 ∧ u.val < 3) := Iff.rfl

/-- Canonical embedding of `pathGraph 4` into `kiteGraphP4` sending `0, 1, 2, 3 ↦ 0, 1, 2, 3`. -/
def pathGraphFourEmbeddingKiteGraphP4 : pathGraph 4 ↪g kiteGraphP4 where
  toFun i := ⟨i.val, by omega⟩
  inj' i j h := Fin.ext (Fin.mk.inj h)
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

@[simp]
theorem pathGraphFourEmbeddingKiteGraphP4_apply (i : Fin 4) :
    pathGraphFourEmbeddingKiteGraphP4 i = ⟨i.val, by omega⟩ := rfl

/-- Canonical embedding of `diamondGraph` into `kiteGraphP4` onto `{0, 1, 2, 4}`. -/
def diamondGraphEmbeddingKiteGraphP4 : diamondGraph ↪g kiteGraphP4 where
  toFun
    | 0 => 0
    | 1 => 1
    | 2 => 4
    | 3 => 2
  inj' i j := by fin_cases i <;> fin_cases j <;> decide
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

@[simp] theorem diamondGraphEmbeddingKiteGraphP4_zero :
    diamondGraphEmbeddingKiteGraphP4 0 = 0 := rfl

@[simp] theorem diamondGraphEmbeddingKiteGraphP4_one :
    diamondGraphEmbeddingKiteGraphP4 1 = 1 := rfl

@[simp] theorem diamondGraphEmbeddingKiteGraphP4_two :
    diamondGraphEmbeddingKiteGraphP4 2 = 4 := rfl

@[simp] theorem diamondGraphEmbeddingKiteGraphP4_three :
    diamondGraphEmbeddingKiteGraphP4 3 = 2 := rfl

/-- Construct an induced embedding `kiteGraphP4 ↪g G` from five vertices `v₀, v₁, v₂, v₃, v₄`
forming a `P_4` `(v₀, v₁, v₂, v₃)` together with an apex `v₄` adjacent to `v₀, v₁, v₂` and
non-adjacent to `v₃`. -/
def kiteGraphP4Embedding {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h04 : G.Adj v₀ v₄) (h14 : G.Adj v₁ v₄) (h24 : G.Adj v₂ v₄)
    (hn02 : ¬ G.Adj v₀ v₂) (hn03 : ¬ G.Adj v₀ v₃)
    (hn13 : ¬ G.Adj v₁ v₃) (hn34 : ¬ G.Adj v₃ v₄) :
    kiteGraphP4 ↪g G where
  toFun
    | 0 => v₀
    | 1 => v₁
    | 2 => v₂
    | 3 => v₃
    | 4 => v₄
  inj' := by
    have h02_ne : v₀ ≠ v₂ := fun h ↦ hn03 (h ▸ h23)
    have h03_ne : v₀ ≠ v₃ := fun h ↦ hn13 (h ▸ h01.symm)
    have h13_ne : v₁ ≠ v₃ := fun h ↦ hn03 (h ▸ h01)
    have h34_ne : v₃ ≠ v₄ := fun h ↦ hn13 (h ▸ h14)
    rintro i j heq
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd heq (by
          dsimp only
          first
          | exact h01.ne | exact h01.ne.symm | exact h12.ne | exact h12.ne.symm
          | exact h23.ne | exact h23.ne.symm | exact h04.ne | exact h04.ne.symm
          | exact h14.ne | exact h14.ne.symm | exact h24.ne | exact h24.ne.symm
          | exact h02_ne | exact h02_ne.symm | exact h03_ne | exact h03_ne.symm
          | exact h13_ne | exact h13_ne.symm | exact h34_ne | exact h34_ne.symm)
  map_rel_iff' {i j} := by
    have h10 := h01.symm; have h21 := h12.symm; have h32 := h23.symm
    have h40 := h04.symm; have h41 := h14.symm; have h42 := h24.symm
    have hn20 : ¬ G.Adj v₂ v₀ := fun h ↦ hn02 h.symm
    have hn30 : ¬ G.Adj v₃ v₀ := fun h ↦ hn03 h.symm
    have hn31 : ¬ G.Adj v₃ v₁ := fun h ↦ hn13 h.symm
    have hn43 : ¬ G.Adj v₄ v₃ := fun h ↦ hn34 h.symm
    fin_cases i <;> fin_cases j <;>
      simp [kiteGraphP4_adj, h01, h12, h23, h04, h14, h24, h10, h21, h32, h40, h41, h42,
        hn02, hn03, hn13, hn34, hn20, hn30, hn31, hn43]

@[simp]
theorem kiteGraphP4Embedding_apply_zero {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h04 : G.Adj v₀ v₄) (h14 : G.Adj v₁ v₄) (h24 : G.Adj v₂ v₄)
    (hn02 : ¬ G.Adj v₀ v₂) (hn03 : ¬ G.Adj v₀ v₃)
    (hn13 : ¬ G.Adj v₁ v₃) (hn34 : ¬ G.Adj v₃ v₄) :
    kiteGraphP4Embedding h01 h12 h23 h04 h14 h24 hn02 hn03 hn13 hn34 0 = v₀ := rfl

/-- Characterization of induced-`kiteGraphP4`-freeness in terms of five vertices forming a
`P_4` with an apex adjacent to its first three vertices. -/
theorem kiteGraphP4_free_iff :
    G.IsInducedSubgraphFree kiteGraphP4 ↔
      ¬ ∃ v₀ v₁ v₂ v₃ v₄ : V,
        G.Adj v₀ v₁ ∧ G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧ G.Adj v₀ v₄ ∧ G.Adj v₁ v₄ ∧ G.Adj v₂ v₄ ∧
        ¬ G.Adj v₀ v₂ ∧ ¬ G.Adj v₀ v₃ ∧ ¬ G.Adj v₁ v₃ ∧ ¬ G.Adj v₃ v₄ := by
  rw [isInducedSubgraphFree_iff, ← not_nonempty_iff]
  refine not_congr ⟨fun ⟨f⟩ ↦ ⟨f 0, f 1, f 2, f 3, f 4, ?_⟩, ?_⟩
  · refine ⟨f.map_rel_iff.mpr (by decide), f.map_rel_iff.mpr (by decide),
      f.map_rel_iff.mpr (by decide), f.map_rel_iff.mpr (by decide),
      f.map_rel_iff.mpr (by decide), f.map_rel_iff.mpr (by decide), ?_, ?_, ?_, ?_⟩
    · exact fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
    · exact fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
    · exact fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
    · exact fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  · rintro ⟨v₀, v₁, v₂, v₃, v₄, h01, h12, h23, h04, h14, h24, hn02, hn03, hn13, hn34⟩
    exact ⟨kiteGraphP4Embedding h01 h12 h23 h04 h14 h24 hn02 hn03 hn13 hn34⟩

/-- The `6`-vertex graph `C_5 + K_1` consisting of an induced `5`-cycle disjoint from an isolated
vertex. -/
def c5PlusK1Graph : SimpleGraph (Fin 5 ⊕ Fin 1) :=
  cycleGraph 5 ⊕g (⊥ : SimpleGraph (Fin 1))

/-- Decidable adjacency instance for `SimpleGraph.c5PlusK1Graph`. -/
instance instDecidableRelC5PlusK1Graph : DecidableRel c5PlusK1Graph.Adj
  | .inl u, .inl v => inferInstanceAs (Decidable ((cycleGraph 5).Adj u v))
  | .inr _, .inr _ => isFalse (by simp [c5PlusK1Graph])
  | .inl _, .inr _ => isFalse (not_adj_sum_inl_inr _ _)
  | .inr _, .inl _ => isFalse fun h ↦ not_adj_sum_inl_inr _ _ h.symm

/-- Definitional expansion of `SimpleGraph.c5PlusK1Graph`. -/
lemma c5PlusK1Graph_def :
    c5PlusK1Graph = (cycleGraph 5 ⊕g (⊥ : SimpleGraph (Fin 1))) := rfl

@[simp]
theorem c5PlusK1Graph_adj_inl {u v : Fin 5} :
    c5PlusK1Graph.Adj (.inl u) (.inl v) ↔ (cycleGraph 5).Adj u v := Iff.rfl

@[simp]
theorem not_c5PlusK1Graph_adj_inr (u v : Fin 1) :
    ¬ c5PlusK1Graph.Adj (.inr u) (.inr v) := by
  simp [c5PlusK1Graph_def]

@[simp]
theorem not_c5PlusK1Graph_adj_inl_inr (u : Fin 5) (v : Fin 1) :
    ¬ c5PlusK1Graph.Adj (.inl u) (.inr v) :=
  not_adj_sum_inl_inr u v

@[simp]
theorem not_c5PlusK1Graph_adj_inr_inl (u : Fin 1) (v : Fin 5) :
    ¬ c5PlusK1Graph.Adj (.inr u) (.inl v) :=
  fun h ↦ not_adj_sum_inl_inr v u h.symm

/-- Construct an induced embedding `c5PlusK1Graph ↪g G` from an induced `5`-cycle
`f : cycleGraph 5 ↪g G` and a vertex `v` non-adjacent to all vertices of `f`. -/
def c5PlusK1GraphEmbedding (f : cycleGraph 5 ↪g G) {v : V}
    (hv : ∀ i : Fin 5, ¬ G.Adj (f i) v) : c5PlusK1Graph ↪g G where
  toFun
    | .inl i => f i
    | .inr _ => v
  inj' := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (f.injective h)
    · exfalso
      dsimp only at h
      have hadj : (cycleGraph 5).Adj i (i + 1) := by fin_cases i <;> decide
      exact hv (i + 1) ((h ▸ f.map_rel_iff.mpr hadj).symm)
    · exfalso
      dsimp only at h
      have hadj : (cycleGraph 5).Adj j (j + 1) := by fin_cases j <;> decide
      have hadj' : G.Adj (f j) (f (j + 1)) := f.map_rel_iff.mpr hadj
      rw [← h] at hadj'
      exact hv (j + 1) hadj'.symm
    · exact congrArg Sum.inr (Subsingleton.elim i j)
  map_rel_iff' {x y} := by
    rcases x with i | _ <;> rcases y with j | _
    · exact f.map_rel_iff
    · simpa [not_c5PlusK1Graph_adj_inl_inr] using hv i
    · simpa [not_c5PlusK1Graph_adj_inr_inl, adj_comm] using hv j
    · simp

@[simp]
theorem c5PlusK1GraphEmbedding_apply_inl (f : cycleGraph 5 ↪g G) {v : V}
    (hv : ∀ i : Fin 5, ¬ G.Adj (f i) v) (i : Fin 5) :
    c5PlusK1GraphEmbedding f hv (.inl i) = f i := rfl

@[simp]
theorem c5PlusK1GraphEmbedding_apply_inr (f : cycleGraph 5 ↪g G) {v : V}
    (hv : ∀ i : Fin 5, ¬ G.Adj (f i) v) (j : Fin 1) :
    c5PlusK1GraphEmbedding f hv (.inr j) = v := rfl

/-- `K₃ + P₁` is an induced subgraph of `kiteGraphP4` (on vertices `{0, 1, 4}` and `{3}`). -/
theorem k3PlusP1Graph_isIndContained_kiteGraphP4 : k3PlusP1Graph ⊴ kiteGraphP4 :=
  ⟨k3PlusP1GraphEmbedding (G := kiteGraphP4) (v₀ := 0) (v₁ := 1) (v₂ := 4) (v₃ := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- Every `(2K_2, K_3 + K_1)`-free graph is in particular `(P_5, kite)`-free. -/
theorem isInducedSubgraphFree_twoK2_and_k3PlusP1_imp_p5Kite
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph) :
    G.IsInducedSubgraphFree (pathGraph 5) ∧ G.IsInducedSubgraphFree kiteGraphP4 :=
  ⟨h2K2.pathGraph_five_of_twoK2Graph, hK3P1.mono_right k3PlusP1Graph_isIndContained_kiteGraphP4⟩

end ForbiddenGraphs

/-! ### 2. Class-Level $\chi$-Binding Functions and $(P_5, \mathrm{kite})$-Free Graph Classes -/

section ChiBindingClasses

variable {V : Type*}

/-- A function `f : ℕ → ℕ` is a **$\chi$-binding function** for a graph class `C : GraphClass`
if `f 1 = 1`, `x ≤ f x` for all `x : ℕ`, and `χ(G) ≤ f(ω(G))` for every finite graph `G` in `C`. -/
def IsChiBindingFunction (C : GraphClass) (f : ℕ → ℕ) : Prop :=
  f 1 = 1 ∧ (∀ x : ℕ, x ≤ f x) ∧
    ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      C G → G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞)

lemma isChiBindingFunction_def (C : GraphClass) (f : ℕ → ℕ) :
    IsChiBindingFunction C f ↔
      f 1 = 1 ∧ (∀ x : ℕ, x ≤ f x) ∧
        ∀ (V : Type) [Finite V] (G : SimpleGraph V),
          C G → G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞) := Iff.rfl

/-- A graph class `C : GraphClass` admits a **$\chi$-binding function** if there exists
`f : ℕ → ℕ` satisfying `IsChiBindingFunction C f`. -/
def HasChiBindingFunction (C : GraphClass) : Prop :=
  ∃ f : ℕ → ℕ, IsChiBindingFunction C f

lemma hasChiBindingFunction_def (C : GraphClass) :
    HasChiBindingFunction C ↔ ∃ f : ℕ → ℕ, IsChiBindingFunction C f := Iff.rfl

/-- Universe-polymorphic chromatic-number bound for `(P_5, kite)`-free graphs from
`IsChiBindingFunction`. -/
theorem IsChiBindingFunction.chromaticNumber_le_p5Kite [Finite V] {f : ℕ → ℕ}
    (hf : IsChiBindingFunction (fun ⦃_⦄ H ↦
      H.IsInducedSubgraphFree (pathGraph 5) ∧ H.IsInducedSubgraphFree kiteGraphP4) f)
    {G : SimpleGraph V} (h1 : G.IsInducedSubgraphFree (pathGraph 5))
    (h2 : G.IsInducedSubgraphFree kiteGraphP4) :
    G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞) := by
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let iso : G.comap e.symm ≃g G := Iso.comap e.symm G
  have hbound := hf.2.2 (Fin (Nat.card V)) (G.comap e.symm)
    ⟨(iso.isInducedSubgraphFree_iff_left _).mpr h1,
      (iso.isInducedSubgraphFree_iff_left _).mpr h2⟩
  rwa [chromaticNumber_congr iso, cliqueNum_congr iso] at hbound

/-- Chromatic-number bound for arbitrary `GraphClass` when `V : Type`
(matching `GraphClass`'s universe level). -/
theorem IsChiBindingFunction.chromaticNumber_le {V : Type} [Finite V] {C : GraphClass}
    {f : ℕ → ℕ} (hf : IsChiBindingFunction C f) {G : SimpleGraph V} (hG : C G) :
    G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞) :=
  hf.2.2 V G hG

/-- Colorability bound for arbitrary `GraphClass` when `V : Type`. -/
theorem IsChiBindingFunction.colorable {V : Type} [Finite V] {C : GraphClass}
    {f : ℕ → ℕ} (hf : IsChiBindingFunction C f) {G : SimpleGraph V} (hG : C G) :
    G.Colorable (f G.cliqueNum) :=
  chromaticNumber_le_iff_colorable.mp (hf.2.2 V G hG)

/-- Construct `IsChiBindingFunction C f` from `f 1 = 1`, `∀ x, x ≤ f x`, and `Colorable (f ω)`
for `CliqueFree (ω + 1)` graphs in `C`. -/
theorem IsChiBindingFunction.of_forall_cliqueFree_colorable {C : GraphClass} {f : ℕ → ℕ}
    (h1 : f 1 = 1) (hle : ∀ x : ℕ, x ≤ f x)
    (h : ∀ (V : Type) [Finite V] (G : SimpleGraph V) (ω : ℕ),
      C G → G.CliqueFree (ω + 1) → G.Colorable (f ω)) :
    IsChiBindingFunction C f := by
  refine ⟨h1, hle, fun V _ G hG ↦ ?_⟩
  have hcf : G.CliqueFree (G.cliqueNum + 1) := fun s hs ↦ by
    have hcard := hs.isClique.card_le_cliqueNum
    rw [hs.card_eq] at hcard
    omega
  exact chromaticNumber_le_iff_colorable.mpr (h V G G.cliqueNum hG hcf)

/-- The hereditary class of `(P_5, kite)`-free graphs. -/
def p5KiteGraphClass : GraphClass :=
  fun ⦃_⦄ G ↦ G.IsInducedSubgraphFree (pathGraph 5) ∧ G.IsInducedSubgraphFree kiteGraphP4

lemma p5KiteGraphClass_def :
    p5KiteGraphClass =
      fun ⦃_⦄ G ↦ G.IsInducedSubgraphFree (pathGraph 5) ∧ G.IsInducedSubgraphFree kiteGraphP4 :=
  rfl

@[simp, grind =]
lemma p5KiteGraphClass_apply {V : Type} (G : SimpleGraph V) :
    p5KiteGraphClass G ↔
      G.IsInducedSubgraphFree (pathGraph 5) ∧ G.IsInducedSubgraphFree kiteGraphP4 :=
  Iff.rfl

/-- `p5KiteGraphClass` is a hereditary graph class. -/
theorem isHereditaryGraphClass_p5KiteGraphClass :
    IsHereditaryGraphClass p5KiteGraphClass := by
  refine ⟨fun _ _ _ _ e ⟨h1, h2⟩ ↦ ?_, fun _ G s ⟨h1, h2⟩ ↦ ⟨h1.induce s, h2.induce s⟩⟩
  exact ⟨(e.isInducedSubgraphFree_iff_left _).mp h1, (e.isInducedSubgraphFree_iff_left _).mp h2⟩

/-- The hereditary class of `(2K_2, K_3 + K_1, C_5 + K_1)`-free graphs. -/
def reducedP5KiteGraphClass : GraphClass :=
  fun ⦃_⦄ G ↦
    G.IsInducedSubgraphFree twoK2Graph ∧
    G.IsInducedSubgraphFree k3PlusP1Graph ∧
    G.IsInducedSubgraphFree c5PlusK1Graph

lemma reducedP5KiteGraphClass_def :
    reducedP5KiteGraphClass =
      fun ⦃_⦄ G ↦
        G.IsInducedSubgraphFree twoK2Graph ∧
        G.IsInducedSubgraphFree k3PlusP1Graph ∧
        G.IsInducedSubgraphFree c5PlusK1Graph :=
  rfl

@[simp, grind =]
lemma reducedP5KiteGraphClass_apply {V : Type} (G : SimpleGraph V) :
    reducedP5KiteGraphClass G ↔
      G.IsInducedSubgraphFree twoK2Graph ∧
      G.IsInducedSubgraphFree k3PlusP1Graph ∧
      G.IsInducedSubgraphFree c5PlusK1Graph :=
  Iff.rfl

/-- `reducedP5KiteGraphClass` is a hereditary graph class. -/
theorem isHereditaryGraphClass_reducedP5KiteGraphClass :
    IsHereditaryGraphClass reducedP5KiteGraphClass := by
  refine ⟨fun _ _ _ _ e ⟨h1, h2, h3⟩ ↦ ?_,
    fun _ G s ⟨h1, h2, h3⟩ ↦ ⟨h1.induce s, h2.induce s, h3.induce s⟩⟩
  exact ⟨(e.isInducedSubgraphFree_iff_left _).mp h1,
    (e.isInducedSubgraphFree_iff_left _).mp h2,
    (e.isInducedSubgraphFree_iff_left _).mp h3⟩

/-- `reducedP5KiteGraphClass` is contained in `p5KiteGraphClass`. -/
theorem reducedP5KiteGraphClass_subset_p5KiteGraphClass :
    GraphClass.Subset reducedP5KiteGraphClass p5KiteGraphClass :=
  fun _ _ ⟨h1, h2, _⟩ ↦
    isInducedSubgraphFree_twoK2_and_k3PlusP1_imp_p5Kite h1 h2

/-- Open conjecture (Huang–Ju–Karthick): every finite `(P_5, kite)`-free graph `G` satisfies
`χ(G) ≤ ⌊3 * ω(G) / 2⌋`. -/
def P5KiteChiBoundConjecture : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    G.IsInducedSubgraphFree (pathGraph 5) →
    G.IsInducedSubgraphFree kiteGraphP4 →
    G.chromaticNumber ≤ (((3 * G.cliqueNum) / 2 : ℕ) : ℕ∞)

lemma p5KiteChiBoundConjecture_def :
    P5KiteChiBoundConjecture =
      ∀ (V : Type) [Finite V] (G : SimpleGraph V),
        G.IsInducedSubgraphFree (pathGraph 5) →
        G.IsInducedSubgraphFree kiteGraphP4 →
        G.chromaticNumber ≤ (((3 * G.cliqueNum) / 2 : ℕ) : ℕ∞) := rfl

theorem p5KiteChiBoundConjecture_iff :
    P5KiteChiBoundConjecture ↔
      IsChiBindingFunction p5KiteGraphClass (fun ω ↦ (3 * ω) / 2) := by
  refine ⟨fun h ↦ ⟨by decide, fun ω ↦ by dsimp only; omega, fun V _ G ⟨h1, h2⟩ ↦ h V G h1 h2⟩,
    fun h V _ G h1 h2 ↦ h.2.2 V G ⟨h1, h2⟩⟩

end ChiBindingClasses

/-! ### 3. Tightness Constructions $\overline{n C_5}$ and $\overline{n C_5} \vee K_1$ -/

section TightnessConstructions

/-- The disjoint union $n C_5$ on vertex type `Fin n × Fin 5`. -/
def sumCycleFive (n : ℕ) : SimpleGraph (Fin n × Fin 5) where
  Adj u v := u.1 = v.1 ∧ (cycleGraph 5).Adj u.2 v.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun u ⟨_, h⟩ ↦ (cycleGraph 5).loopless.irrefl u.2 h⟩

instance instDecidableRelSumCycleFive (n : ℕ) : DecidableRel (sumCycleFive n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 = v.1 ∧ (cycleGraph 5).Adj u.2 v.2))

lemma sumCycleFive_def (n : ℕ) :
    sumCycleFive n =
      { Adj := fun u v : Fin n × Fin 5 ↦ u.1 = v.1 ∧ (cycleGraph 5).Adj u.2 v.2
        symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
        loopless := ⟨fun u ⟨_, h⟩ ↦ (cycleGraph 5).loopless.irrefl u.2 h⟩ } := rfl

@[simp, grind =]
theorem sumCycleFive_adj (n : ℕ) (u v : Fin n × Fin 5) :
    (sumCycleFive n).Adj u v ↔ u.1 = v.1 ∧ (cycleGraph 5).Adj u.2 v.2 := Iff.rfl

/-- The complement graph $\overline{n C_5}$ on vertex type `Fin n × Fin 5`. -/
def complSumCycleFive (n : ℕ) : SimpleGraph (Fin n × Fin 5) :=
  (sumCycleFive n)ᶜ

instance instDecidableRelComplSumCycleFive (n : ℕ) : DecidableRel (complSumCycleFive n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((sumCycleFive n)ᶜ.Adj u v))

lemma complSumCycleFive_def (n : ℕ) : complSumCycleFive n = (sumCycleFive n)ᶜ := rfl

@[simp, grind =]
theorem complSumCycleFive_adj (n : ℕ) (u v : Fin n × Fin 5) :
    (complSumCycleFive n).Adj u v ↔ u ≠ v ∧ ¬ (u.1 = v.1 ∧ (cycleGraph 5).Adj u.2 v.2) :=
  Iff.rfl

private lemma eq_fst_and_cycleGraph_adj_of_not_complSumCycleFive_adj {n : ℕ}
    {u v : Fin n × Fin 5} (hne : u ≠ v) (hna : ¬ (complSumCycleFive n).Adj u v) :
    u.1 = v.1 ∧ (cycleGraph 5).Adj u.2 v.2 :=
  by_contra fun h ↦ hna ⟨hne, h⟩

private lemma complSumCycleFive_isInducedSubgraphFree_twoK2Graph (n : ℕ) :
    (complSumCycleFive n).IsInducedSubgraphFree twoK2Graph := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  have he1 : (complSumCycleFive n).Adj (f (.inl 0)) (f (.inl 1)) := f.map_rel_iff.mpr (by decide)
  have he2 : (complSumCycleFive n).Adj (f (.inr 0)) (f (.inr 1)) := f.map_rel_iff.mpr (by decide)
  have ha02 := eq_fst_and_cycleGraph_adj_of_not_complSumCycleFive_adj
    (f.injective.ne (by decide : (.inl 0 : Fin 2 ⊕ Fin 2) ≠ .inr 0))
    fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  have ha03 := eq_fst_and_cycleGraph_adj_of_not_complSumCycleFive_adj
    (f.injective.ne (by decide : (.inl 0 : Fin 2 ⊕ Fin 2) ≠ .inr 1))
    fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  have ha12 := eq_fst_and_cycleGraph_adj_of_not_complSumCycleFive_adj
    (f.injective.ne (by decide : (.inl 1 : Fin 2 ⊕ Fin 2) ≠ .inr 0))
    fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  have ha13 := eq_fst_and_cycleGraph_adj_of_not_complSumCycleFive_adj
    (f.injective.ne (by decide : (.inl 1 : Fin 2 ⊕ Fin 2) ≠ .inr 1))
    fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  have hc_all : (f (.inl 0)).1 = (f (.inl 1)).1 ∧ (f (.inr 0)).1 = (f (.inr 1)).1 :=
    ⟨ha02.1.trans ha12.1.symm, ha02.1.symm.trans ha03.1⟩
  have h12_eq : (f (.inl 0)).2 ≠ (f (.inl 1)).2 := fun h ↦ he1.1 (Prod.ext hc_all.1 h)
  have h34_eq : (f (.inr 0)).2 ≠ (f (.inr 1)).2 := fun h ↦ he2.1 (Prod.ext hc_all.2 h)
  have hn1 : ¬ (cycleGraph 5).Adj (f (.inl 0)).2 (f (.inl 1)).2 := fun h ↦ he1.2 ⟨hc_all.1, h⟩
  have hn2 : ¬ (cycleGraph 5).Adj (f (.inr 0)).2 (f (.inr 1)).2 := fun h ↦ he2.2 ⟨hc_all.2, h⟩
  have hfin : ∀ a b c d : Fin 5,
      a ≠ b → c ≠ d → ¬ (cycleGraph 5).Adj a b → ¬ (cycleGraph 5).Adj c d →
      (cycleGraph 5).Adj a c → (cycleGraph 5).Adj a d →
      (cycleGraph 5).Adj b c → ¬ (cycleGraph 5).Adj b d := by decide
  exact hfin _ _ _ _ h12_eq h34_eq hn1 hn2 ha02.2 ha03.2 ha12.2 ha13.2

private lemma complSumCycleFive_isInducedSubgraphFree_kiteGraphP4 (n : ℕ) :
    (complSumCycleFive n).IsInducedSubgraphFree kiteGraphP4 := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  have ha03 := eq_fst_and_cycleGraph_adj_of_not_complSumCycleFive_adj
    (f.injective.ne (by decide : (0 : Fin 5) ≠ 3))
    fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  have ha13 := eq_fst_and_cycleGraph_adj_of_not_complSumCycleFive_adj
    (f.injective.ne (by decide : (1 : Fin 5) ≠ 3))
    fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  have ha34 := eq_fst_and_cycleGraph_adj_of_not_complSumCycleFive_adj
    (f.injective.ne (by decide : (3 : Fin 5) ≠ 4))
    fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  have hd01 : (f 0).2 ≠ (f 1).2 :=
    fun h ↦ f.injective.ne (by decide) (Prod.ext (ha03.1.trans ha13.1.symm) h)
  have hd04 : (f 0).2 ≠ (f 4).2 :=
    fun h ↦ f.injective.ne (by decide) (Prod.ext (ha03.1.trans ha34.1) h)
  have hd14 : (f 1).2 ≠ (f 4).2 :=
    fun h ↦ f.injective.ne (by decide) (Prod.ext (ha13.1.trans ha34.1) h)
  have hfin : ∀ x y0 y1 y4 : Fin 5,
      y0 ≠ y1 → y0 ≠ y4 → y1 ≠ y4 →
      (cycleGraph 5).Adj y0 x → (cycleGraph 5).Adj y1 x → ¬ (cycleGraph 5).Adj x y4 := by decide
  exact hfin _ _ _ _ hd01 hd04 hd14 ha03.2 ha13.2 ha34.2

private lemma complSumCycleFive_isInducedSubgraphFree_k3PlusP1Graph (n : ℕ) :
    (complSumCycleFive n).IsInducedSubgraphFree k3PlusP1Graph := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  have ha03 := eq_fst_and_cycleGraph_adj_of_not_complSumCycleFive_adj
    (f.injective.ne (by decide : (.inl 0 : Fin 3 ⊕ Fin 1) ≠ .inr 0))
    fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  have ha13 := eq_fst_and_cycleGraph_adj_of_not_complSumCycleFive_adj
    (f.injective.ne (by decide : (.inl 1 : Fin 3 ⊕ Fin 1) ≠ .inr 0))
    fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  have ha23 := eq_fst_and_cycleGraph_adj_of_not_complSumCycleFive_adj
    (f.injective.ne (by decide : (.inl 2 : Fin 3 ⊕ Fin 1) ≠ .inr 0))
    fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  have hd01 : (f (.inl 0)).2 ≠ (f (.inl 1)).2 :=
    fun h ↦ f.injective.ne (by decide) (Prod.ext (ha03.1.trans ha13.1.symm) h)
  have hd02 : (f (.inl 0)).2 ≠ (f (.inl 2)).2 :=
    fun h ↦ f.injective.ne (by decide) (Prod.ext (ha03.1.trans ha23.1.symm) h)
  have hd12 : (f (.inl 1)).2 ≠ (f (.inl 2)).2 :=
    fun h ↦ f.injective.ne (by decide) (Prod.ext (ha13.1.trans ha23.1.symm) h)
  have hfin : ∀ x y0 y1 y2 : Fin 5,
      y0 ≠ y1 → y0 ≠ y2 → y1 ≠ y2 →
      (cycleGraph 5).Adj y0 x → (cycleGraph 5).Adj y1 x → ¬ (cycleGraph 5).Adj y2 x := by decide
  exact hfin _ _ _ _ hd01 hd02 hd12 ha03.2 ha13.2 ha23.2

private lemma complSumCycleFive_isInducedSubgraphFree_c5PlusK1Graph (n : ℕ) :
    (complSumCycleFive n).IsInducedSubgraphFree c5PlusK1Graph := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  have ha03 := eq_fst_and_cycleGraph_adj_of_not_complSumCycleFive_adj
    (f.injective.ne (by decide : (.inl 0 : Fin 5 ⊕ Fin 1) ≠ .inr 0))
    fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  have ha13 := eq_fst_and_cycleGraph_adj_of_not_complSumCycleFive_adj
    (f.injective.ne (by decide : (.inl 1 : Fin 5 ⊕ Fin 1) ≠ .inr 0))
    fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  have ha23 := eq_fst_and_cycleGraph_adj_of_not_complSumCycleFive_adj
    (f.injective.ne (by decide : (.inl 2 : Fin 5 ⊕ Fin 1) ≠ .inr 0))
    fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  have hd01 : (f (.inl 0)).2 ≠ (f (.inl 1)).2 :=
    fun h ↦ f.injective.ne (by decide) (Prod.ext (ha03.1.trans ha13.1.symm) h)
  have hd02 : (f (.inl 0)).2 ≠ (f (.inl 2)).2 :=
    fun h ↦ f.injective.ne (by decide) (Prod.ext (ha03.1.trans ha23.1.symm) h)
  have hd12 : (f (.inl 1)).2 ≠ (f (.inl 2)).2 :=
    fun h ↦ f.injective.ne (by decide) (Prod.ext (ha13.1.trans ha23.1.symm) h)
  have hfin : ∀ x y0 y1 y2 : Fin 5,
      y0 ≠ y1 → y0 ≠ y2 → y1 ≠ y2 →
      (cycleGraph 5).Adj y0 x → (cycleGraph 5).Adj y1 x → ¬ (cycleGraph 5).Adj y2 x := by decide
  exact hfin _ _ _ _ hd01 hd02 hd12 ha03.2 ha13.2 ha23.2

/-- `complSumCycleFive n` ($\overline{n C_5}$) belongs to `reducedP5KiteGraphClass` (hence is
`(P_5, kite)`-free) for all `n : ℕ`. -/
theorem reducedP5KiteGraphClass_complSumCycleFive (n : ℕ) :
    reducedP5KiteGraphClass (complSumCycleFive n) :=
  ⟨complSumCycleFive_isInducedSubgraphFree_twoK2Graph n,
    complSumCycleFive_isInducedSubgraphFree_k3PlusP1Graph n,
    complSumCycleFive_isInducedSubgraphFree_c5PlusK1Graph n⟩

/-- `complSumCycleFive n` ($\overline{n C_5}$) is `(P_5, kite)`-free for all `n : ℕ`. -/
theorem p5KiteGraphClass_complSumCycleFive (n : ℕ) :
    p5KiteGraphClass (complSumCycleFive n) :=
  reducedP5KiteGraphClass_subset_p5KiteGraphClass _ (reducedP5KiteGraphClass_complSumCycleFive n)

/-- The clique number of $\overline{n C_5}$ is `2 * n`. -/
theorem cliqueNum_complSumCycleFive (n : ℕ) :
    (complSumCycleFive n).cliqueNum = 2 * n := by
  have h1 : (sumCycleFive n).indepNum = 2 * n := by
    induction n with
    | zero =>
      rw [Nat.mul_zero, ← cliqueNum_compl]
      exact (sumCycleFive 0)ᶜ.cliqueNum_of_isEmpty
    | succ n ih =>
      let e : sumCycleFive (n + 1) ≃g (sumCycleFive n ⊕g cycleGraph 5) :=
        { toEquiv :=
            { toFun := fun p ↦ Fin.lastCases (Sum.inr p.2) (fun i ↦ Sum.inl (i, p.2)) p.1
              invFun := fun
                | .inl (i, j) => (i.castSucc, j)
                | .inr j => (Fin.last n, j)
              left_inv := fun ⟨i, j⟩ ↦ by
                induction i using Fin.lastCases <;> simp
              right_inv := by
                rintro (⟨i, j⟩ | j) <;> simp }
          map_rel_iff' := by
            rintro ⟨i, j⟩ ⟨i', j'⟩
            induction i using Fin.lastCases <;> induction i' using Fin.lastCases <;>
              simp [Fin.castSucc_inj, (Fin.castSucc_lt_last _).ne,
                (Fin.castSucc_lt_last _).ne'] }
      rw [indepNum_congr e, indepNum_sum, ih]
      have hc5 : (cycleGraph 5).indepNum = 2 := by
        rw [← cliqueNum_compl, cliqueNum_congr cycleGraphFiveIsoCompl.symm]
        have hc5_le : (cycleGraph 5).CliqueFree 3 := by
          intro s hs
          have htri : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
              (cycleGraph 5).Adj a b → (cycleGraph 5).Adj a c → ¬ (cycleGraph 5).Adj b c := by
            decide
          rcases Finset.card_eq_three.mp hs.card_eq with ⟨a, b, c, hab, hac, hbc, rfl⟩
          exact htri a b c hab hac hbc
            (hs.isClique (by simp) (by simp) hab)
            (hs.isClique (by simp) (by simp) hac)
            (hs.isClique (by simp) (by simp) hbc)
        have hle2 : (cycleGraph 5).cliqueNum ≤ 2 := by
          obtain ⟨s, hs⟩ := (cycleGraph 5).exists_isNClique_cliqueNum
          by_contra! hgt
          obtain ⟨t, hts, hcard⟩ :=
              Finset.exists_subset_card_eq (by rw [hs.card_eq]; omega : 3 ≤ s.card)
          have htc : (cycleGraph 5).IsClique (t : Set (Fin 5)) :=
            fun a ha b hb hab ↦ hs.isClique (hts ha) (hts hb) hab
          exact hc5_le t ⟨htc, hcard⟩
        have hge2 : 2 ≤ (cycleGraph 5).cliqueNum := by
          refine (IsClique.card_le_cliqueNum (t := {(0 : Fin 5), 1}) (tc := ?_)).trans_eq' ?_
          · intro a ha b hb hab
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact absurd rfl hab
            · decide
            · decide
            · exact absurd rfl hab
          · decide
        omega
      rw [hc5]
      omega
  rw [complSumCycleFive_def, cliqueNum_compl]
  exact h1

/-- The chromatic number of $\overline{n C_5}$ is `3 * n`. -/
theorem chromaticNumber_complSumCycleFive (n : ℕ) :
    (complSumCycleFive n).chromaticNumber = (3 * n : ℕ) := by
  have hle : (complSumCycleFive n).Colorable (3 * n) := by
    let col : Fin n × Fin 5 → Fin (3 * n) := fun p ↦
      ⟨3 * p.1.val + (p.2.val / 2), by
        have hp1 := p.1.isLt
        have hp2 := p.2.isLt
        have h3 : p.2.val / 2 ≤ 2 := by omega
        calc 3 * p.1.val + p.2.val / 2
            < 3 * p.1.val + 3 := by omega
          _ = 3 * (p.1.val + 1) := by ring
          _ ≤ 3 * n := Nat.mul_le_mul_left 3 hp1⟩
    refine ⟨Coloring.mk col ?_⟩
    rintro ⟨i, x⟩ ⟨j, y⟩ hadj heq
    have hval : 3 * i.val + x.val / 2 = 3 * j.val + y.val / 2 := by
      simpa [col] using Fin.val_eq_of_eq heq
    have h1 : i = j := Fin.ext (by omega)
    subst h1
    have hxyd : x.val / 2 = y.val / 2 := by omega
    have hneq : x ≠ y := fun h ↦ hadj.1 (congrArg (Prod.mk i) h)
    have hna : ¬ (cycleGraph 5).Adj x y := fun h ↦ hadj.2 ⟨rfl, h⟩
    revert hxyd hneq hna
    fin_cases x <;> fin_cases y <;> decide
  have hge : ((3 * n : ℕ) : ℕ∞) ≤ (complSumCycleFive n).chromaticNumber := by
    by_contra! hlt
    obtain ⟨m, hm⟩ : ∃ m, 3 * n = m + 1 := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp at hlt
      · exact ⟨3 * n - 1, by omega⟩
    have hne_top : (complSumCycleFive n).chromaticNumber ≠ ⊤ := ne_top_of_lt hlt
    have hle_m : (complSumCycleFive n).chromaticNumber ≤ (m : ℕ∞) := by
      rw [hm] at hlt
      rw [← ENat.natCast_toNat hne_top] at hlt ⊢
      exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt))
    have hcol : (complSumCycleFive n).Colorable m := chromaticNumber_le_iff_colorable.mp hle_m
    obtain ⟨C⟩ := hcol
    have hcolor_block : ∀ i : Fin n, 3 ≤ (Finset.univ.image fun j : Fin 5 ↦ C (i, j)).card := by
      intro i
      by_contra! hcard
      have hfib : ∀ c, (Finset.univ.filter fun j : Fin 5 ↦ C (i, j) = c).card ≤ 2 := by
        intro c
        by_contra! hc3
        obtain ⟨s, hsf, hsc⟩ := Finset.exists_subset_card_eq hc3
        have hn : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → (cycleGraph 5).Adj a b := fun a ha b hb hab ↦ by
          have ha' := Finset.mem_filter.mp (hsf ha)
          have hb' := Finset.mem_filter.mp (hsf hb)
          by_contra hna
          exact C.valid (show (complSumCycleFive n).Adj (i, a) (i, b) from
            ⟨fun h ↦ hab (Prod.mk.inj h).2, fun h ↦ hna h.2⟩) (ha'.2.trans hb'.2.symm)
        obtain ⟨a, ha, t1, ht1, hcard2, rfl⟩ :
            ∃ a ∈ s, ∃ t1, a ∉ t1 ∧ t1.card = 2 ∧ s = insert a t1 := by
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
          exact ⟨a, ha, s.erase a, Finset.notMem_erase a s,
            by rw [Finset.card_erase_of_mem ha, hsc], (Finset.insert_erase ha).symm⟩
        obtain ⟨b, hb, c', hc', hbc, ht1eq⟩ :
            ∃ b ∈ t1, ∃ c' ∈ t1, b ≠ c' ∧ t1 = {b, c'} := by
          rw [Finset.card_eq_two] at hcard2
          obtain ⟨b, c', hbc, rfl⟩ := hcard2
          exact ⟨b, by simp, c', by simp, hbc, rfl⟩
        subst ht1eq
        have ha_s : a ∈ insert a ({b, c'} : Finset (Fin 5)) := by simp
        have hb_s : b ∈ insert a ({b, c'} : Finset (Fin 5)) := by simp
        have hc_s : c' ∈ insert a ({b, c'} : Finset (Fin 5)) := by simp
        have hab_ne : a ≠ b := fun h ↦ ht1 (h ▸ by simp)
        have hac_ne : a ≠ c' := fun h ↦ ht1 (h ▸ by simp)
        have h1 := hn a ha_s b hb_s hab_ne
        have h2 := hn a ha_s c' hc_s hac_ne
        have h3 := hn b hb_s c' hc_s hbc
        revert h1 h2 h3
        fin_cases a <;> fin_cases b <;> fin_cases c' <;> decide
      have hsum : (Finset.univ : Finset (Fin 5)).card =
          ∑ c ∈ (Finset.univ : Finset (Fin 5)).image (fun j : Fin 5 ↦ C (i, j)),
            ((Finset.univ : Finset (Fin 5)).filter fun j : Fin 5 ↦ C (i, j) = c).card :=
        Finset.card_eq_sum_card_fiberwise
          (f := fun j : Fin 5 ↦ C (i, j))
          (s := (Finset.univ : Finset (Fin 5)))
          (t := (Finset.univ : Finset (Fin 5)).image fun j : Fin 5 ↦ C (i, j))
          fun _ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hle4 : (Finset.univ : Finset (Fin 5)).card ≤
          (Finset.univ.image fun j : Fin 5 ↦ C (i, j)).card * 2 := by
        calc (Finset.univ : Finset (Fin 5)).card
            = ∑ c ∈ Finset.univ.image (fun j : Fin 5 ↦ C (i, j)),
                (Finset.univ.filter fun j : Fin 5 ↦ C (i, j) = c).card := hsum
          _ ≤ ∑ _c ∈ Finset.univ.image (fun j : Fin 5 ↦ C (i, j)), 2 :=
              Finset.sum_le_sum fun c _ ↦ hfib c
          _ = (Finset.univ.image fun j : Fin 5 ↦ C (i, j)).card * 2 := by simp
      simp only [Finset.card_fin] at hle4
      omega
    have hdisj : (Set.univ : Set (Fin n)).PairwiseDisjoint
        (fun i : Fin n ↦ Finset.univ.image fun j : Fin 5 ↦ C (i, j)) := by
      intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hc1
      obtain ⟨j₂, _, hj2⟩ := Finset.mem_image.mp hc2
      exact C.valid (show (complSumCycleFive n).Adj (i₁, j₁) (i₂, j₂) from
        ⟨fun h ↦ hne (Prod.mk.inj h).1, fun h ↦ hne h.1⟩) hj2.symm
    have hbound : 3 * n ≤ (Finset.biUnion Finset.univ
        (fun i : Fin n ↦ Finset.univ.image fun j : Fin 5 ↦ C (i, j))).card := by
      rw [Finset.card_biUnion (fun i₁ _ i₂ _ h ↦ hdisj (Set.mem_univ _) (Set.mem_univ _) h)]
      calc 3 * n = ∑ _i : Fin n, 3 := by simp [Nat.mul_comm]
        _ ≤ ∑ i : Fin n, (Finset.univ.image fun j : Fin 5 ↦ C (i, j)).card :=
            Finset.sum_le_sum fun i _ ↦ hcolor_block i
    have hsub : (Finset.biUnion Finset.univ
        (fun i : Fin n ↦ Finset.univ.image fun j : Fin 5 ↦ C (i, j))).card ≤ m :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
    omega
  exact le_antisymm (chromaticNumber_le_iff_colorable.mpr hle) hge

private lemma isInducedSubgraphFree_join_unit_of_no_universal {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {H : SimpleGraph V₂}
    (hG₁ : G₁.IsInducedSubgraphFree H)
    (hno : ∀ u : V₂, ∃ v : V₂, u ≠ v ∧ ¬ H.Adj u v) :
    (G₁.join (⊤ : SimpleGraph Unit)).IsInducedSubgraphFree H := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  have hinl : ∀ u : V₂, ∃ x : V₁, f u = .inl x := by
    intro u
    cases hfu : f u with
    | inl x => exact ⟨x, rfl⟩
    | inr _ =>
      obtain ⟨v, huv, hna⟩ := hno u
      have hne : f u ≠ f v := f.injective.ne huv
      have hadj : (G₁.join (⊤ : SimpleGraph Unit)).Adj (f u) (f v) := by
        cases hfv : f v with
        | inl y => rw [hfu]; simp
        | inr y =>
          exfalso
          rw [hfu, hfv] at hne
          exact hne rfl
      exact False.elim (hna (f.map_rel_iff.mp hadj))
  let g : H ↪g G₁ :=
    { toFun := fun u ↦ (hinl u).choose
      inj' := fun u v heq ↦ by
        apply f.injective
        dsimp only at heq
        exact (hinl u).choose_spec.trans ((congrArg Sum.inl heq).trans (hinl v).choose_spec.symm)
      map_rel_iff' := fun {u v} ↦ by
        change G₁.Adj (hinl u).choose (hinl v).choose ↔ H.Adj u v
        rw [← f.map_rel_iff (a := u) (b := v)]
        conv_rhs => rw [(hinl u).choose_spec, (hinl v).choose_spec]
        simp }
  exact (isInducedSubgraphFree_iff G₁ H).mp hG₁ |>.false g

/-- `(complSumCycleFive n).join (⊤ : SimpleGraph Unit)` ($\overline{n C_5} \vee K_1$) belongs
to `reducedP5KiteGraphClass` (hence is `(P_5, kite)`-free) for all `n : ℕ`. -/
theorem reducedP5KiteGraphClass_complSumCycleFiveJoinUnit (n : ℕ) :
    reducedP5KiteGraphClass ((complSumCycleFive n).join (⊤ : SimpleGraph Unit)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine isInducedSubgraphFree_join_unit_of_no_universal
      (complSumCycleFive_isInducedSubgraphFree_twoK2Graph n) fun u ↦ ?_
    rcases u with u | u <;> fin_cases u
    · exact ⟨.inr 0, by decide, by decide⟩
    · exact ⟨.inr 0, by decide, by decide⟩
    · exact ⟨.inl 0, by decide, by decide⟩
    · exact ⟨.inl 0, by decide, by decide⟩
  · refine isInducedSubgraphFree_join_unit_of_no_universal
      (complSumCycleFive_isInducedSubgraphFree_k3PlusP1Graph n) fun u ↦ ?_
    rcases u with u | u <;> fin_cases u
    · exact ⟨.inr 0, by decide, by decide⟩
    · exact ⟨.inr 0, by decide, by decide⟩
    · exact ⟨.inr 0, by decide, by decide⟩
    · exact ⟨.inl 0, by decide, by decide⟩
  · refine isInducedSubgraphFree_join_unit_of_no_universal
      (complSumCycleFive_isInducedSubgraphFree_c5PlusK1Graph n) fun u ↦ ?_
    rcases u with u | u
    · fin_cases u
      · exact ⟨.inr 0, by decide, not_c5PlusK1Graph_adj_inl_inr 0 0⟩
      · exact ⟨.inr 0, by decide, not_c5PlusK1Graph_adj_inl_inr 1 0⟩
      · exact ⟨.inr 0, by decide, not_c5PlusK1Graph_adj_inl_inr 2 0⟩
      · exact ⟨.inr 0, by decide, not_c5PlusK1Graph_adj_inl_inr 3 0⟩
      · exact ⟨.inr 0, by decide, not_c5PlusK1Graph_adj_inl_inr 4 0⟩
    · fin_cases u
      exact ⟨.inl 0, by decide, not_c5PlusK1Graph_adj_inr_inl 0 0⟩

/-- `(complSumCycleFive n).join (⊤ : SimpleGraph Unit)` ($\overline{n C_5} \vee K_1$) is
`(P_5, kite)`-free for all `n : ℕ`. -/
theorem p5KiteGraphClass_complSumCycleFiveJoinUnit (n : ℕ) :
    p5KiteGraphClass ((complSumCycleFive n).join (⊤ : SimpleGraph Unit)) :=
  reducedP5KiteGraphClass_subset_p5KiteGraphClass _
    (reducedP5KiteGraphClass_complSumCycleFiveJoinUnit n)

/-- The clique number of $\overline{n C_5} \vee K_1$ is `2 * n + 1`. -/
theorem cliqueNum_complSumCycleFiveJoinUnit (n : ℕ) :
    ((complSumCycleFive n).join (⊤ : SimpleGraph Unit)).cliqueNum = 2 * n + 1 := by
  rw [← indepNum_compl, show ((complSumCycleFive n).join (⊤ : SimpleGraph Unit))ᶜ =
      (complSumCycleFive n)ᶜ ⊕g (⊤ : SimpleGraph Unit)ᶜ from
    compl_join_eq_sum_compl (complSumCycleFive n) (⊤ : SimpleGraph Unit)]
  rw [indepNum_sum, indepNum_compl, cliqueNum_complSumCycleFive]
  have hunit : (⊤ : SimpleGraph Unit)ᶜ.indepNum = 1 := by
    rw [indepNum_compl, cliqueNum_top, Nat.card_unique]
  rw [hunit]

/-- The chromatic number of $\overline{n C_5} \vee K_1$ is `3 * n + 1`. -/
theorem chromaticNumber_complSumCycleFiveJoinUnit (n : ℕ) :
    ((complSumCycleFive n).join (⊤ : SimpleGraph Unit)).chromaticNumber = (3 * n + 1 : ℕ) := by
  have hle : ((complSumCycleFive n).join (⊤ : SimpleGraph Unit)).Colorable (3 * n + 1) := by
    have hc := chromaticNumber_le_iff_colorable.mp (chromaticNumber_complSumCycleFive n).le
    obtain ⟨C⟩ := hc
    refine ⟨Coloring.mk (fun
      | .inl v => (C v).castSucc
      | .inr () => Fin.last (3 * n)) ?_⟩
    rintro (u | ⟨⟩) (v | ⟨⟩) hadj heq
    · exact C.valid hadj (Fin.castSucc_injective _ heq)
    · exact (Fin.castSucc_lt_last _).ne heq
    · exact (Fin.castSucc_lt_last _).ne' heq
    · exact (⊤ : SimpleGraph Unit).loopless.irrefl () hadj
  have hge : ((3 * n + 1 : ℕ) : ℕ∞) ≤
      ((complSumCycleFive n).join (⊤ : SimpleGraph Unit)).chromaticNumber := by
    by_contra! hlt
    have hne_top :
        ((complSumCycleFive n).join (⊤ : SimpleGraph Unit)).chromaticNumber ≠ ⊤ :=
      ne_top_of_lt hlt
    have hle_3n :
        ((complSumCycleFive n).join (⊤ : SimpleGraph Unit)).chromaticNumber ≤
          ((3 * n : ℕ) : ℕ∞) := by
      rw [← ENat.natCast_toNat hne_top] at hlt ⊢
      exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt))
    have hcol : ((complSumCycleFive n).join (⊤ : SimpleGraph Unit)).Colorable (3 * n) :=
      chromaticNumber_le_iff_colorable.mp hle_3n
    obtain ⟨C⟩ := hcol
    rcases eq_or_ne n 0 with rfl | hn
    · exact Fin.elim0 (C (.inr ()))
    · have hne : ∀ v : Fin n × Fin 5, C (.inl v) ≠ C (.inr ()) := fun v ↦
        C.valid (join_adj_inl_inr v ())
      let e : Fin (3 * n) ≃ Option (Fin (3 * n - 1)) :=
        let g : {c : Fin (3 * n) // c ≠ C (.inr ())} ≃ Fin (3 * n - 1) :=
          Fintype.equivFinOfCardEq (by
            have h1 : Fintype.card {c : Fin (3 * n) // c = C (.inr ())} = 1 :=
              Fintype.card_unique
            rw [Fintype.card_subtype_compl, Fintype.card_fin, h1])
        { toFun := fun c ↦ if h : c = C (.inr ()) then none else some (g ⟨c, h⟩)
          invFun := fun
            | none => C (.inr ())
            | some x => (g.symm x).val
          left_inv := fun c ↦ by
            by_cases h : c = C (.inr ())
            · simp [h]
            · simp [h]
          right_inv := by
            rintro (_ | x)
            · simp
            · simp [(g.symm x).property] }
      have hsub : (complSumCycleFive n).Colorable (3 * n - 1) := by
        refine ⟨Coloring.mk (fun v ↦ (e (C (.inl v))).get (Option.isSome_iff_ne_none.mpr fun h ↦
            hne v (e.injective (h.trans (by simp [e]))))) ?_⟩
        intro u v huv heq
        apply C.valid (show ((complSumCycleFive n).join (⊤ : SimpleGraph Unit)).Adj
            (.inl u) (.inl v) from huv)
        apply e.injective
        have heq' : (e (C (.inl u))).get (Option.isSome_iff_ne_none.mpr fun h ↦
            hne u (e.injective (h.trans (by simp [e])))) =
          (e (C (.inl v))).get (Option.isSome_iff_ne_none.mpr fun h ↦
            hne v (e.injective (h.trans (by simp [e])))) := heq
        have hu' : ∃ a, e (C (.inl u)) = some a := Option.ne_none_iff_exists'.mp
          fun h ↦ hne u (e.injective (h.trans (by simp [e])))
        have hv' : ∃ b, e (C (.inl v)) = some b := Option.ne_none_iff_exists'.mp
          fun h ↦ hne v (e.injective (h.trans (by simp [e])))
        obtain ⟨a, ha⟩ := hu'
        obtain ⟨b, hb⟩ := hv'
        simp only [ha, hb, Option.get_some] at heq'
        rw [ha, hb, heq']
      have hbad := chromaticNumber_le_iff_colorable.mpr hsub
      rw [chromaticNumber_complSumCycleFive] at hbad
      have hle' : 3 * n ≤ 3 * n - 1 := Nat.cast_le.mp hbad
      omega
  exact le_antisymm (chromaticNumber_le_iff_colorable.mpr hle) hge

end TightnessConstructions

end SimpleGraph
