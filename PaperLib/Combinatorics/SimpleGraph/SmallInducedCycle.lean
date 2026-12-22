module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Tactic.FinCases

/-!
# Small Induced Cycles and `{C₃, C₅}`-Free Graphs

Reusable Layer-3 simple-graph infrastructure for induced cycles (`SimpleGraph.HasInducedCycle`)
and `{C₃, C₅}`-free graphs (`SimpleGraph.IsC3C5Free`): hereditary closure under embeddings and
induced subgraphs, explicit adjacency-tuple characterizations (automatic distinctness via
twin-freeness of `C₃` and `C₅`), the `CliqueFree 3` bridge, non-bipartiteness of odd cycles
`C_{2m+3}`, constructive `Decidable` instances on finite graphs, exact cycle classification
`(cycleGraph n).IsC3C5Free ↔ n ≠ 3 ∧ n ≠ 5`, and the strict separation witness `C₇`.

## Main declarations

* `HasInducedCycle`, `hasInducedCycle_def`, `hasInducedCycle_iff`,
  `hasInducedCycle_iff_isIndContained`, `HasInducedCycle.of_embedding`, `Iso.hasInducedCycle_iff`,
  `HasInducedCycle.of_induce`, `hasInducedCycle_induce_iff`, `HasInducedCycle.induce_mono`,
  `HasInducedCycle.self`, `HasInducedCycle.card_le`.
* `IsC3C5Free`, `isC3C5Free_def`, `isC3C5Free_iff`, `IsC3C5Free.of_embedding`,
  `Iso.isC3C5Free_iff`, `IsC3C5Free.induce`.
* `hasInducedCycle_three_iff`, `hasInducedCycle_three_iff_not_cliqueFree`,
  `cliqueFree_three_iff_not_hasInducedCycle_three`, `hasInducedCycle_five_iff`,
  `isC3C5Free_iff_no_tuples`, `IsC3C5Free.not_triangle`, `IsC3C5Free.not_induced_c5`,
  `IsC3C5Free.not_five_cycle`, `isC3C5Free_iff_no_three_or_five_cycle`.
* `not_isBipartite_cycleGraph_odd`, `isBipartite_cycleGraph_even`,
  `Colorable.not_hasInducedCycle_odd`, `Colorable.isC3C5Free`, `IsBipartite.isC3C5Free`,
  `Coloring.isC3C5Free`, `Coloring.isC3C5Free_bool`.
* `decidableHasInducedCycleThree`, `decidableHasInducedCycleFive`, `decidableIsC3C5Free`.
* `not_hasInducedCycle_bot_of_two_le`, `isC3C5Free_bot`,
  `hasInducedCycle_three_cycleGraph_iff`, `hasInducedCycle_five_cycleGraph_iff`,
  `isC3C5Free_cycleGraph_iff`, `isC3C5Free_cycleGraph_four`, `isC3C5Free_cycleGraph_six`,
  `isC3C5Free_cycleGraph_seven`, `not_isC3C5Free_cycleGraph_three`,
  `not_isC3C5Free_cycleGraph_five`, `not_isC3C5Free_completeGraph_of_three_le`,
  `not_isC3C5Free_completeGraph_fin4`, `not_isBipartite_cycleGraph_seven`,
  `exists_nontrivial_isC3C5Free_not_isBipartite`.

## References

* Hélio B. Macêdo Filho, Simone Dantas, Raphael C. S. Machado, Celina M. H. de Figueiredo,
  *Biclique-colouring verification complexity and biclique-colouring power graphs*,
  arXiv:1203.2543 (2012) (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace SimpleGraph

variable {V W : Type*}

/-! ### 1. Induced Cycle Predicate -/

/-- A simple graph `G` has an **induced `k`-cycle** if `cycleGraph k` embeds into `G`. -/
def HasInducedCycle (G : SimpleGraph V) (k : ℕ) : Prop := Nonempty (cycleGraph k ↪g G)

/-- Definitional expansion of `SimpleGraph.HasInducedCycle`. -/
theorem hasInducedCycle_def (G : SimpleGraph V) (k : ℕ) :
    G.HasInducedCycle k = Nonempty (cycleGraph k ↪g G) := rfl

/-- Logical characterization of `SimpleGraph.HasInducedCycle`. -/
@[simp, grind =] theorem hasInducedCycle_iff (G : SimpleGraph V) (k : ℕ) :
    G.HasInducedCycle k ↔ Nonempty (cycleGraph k ↪g G) := Iff.rfl

/-- `G.HasInducedCycle k` agrees with Mathlib's induced containment `cycleGraph k ⊴ G`. -/
theorem hasInducedCycle_iff_isIndContained (G : SimpleGraph V) (k : ℕ) :
    G.HasInducedCycle k ↔ cycleGraph k ⊴ G := Iff.rfl

/-- An induced `k`-cycle pushes forward along any induced graph embedding. -/
theorem HasInducedCycle.of_embedding {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (h : G.HasInducedCycle k) (f : G ↪g H) : H.HasInducedCycle k :=
  let ⟨e⟩ := h; ⟨f.comp e⟩

/-- Graph isomorphisms preserve and reflect induced `k`-cycles. -/
theorem Iso.hasInducedCycle_iff {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (e : G ≃g H) : G.HasInducedCycle k ↔ H.HasInducedCycle k :=
  ⟨fun h ↦ h.of_embedding e.toEmbedding, fun h ↦ h.of_embedding e.symm.toEmbedding⟩

/-- An induced `k`-cycle in `G.induce s` yields an induced `k`-cycle in `G`. -/
theorem HasInducedCycle.of_induce {G : SimpleGraph V} {s : Set V} {k : ℕ}
    (h : (G.induce s).HasInducedCycle k) : G.HasInducedCycle k :=
  h.of_embedding (Embedding.induce s)

/-- `G.induce s` has an induced `k`-cycle iff some `f : cycleGraph k ↪g G` has range in `s`. -/
theorem hasInducedCycle_induce_iff {G : SimpleGraph V} {s : Set V} {k : ℕ} :
    (G.induce s).HasInducedCycle k ↔ ∃ f : cycleGraph k ↪g G, Set.range f ⊆ s := by
  refine ⟨fun ⟨g⟩ ↦ ⟨(Embedding.induce s).comp g, ?_⟩, fun ⟨f, hf⟩ ↦ ⟨{
    toFun := fun i ↦ ⟨f i, hf ⟨i, rfl⟩⟩
    inj' := fun i j hij ↦ f.injective (congrArg Subtype.val hij)
    map_rel_iff' := f.map_adj_iff }⟩⟩
  rintro _ ⟨i, rfl⟩; exact (g i).property

/-- Monotonicity of induced `k`-cycles with respect to inclusion of vertex subsets. -/
theorem HasInducedCycle.induce_mono {G : SimpleGraph V} {s t : Set V} {k : ℕ}
    (hst : s ⊆ t) (h : (G.induce s).HasInducedCycle k) : (G.induce t).HasInducedCycle k :=
  h.of_embedding (G.induceHomOfLE hst)

/-- Every cycle graph `cycleGraph k` contains itself as an induced `k`-cycle. -/
theorem HasInducedCycle.self (k : ℕ) : (cycleGraph k).HasInducedCycle k := ⟨Embedding.refl⟩

/-- If a finite graph `G` has an induced `k`-cycle, then `k ≤ Fintype.card V`. -/
theorem HasInducedCycle.card_le [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : G.HasInducedCycle k) : k ≤ Fintype.card V := by
  obtain ⟨f⟩ := h
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f f.injective

/-! ### 2. `{C₃, C₅}`-Free Graphs -/

/-- A graph `G` is **`{C₃, C₅}`-free** if it has neither an induced `3`-cycle nor `5`-cycle. -/
def IsC3C5Free (G : SimpleGraph V) : Prop := ¬ G.HasInducedCycle 3 ∧ ¬ G.HasInducedCycle 5

/-- Definitional expansion of `SimpleGraph.IsC3C5Free`. -/
theorem isC3C5Free_def (G : SimpleGraph V) :
    G.IsC3C5Free = (¬ G.HasInducedCycle 3 ∧ ¬ G.HasInducedCycle 5) := rfl

/-- Logical characterization of `SimpleGraph.IsC3C5Free`. -/
@[simp, grind =] theorem isC3C5Free_iff (G : SimpleGraph V) :
    G.IsC3C5Free ↔ ¬ G.HasInducedCycle 3 ∧ ¬ G.HasInducedCycle 5 := Iff.rfl

/-- Pulling back along an induced graph embedding preserves `{C₃, C₅}`-freeness. -/
theorem IsC3C5Free.of_embedding {G : SimpleGraph V} {H : SimpleGraph W}
    (h : H.IsC3C5Free) (f : G ↪g H) : G.IsC3C5Free :=
  ⟨fun h3 ↦ h.1 (h3.of_embedding f), fun h5 ↦ h.2 (h5.of_embedding f)⟩

/-- Graph isomorphisms preserve and reflect `{C₃, C₅}`-freeness. -/
theorem Iso.isC3C5Free_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsC3C5Free ↔ H.IsC3C5Free :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- Induced subgraphs of a `{C₃, C₅}`-free graph are `{C₃, C₅}`-free. -/
theorem IsC3C5Free.induce {G : SimpleGraph V} (h : G.IsC3C5Free) (s : Set V) :
    (G.induce s).IsC3C5Free := h.of_embedding (Embedding.induce s)

/-! ### 3. Explicit Tuple Characterizations and `CliqueFree 3` -/

private lemma twin_free_cycleGraph_three :
    ∀ i j : Fin 3, (∀ k : Fin 3, (cycleGraph 3).Adj i k ↔ (cycleGraph 3).Adj j k) → i = j := by
  decide

private lemma twin_free_cycleGraph_five :
    ∀ i j : Fin 5, (∀ k : Fin 5, (cycleGraph 5).Adj i k ↔ (cycleGraph 5).Adj j k) → i = j := by
  decide

/-- A simple graph has an induced `3`-cycle iff it contains a triangle `a ~ b ~ c ~ a`. -/
theorem hasInducedCycle_three_iff (G : SimpleGraph V) :
    G.HasInducedCycle 3 ↔ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a := by
  refine ⟨fun ⟨f⟩ ↦ ⟨f 0, f 1, f 2, f.map_adj_iff.mpr (by decide),
    f.map_adj_iff.mpr (by decide), f.map_adj_iff.mpr (by decide)⟩, ?_⟩
  rintro ⟨a, b, c, hab, hbc, hca⟩
  let f : Fin 3 → V | 0 => a | 1 => b | 2 => c
  have hadj : ∀ i j : Fin 3, G.Adj (f i) (f j) ↔ (cycleGraph 3).Adj i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [f, SimpleGraph.irrefl, hab, hab.symm, hbc, hbc.symm, hca, hca.symm,
        true_iff] <;> decide
  exact ⟨⟨⟨f, fun i j hij ↦ twin_free_cycleGraph_three i j fun k ↦ by
    rw [← hadj i k, ← hadj j k, hij]⟩, hadj _ _⟩⟩

/-- Having an induced `3`-cycle is equivalent to failing Mathlib's `SimpleGraph.CliqueFree 3`. -/
theorem hasInducedCycle_three_iff_not_cliqueFree (G : SimpleGraph V) :
    G.HasInducedCycle 3 ↔ ¬ G.CliqueFree 3 := by
  rw [hasInducedCycle_iff_isIndContained, cycleGraph_three_eq_top,
    top_isIndContained_iff_top_isContained, not_cliqueFree_iff_top_isContained]

/-- Triangle-freeness (`SimpleGraph.CliqueFree 3`) is equivalent to having no induced `3`-cycle. -/
theorem cliqueFree_three_iff_not_hasInducedCycle_three (G : SimpleGraph V) :
    G.CliqueFree 3 ↔ ¬ G.HasInducedCycle 3 := by
  rw [hasInducedCycle_three_iff_not_cliqueFree, not_not]

/-- A graph has an induced `5`-cycle iff five vertices have the five cycle edges and no chords
(distinctness is automatic since `cycleGraph 5` is twin-free). -/
theorem hasInducedCycle_five_iff (G : SimpleGraph V) :
    G.HasInducedCycle 5 ↔
      ∃ v₀ v₁ v₂ v₃ v₄ : V,
        G.Adj v₀ v₁ ∧ G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧ G.Adj v₃ v₄ ∧ G.Adj v₄ v₀ ∧
        ¬ G.Adj v₀ v₂ ∧ ¬ G.Adj v₀ v₃ ∧ ¬ G.Adj v₁ v₃ ∧ ¬ G.Adj v₁ v₄ ∧ ¬ G.Adj v₂ v₄ := by
  refine ⟨fun ⟨f⟩ ↦ ⟨f 0, f 1, f 2, f 3, f 4,
    f.map_adj_iff.mpr (by decide), f.map_adj_iff.mpr (by decide),
    f.map_adj_iff.mpr (by decide), f.map_adj_iff.mpr (by decide),
    f.map_adj_iff.mpr (by decide), mt f.map_adj_iff.mp (by decide),
    mt f.map_adj_iff.mp (by decide), mt f.map_adj_iff.mp (by decide),
    mt f.map_adj_iff.mp (by decide), mt f.map_adj_iff.mp (by decide)⟩, ?_⟩
  rintro ⟨v₀, v₁, v₂, v₃, v₄, h01, h12, h23, h34, h40, hn02, hn03, hn13, hn14, hn24⟩
  have hn20 : ¬ G.Adj v₂ v₀ := fun h ↦ hn02 h.symm
  have hn30 : ¬ G.Adj v₃ v₀ := fun h ↦ hn03 h.symm
  have hn31 : ¬ G.Adj v₃ v₁ := fun h ↦ hn13 h.symm
  have hn41 : ¬ G.Adj v₄ v₁ := fun h ↦ hn14 h.symm
  have hn42 : ¬ G.Adj v₄ v₂ := fun h ↦ hn24 h.symm
  let f : Fin 5 → V | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | 4 => v₄
  have hadj : ∀ i j : Fin 5, G.Adj (f i) (f j) ↔ (cycleGraph 5).Adj i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [f, SimpleGraph.irrefl, h01, h01.symm, h12, h12.symm, h23, h23.symm, h34,
        h34.symm, h40, h40.symm, hn02, hn20, hn03, hn30, hn13, hn31, hn14, hn41, hn24, hn42,
        true_iff, false_iff] <;> decide
  exact ⟨⟨⟨f, fun i j hij ↦ twin_free_cycleGraph_five i j fun k ↦ by
    rw [← hadj i k, ← hadj j k, hij]⟩, hadj _ _⟩⟩

/-- Direct tuple characterization of `SimpleGraph.IsC3C5Free`. -/
theorem isC3C5Free_iff_no_tuples (G : SimpleGraph V) :
    G.IsC3C5Free ↔
      (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) ∧
      (¬ ∃ v₀ v₁ v₂ v₃ v₄ : V,
        G.Adj v₀ v₁ ∧ G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧ G.Adj v₃ v₄ ∧ G.Adj v₄ v₀ ∧
        ¬ G.Adj v₀ v₂ ∧ ¬ G.Adj v₀ v₃ ∧ ¬ G.Adj v₁ v₃ ∧ ¬ G.Adj v₁ v₄ ∧ ¬ G.Adj v₂ v₄) :=
  and_congr (not_congr (hasInducedCycle_three_iff G)) (not_congr (hasInducedCycle_five_iff G))

/-- A `{C₃, C₅}`-free graph contains no triangle `a ~ b ~ c ~ a`. -/
theorem IsC3C5Free.not_triangle {G : SimpleGraph V} (h : G.IsC3C5Free) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) : ¬ G.Adj c a :=
  fun hca ↦ h.1 ((hasInducedCycle_three_iff G).mpr ⟨a, b, c, hab, hbc, hca⟩)

/-- A `{C₃, C₅}`-free graph contains no induced `5`-cycle tuple. -/
theorem IsC3C5Free.not_induced_c5 {G : SimpleGraph V} (h : G.IsC3C5Free) {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h40 : G.Adj v₄ v₀) (hn02 : ¬ G.Adj v₀ v₂) (hn03 : ¬ G.Adj v₀ v₃)
    (hn13 : ¬ G.Adj v₁ v₃) (hn14 : ¬ G.Adj v₁ v₄) (hn24 : ¬ G.Adj v₂ v₄) : False :=
  h.2 ((hasInducedCycle_five_iff G).mpr
    ⟨v₀, v₁, v₂, v₃, v₄, h01, h12, h23, h34, h40, hn02, hn03, hn13, hn14, hn24⟩)

/-- A `{C₃, C₅}`-free graph has no closed `5`-tuple of adjacent vertices even without chordlessness
(any chord yields a triangle). -/
theorem IsC3C5Free.not_five_cycle {G : SimpleGraph V} (h : G.IsC3C5Free) {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h40 : G.Adj v₄ v₀) : False :=
  h.not_induced_c5 h01 h12 h23 h34 h40
    (fun h02 ↦ h.not_triangle h01 h12 h02.symm) (fun h03 ↦ h.not_triangle h03 h34 h40)
    (fun h13 ↦ h.not_triangle h12 h23 h13.symm) (fun h14 ↦ h.not_triangle h14 h40 h01)
    (fun h24 ↦ h.not_triangle h23 h34 h24.symm)

/-- A graph is `{C₃, C₅}`-free iff it contains no closed walk of length `3` or `5`. -/
theorem isC3C5Free_iff_no_three_or_five_cycle (G : SimpleGraph V) :
    G.IsC3C5Free ↔
      (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) ∧
      (¬ ∃ v₀ v₁ v₂ v₃ v₄ : V,
        G.Adj v₀ v₁ ∧ G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧ G.Adj v₃ v₄ ∧ G.Adj v₄ v₀) :=
  ⟨fun h ↦ ⟨fun ⟨_, _, _, hab, hbc, hca⟩ ↦ h.not_triangle hab hbc hca,
    fun ⟨_, _, _, _, _, h01, h12, h23, h34, h40⟩ ↦ h.not_five_cycle h01 h12 h23 h34 h40⟩,
    fun ⟨h3, h5⟩ ↦ (isC3C5Free_iff_no_tuples G).mpr ⟨h3,
      fun ⟨v₀, v₁, v₂, v₃, v₄, h01, h12, h23, h34, h40, _⟩ ↦
        h5 ⟨v₀, v₁, v₂, v₃, v₄, h01, h12, h23, h34, h40⟩⟩⟩

/-! ### 4. Bipartite Bridge and Odd Cycles -/

/-- Every odd cycle `cycleGraph (2 * m + 3)` fails to be bipartite (`2`-colorable). -/
theorem not_isBipartite_cycleGraph_odd (m : ℕ) : ¬ (cycleGraph (2 * m + 3)).IsBipartite := by
  rintro ⟨c⟩
  have hparity : ∀ k (hk : k < 2 * m + 3),
      (c ⟨k, hk⟩).val = if k % 2 = 0 then (c 0).val else 1 - (c 0).val := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : k < 2 * m + 3 := Nat.lt_of_succ_lt hk
      have hadj : (cycleGraph (2 * m + 3)).Adj ⟨k, hk'⟩ ⟨k + 1, hk⟩ := by
        rw [cycleGraph_adj']; right
        rw [Fin.sub_val_of_le (show (⟨k, hk'⟩ : Fin (2 * m + 3)) ≤ ⟨k + 1, hk⟩ from Nat.le_succ k)]
        simp
      have hne : (c ⟨k, hk'⟩).val ≠ (c ⟨k + 1, hk⟩).val := fun h ↦ c.valid hadj (Fin.ext h)
      have hk0 := ih hk'; have := (c 0).isLt; have := (c ⟨k + 1, hk⟩).isLt
      split_ifs at hk0 ⊢ <;> omega
  have hlast := hparity (2 * m + 2) (by omega)
  have hmod : (2 * m + 2) % 2 = 0 := by omega
  simp only [hmod, ↓reduceIte] at hlast
  have hadj0 : (cycleGraph (2 * m + 3)).Adj 0 ⟨2 * m + 2, by omega⟩ := by
    rw [cycleGraph_adj']; left
    rw [Fin.coe_sub_iff_lt.mpr (show (0 : Fin (2 * m + 3)) < ⟨2 * m + 2, by omega⟩ from by
      simp [Fin.lt_def])]
    simp
  exact c.valid hadj0 (Fin.ext hlast.symm)

/-- Every even cycle `cycleGraph (2 * m)` is bipartite (`2`-colorable). -/
theorem isBipartite_cycleGraph_even (m : ℕ) : (cycleGraph (2 * m)).IsBipartite := by
  cases m with
  | zero => rw [Nat.mul_zero, cycleGraph_zero_eq_bot]; exact IsBipartite.bot (Fin 0)
  | succ m =>
    refine ⟨⟨fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩, fun {u v} huv heq ↦ ?_⟩⟩
    have hmod : u.val % 2 = v.val % 2 := congrArg Fin.val heq
    have step : ∀ a b : Fin (2 * (m + 1)), (a - b).val = 1 → a.val % 2 ≠ b.val % 2 := by
      intro a b h
      rcases le_or_gt b a with hle | hlt
      · rw [Fin.sub_val_of_le hle] at h; omega
      · rw [Fin.coe_sub_iff_lt.mpr hlt] at h; have := a.isLt; have := b.isLt; omega
    rcases cycleGraph_adj'.mp huv with h | h
    · exact step u v h hmod
    · exact step v u h hmod.symm

/-- A `2`-colorable graph contains no odd induced cycle `cycleGraph (2 * m + 3)`. -/
theorem Colorable.not_hasInducedCycle_odd {G : SimpleGraph V} (h : G.Colorable 2) (m : ℕ) :
    ¬ G.HasInducedCycle (2 * m + 3) := by
  obtain ⟨c⟩ := h; rintro ⟨f⟩; exact not_isBipartite_cycleGraph_odd m ⟨c.comp f.toHom⟩

/-- Every `2`-colorable graph is `{C₃, C₅}`-free. -/
theorem Colorable.isC3C5Free {G : SimpleGraph V} (h : G.Colorable 2) : G.IsC3C5Free :=
  ⟨h.not_hasInducedCycle_odd 0, h.not_hasInducedCycle_odd 1⟩

/-- Every bipartite graph is `{C₃, C₅}`-free. -/
theorem IsBipartite.isC3C5Free {G : SimpleGraph V} (h : G.IsBipartite) : G.IsC3C5Free :=
  Colorable.isC3C5Free h

/-- A `Fin 2`-coloring of `G` witnesses that `G` is `{C₃, C₅}`-free. -/
theorem Coloring.isC3C5Free {G : SimpleGraph V} (c : G.Coloring (Fin 2)) : G.IsC3C5Free :=
  Colorable.isC3C5Free ⟨c⟩

/-- A `Bool`-coloring of `G` witnesses that `G` is `{C₃, C₅}`-free. -/
theorem Coloring.isC3C5Free_bool {G : SimpleGraph V} (c : G.Coloring Bool) : G.IsC3C5Free :=
  Colorable.isC3C5Free ⟨⟨fun v ↦ if c v then 1 else 0, fun {u v} h heq ↦ c.valid h <| by
    cases hcu : c u <;> cases hcv : c v <;> simp_all⟩⟩

/-! ### 5. Decidability on Finite Graphs -/

/-- Decidability of containing an induced `3`-cycle on a finite graph with decidable adjacency. -/
instance decidableHasInducedCycleThree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Decidable (G.HasInducedCycle 3) := decidable_of_iff' _ (hasInducedCycle_three_iff G)

/-- Decidability of containing an induced `5`-cycle on a finite graph with decidable adjacency. -/
instance decidableHasInducedCycleFive [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Decidable (G.HasInducedCycle 5) := decidable_of_iff' _ (hasInducedCycle_five_iff G)

/-- Decidability of `{C₃, C₅}`-freeness on a finite graph with decidable adjacency. -/
instance decidableIsC3C5Free [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Decidable G.IsC3C5Free := decidable_of_iff' _ (isC3C5Free_iff G)

/-! ### 6. Base Cases, Cycle Classification, and Strict Separation Witnesses -/

/-- For every `k ≥ 2`, the empty graph `⊥` has no induced `k`-cycle. -/
theorem not_hasInducedCycle_bot_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    ¬ (⊥ : SimpleGraph V).HasInducedCycle k := by
  rintro ⟨f⟩
  have hadj : (cycleGraph k).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    rw [cycleGraph_adj']; right
    rw [Fin.sub_val_of_le (show (⟨0, by omega⟩ : Fin k) ≤ ⟨1, by omega⟩ from Nat.zero_le 1)]; rfl
  exact f.map_adj_iff.mpr hadj

/-- The empty graph `⊥` on any vertex type is `{C₃, C₅}`-free. -/
theorem isC3C5Free_bot : (⊥ : SimpleGraph V).IsC3C5Free :=
  ⟨not_hasInducedCycle_bot_of_two_le (by omega), not_hasInducedCycle_bot_of_two_le (by omega)⟩

private lemma cycleGraph_adj_step {n : ℕ} {u v : Fin n} (huv : (cycleGraph n).Adj u v) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (n : ℤ) ∣ ((v.val : ℤ) - u.val - s) := by
  rcases cycleGraph_adj'.mp huv with h | h
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rcases le_or_gt v u with hle | hlt
    · rw [Fin.sub_val_of_le hle] at h; exact ⟨0, by omega⟩
    · rw [Fin.coe_sub_iff_lt.mpr hlt] at h; have := u.isLt; have := v.isLt; exact ⟨1, by omega⟩
  · refine ⟨1, Or.inl rfl, ?_⟩
    rcases le_or_gt u v with hle | hlt
    · rw [Fin.sub_val_of_le hle] at h; exact ⟨0, by omega⟩
    · rw [Fin.coe_sub_iff_lt.mpr hlt] at h; have := u.isLt; have := v.isLt; exact ⟨-1, by omega⟩

private lemma dvd_abs_sum_contradiction {n : ℕ} {s : ℤ}
    (hdvd : (n : ℤ) ∣ s) (hne : s ≠ 0) (hlt : s.natAbs < n) : False :=
  Nat.not_le_of_gt hlt (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.ofNat_dvd_left.mp hdvd))

/-- The cycle graph `cycleGraph n` contains an induced `3`-cycle if and only if `n = 3`. -/
theorem hasInducedCycle_three_cycleGraph_iff (n : ℕ) :
    (cycleGraph n).HasInducedCycle 3 ↔ n = 3 := by
  refine ⟨fun h ↦ ?_, fun hn ↦ hn ▸ .self 3⟩
  have hge : 3 ≤ n := by simpa only [Fintype.card_fin] using h.card_le
  by_contra hne
  obtain ⟨a, b, c, hab, hbc, hca⟩ := (hasInducedCycle_three_iff _).mp h
  obtain ⟨s₁, hs₁, hd₁⟩ := cycleGraph_adj_step hab; obtain ⟨s₂, hs₂, hd₂⟩ := cycleGraph_adj_step hbc
  obtain ⟨s₃, hs₃, hd₃⟩ := cycleGraph_adj_step hca
  have hsum : (n : ℤ) ∣ -(s₁ + s₂ + s₃) := by
    have hadd := dvd_add (dvd_add hd₁ hd₂) hd₃
    rwa [show ((b.val : ℤ) - a.val - s₁) + ((c.val : ℤ) - b.val - s₂) +
      ((a.val : ℤ) - c.val - s₃) = -(s₁ + s₂ + s₃) by omega] at hadd
  exact dvd_abs_sum_contradiction (dvd_neg.mp hsum) (by omega) (by omega)

/-- The cycle graph `cycleGraph n` contains an induced `5`-cycle if and only if `n = 5`. -/
theorem hasInducedCycle_five_cycleGraph_iff (n : ℕ) : (cycleGraph n).HasInducedCycle 5 ↔ n = 5 := by
  refine ⟨fun h ↦ ?_, fun hn ↦ hn ▸ .self 5⟩
  have hge : 5 ≤ n := by simpa only [Fintype.card_fin] using h.card_le
  by_contra hne
  obtain ⟨v₀, v₁, v₂, v₃, v₄, h01, h12, h23, h34, h40, _⟩ := (hasInducedCycle_five_iff _).mp h
  obtain ⟨s₁, hs₁, hd₁⟩ := cycleGraph_adj_step h01; obtain ⟨s₂, hs₂, hd₂⟩ := cycleGraph_adj_step h12
  obtain ⟨s₃, hs₃, hd₃⟩ := cycleGraph_adj_step h23; obtain ⟨s₄, hs₄, hd₄⟩ := cycleGraph_adj_step h34
  obtain ⟨s₅, hs₅, hd₅⟩ := cycleGraph_adj_step h40
  have hsum : (n : ℤ) ∣ -(s₁ + s₂ + s₃ + s₄ + s₅) := by
    have hadd := dvd_add (dvd_add (dvd_add (dvd_add hd₁ hd₂) hd₃) hd₄) hd₅
    rwa [show ((v₁.val : ℤ) - v₀.val - s₁) + ((v₂.val : ℤ) - v₁.val - s₂) +
      ((v₃.val : ℤ) - v₂.val - s₃) + ((v₄.val : ℤ) - v₃.val - s₄) +
      ((v₀.val : ℤ) - v₄.val - s₅) = -(s₁ + s₂ + s₃ + s₄ + s₅) by omega] at hadd
  exact dvd_abs_sum_contradiction (dvd_neg.mp hsum) (by omega) (by omega)

/-- The cycle graph `cycleGraph n` is `{C₃, C₅}`-free if and only if `n ≠ 3` and `n ≠ 5`. -/
theorem isC3C5Free_cycleGraph_iff (n : ℕ) : (cycleGraph n).IsC3C5Free ↔ n ≠ 3 ∧ n ≠ 5 := by
  rw [isC3C5Free_iff, hasInducedCycle_three_cycleGraph_iff, hasInducedCycle_five_cycleGraph_iff]

/-- The `4`-cycle `cycleGraph 4` is `{C₃, C₅}`-free. -/
theorem isC3C5Free_cycleGraph_four : (cycleGraph 4).IsC3C5Free :=
  (isC3C5Free_cycleGraph_iff 4).mpr (by decide)

/-- The `6`-cycle `cycleGraph 6` is `{C₃, C₅}`-free. -/
theorem isC3C5Free_cycleGraph_six : (cycleGraph 6).IsC3C5Free :=
  (isC3C5Free_cycleGraph_iff 6).mpr (by decide)

/-- The `7`-cycle `cycleGraph 7` is `{C₃, C₅}`-free. -/
theorem isC3C5Free_cycleGraph_seven : (cycleGraph 7).IsC3C5Free :=
  (isC3C5Free_cycleGraph_iff 7).mpr (by decide)

/-- The `3`-cycle `cycleGraph 3` is not `{C₃, C₅}`-free. -/
theorem not_isC3C5Free_cycleGraph_three : ¬ (cycleGraph 3).IsC3C5Free := fun h ↦ h.1 (.self 3)

/-- The `5`-cycle `cycleGraph 5` is not `{C₃, C₅}`-free. -/
theorem not_isC3C5Free_cycleGraph_five : ¬ (cycleGraph 5).IsC3C5Free := fun h ↦ h.2 (.self 5)

/-- Every complete graph `completeGraph (Fin n)` with `n ≥ 3` is not `{C₃, C₅}`-free. -/
theorem not_isC3C5Free_completeGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ¬ (completeGraph (Fin n)).IsC3C5Free := fun h ↦
  h.not_triangle (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩) (c := ⟨2, by omega⟩)
    (by simp) (by simp) (by simp)

/-- The complete graph `completeGraph (Fin 4)` is not `{C₃, C₅}`-free. -/
theorem not_isC3C5Free_completeGraph_fin4 : ¬ (completeGraph (Fin 4)).IsC3C5Free :=
  not_isC3C5Free_completeGraph_of_three_le (by omega)

/-- The `7`-cycle `cycleGraph 7` is not bipartite. -/
theorem not_isBipartite_cycleGraph_seven : ¬ (cycleGraph 7).IsBipartite :=
  not_isBipartite_cycleGraph_odd 2

/-- Strict separation witness: `cycleGraph 7` is nontrivial, nonempty, `{C₃, C₅}`-free, and not
bipartite. -/
theorem exists_nontrivial_isC3C5Free_not_isBipartite :
    ∃ G : SimpleGraph (Fin 7), Nontrivial (Fin 7) ∧ G ≠ ⊥ ∧ G.IsC3C5Free ∧ ¬ G.IsBipartite :=
  ⟨cycleGraph 7, inferInstance, fun hbot ↦ by
    have h01 : (cycleGraph 7).Adj 0 1 := by decide
    rw [hbot] at h01; exact h01, isC3C5Free_cycleGraph_seven, not_isBipartite_cycleGraph_seven⟩

end SimpleGraph
