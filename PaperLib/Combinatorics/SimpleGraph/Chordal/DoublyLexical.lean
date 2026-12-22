module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Chordal Bipartite Graphs and Doubly Lexical Orderings

This module develops the theory of chordal bipartite graphs and Lubiw's doubly lexical matrix
ordering theorem on canonical `SimpleGraph` carriers under standard Lean axioms:

1. **Chordal bipartite graphs (`SimpleGraph.IsChordalBipartite`)**: bipartite simple graphs in
   which no simple cycle of length at least `6` is chordless, together with induced-subgraph
   heredity, isomorphism invariance, induced cycle-graph exclusion, acyclicity and complete
   bipartite closure, and benchmark witnesses on `cycleGraph 4` and `cycleGraph 6`.
2. **$\Gamma$-submatrices and doubly lexical binary matrices (`SimpleGraph.HasGammaSubmatrix`,
   `SimpleGraph.IsDoublyLexical`)**: Lubiw's existence theorem
   (`SimpleGraph.exists_isDoublyLexical_reindex`) showing that every finite binary relation admits
   row and column indexings whose matrix is doubly lexical.
3. **Lubiw's staircase lemma and $\Gamma$-free characterization
   (`SimpleGraph.exists_cycle_of_isDoublyLexical_of_hasGammaSubmatrix`,
   `SimpleGraph.not_hasGammaSubmatrix_of_isDoublyLexical`,
   `SimpleGraph.isChordalBipartite_iff_exists_not_hasGammaSubmatrix`)**: in any bipartite graph,
   a $\Gamma$-submatrix inside a doubly lexical biadjacency matrix produces a chordless even cycle
   of length at least `6`, yielding the $\Gamma$-free biadjacency characterization of finite
   chordal bipartite graphs (Anstee–Farber 1984; Hoffman–Kolen–Sakarovitch 1985; Lubiw 1987;
   Brandstädt–Le–Spinrad 1999).

## Main declarations

- `SimpleGraph.IsChordalBipartite`, `SimpleGraph.isChordalBipartite_iff_exists_isChord`,
  `SimpleGraph.isChordalBipartite_iff_forall_isEmpty_cycleGraph_embedding`,
  `SimpleGraph.Embedding.isChordalBipartite`, `SimpleGraph.IsChordalBipartite.induce`,
  `SimpleGraph.Iso.isChordalBipartite_iff`, `SimpleGraph.IsAcyclic.isChordalBipartite`,
  `SimpleGraph.isChordalBipartite_bot`, `SimpleGraph.IsChordalBipartite.completeBipartiteGraph`,
  `SimpleGraph.isChordalBipartite_cycleGraph_four`,
  `SimpleGraph.not_isChordalBipartite_cycleGraph_six`
- `SimpleGraph.HasGammaSubmatrix`, `SimpleGraph.IsDoublyLexical`,
  `SimpleGraph.IsDoublyLexical.transpose`, `SimpleGraph.exists_isDoublyLexical_reindex`
- `SimpleGraph.exists_cycle_of_isDoublyLexical_of_hasGammaSubmatrix`,
  `SimpleGraph.not_hasGammaSubmatrix_of_isDoublyLexical`,
  `SimpleGraph.isChordalBipartite_of_not_hasGammaSubmatrix`,
  `SimpleGraph.isChordalBipartite_iff_exists_not_hasGammaSubmatrix`

## References

* Ákos Dúcz, Anna Gujgiczer, *Domination and packing in graphs*, arXiv:2602.18402 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section ChordalBipartite

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G` is chordal bipartite if `G` is bipartite and no simple cycle of length at
least `6` in `G` is chordless. -/
def IsChordalBipartite (G : SimpleGraph V) : Prop :=
  G.IsBipartite ∧ ∀ ⦃u : V⦄ ⦃c : G.Walk u u⦄, c.IsCycle → 6 ≤ c.length → ¬ c.IsChordless

lemma isChordalBipartite_def (G : SimpleGraph V) :
    G.IsChordalBipartite =
      (G.IsBipartite ∧ ∀ ⦃u : V⦄ ⦃c : G.Walk u u⦄, c.IsCycle → 6 ≤ c.length → ¬ c.IsChordless) :=
  by rfl

/-- Logical characterization of `SimpleGraph.IsChordalBipartite`. -/
@[grind =]
theorem isChordalBipartite_iff :
    G.IsChordalBipartite ↔
      G.IsBipartite ∧ ∀ ⦃u : V⦄ ⦃c : G.Walk u u⦄, c.IsCycle → 6 ≤ c.length → ¬ c.IsChordless :=
  by rfl

/-- A simple graph `G` is chordal bipartite if and only if `G` is bipartite and every simple cycle
of length at least `6` in `G` possesses a chord. -/
theorem isChordalBipartite_iff_exists_isChord :
    G.IsChordalBipartite ↔
      G.IsBipartite ∧ ∀ ⦃u : V⦄ ⦃c : G.Walk u u⦄, c.IsCycle → 6 ≤ c.length → ∃ e, c.IsChord e := by
  simp only [isChordalBipartite_iff, Walk.IsChordless, not_forall, Classical.not_not]

/-- Every chordal bipartite graph is bipartite. -/
theorem IsChordalBipartite.isBipartite (hG : G.IsChordalBipartite) : G.IsBipartite :=
  hG.1

/-- In a chordal bipartite graph, no simple cycle of length at least `6` is chordless. -/
theorem IsChordalBipartite.not_isChordless (hG : G.IsChordalBipartite) {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hlen : 6 ≤ c.length) : ¬ c.IsChordless :=
  hG.2 hc hlen

/-- Pulling back along an induced graph embedding `G ↪g H` preserves chordal bipartiteness. -/
theorem Embedding.isChordalBipartite (f : G ↪g H) (hH : H.IsChordalBipartite) :
    G.IsChordalBipartite := by
  rcases hH with ⟨⟨c⟩, hcyc⟩
  refine ⟨⟨c.comp f.toHom⟩, fun u p hp hlen hpcl ↦ ?_⟩
  have hp' : (p.map f.toHom).IsCycle := hp.map f.injective
  have hlen' : 6 ≤ (p.map f.toHom).length := by simpa using hlen
  exact hcyc hp' hlen' ((Walk.isChordless_map_iff).2 hpcl)

/-- Chordal bipartiteness is hereditary: every induced subgraph `G.induce S` of a chordal bipartite
graph `G` is chordal bipartite. -/
theorem IsChordalBipartite.induce (hG : G.IsChordalBipartite) (S : Set V) :
    (G.induce S).IsChordalBipartite :=
  (Embedding.induce S).isChordalBipartite hG

/-- Chordal bipartiteness is invariant under graph isomorphism. -/
theorem Iso.isChordalBipartite_iff (e : G ≃g H) :
    G.IsChordalBipartite ↔ H.IsChordalBipartite :=
  ⟨e.symm.toEmbedding.isChordalBipartite, e.toEmbedding.isChordalBipartite⟩

/-- Every acyclic simple graph (forest) is chordal bipartite. -/
theorem IsAcyclic.isChordalBipartite (hG : G.IsAcyclic) : G.IsChordalBipartite :=
  ⟨hG.isBipartite, fun _ _ hc _ _ ↦ hG _ hc⟩

/-- The edgeless simple graph `⊥` on any vertex type is chordal bipartite. -/
@[simp]
theorem isChordalBipartite_bot : (⊥ : SimpleGraph V).IsChordalBipartite :=
  isAcyclic_bot.isChordalBipartite

private def embeddingCycleGraphOfIsChordless {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hcl : c.IsChordless) : cycleGraph c.length ↪g G where
  toFun i := c.getVert i.val
  inj' i j hij := Fin.ext <| hc.getVert_injOn' i.isLt j.isLt hij
  map_rel_iff' {i j} := by
    have h3 : 3 ≤ c.length := hc.three_le_length
    have key {a b : Fin c.length} (hab : (b - a).val = 1) : G.Adj (c.getVert a) (c.getVert b) := by
      rcases Nat.lt_or_ge b.val a.val with hlt | hge
      · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)] at hab
        rw [show a.val = c.length - 1 by omega, show b.val = 0 by omega, Walk.getVert_zero]
        exact c.adj_penultimate hc.not_nil
      · rw [Fin.sub_val_of_le (Fin.le_def.mpr hge)] at hab
        exact (show b.val = a.val + 1 by omega) ▸ c.adj_getVert_succ a.isLt
    refine ⟨fun hadj ↦ ?_, fun hcg ↦ (cycleGraph_adj'.mp hcg).elim (fun h ↦ (key h).symm) key⟩
    obtain ⟨k, hk, heq⟩ := c.mk_mem_edges_iff_exists.mp
      (hcl.mem_edges (c.getVert_mem_support i.val) (c.getVert_mem_support j.val) hadj)
    have step {a b : Fin c.length} (ha : c.getVert k = c.getVert a.val)
        (hb : c.getVert (k + 1) = c.getVert b.val) : (b - a).val = 1 := by
      have hka : k = a.val := hc.getVert_injOn' hk a.isLt ha
      rw [hka] at hb
      by_cases hlast : a.val + 1 = c.length
      · rw [hlast, c.getVert_length] at hb
        have hb0 : 0 = b.val :=
          hc.getVert_injOn' (Set.mem_Iio.mpr (by omega)) b.isLt (c.getVert_zero.trans hb)
        rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))]; omega
      · have hb1 : a.val + 1 = b.val :=
          hc.getVert_injOn' (Set.mem_Iio.mpr (lt_of_le_of_ne a.isLt hlast)) b.isLt hb
        rw [Fin.sub_val_of_le (Fin.le_def.mpr (by omega))]; omega
    exact cycleGraph_adj'.mpr ((Sym2.eq_iff.mp heq).elim
      (fun ⟨hi, hj⟩ ↦ .inr (step hi hj)) (fun ⟨hj, hi⟩ ↦ .inl (step hj hi)))

/-- A simple graph `G` is chordal bipartite if and only if `G` is bipartite and for every integer
`m ≥ 6`, there is no induced graph embedding of `cycleGraph m` into `G`. -/
theorem isChordalBipartite_iff_forall_isEmpty_cycleGraph_embedding :
    G.IsChordalBipartite ↔
      G.IsBipartite ∧ ∀ m : ℕ, 6 ≤ m → IsEmpty (cycleGraph m ↪g G) := by
  rw [isChordalBipartite_iff]
  refine and_congr_right fun _ ↦ ⟨fun h m hm ↦ ⟨fun f ↦ ?_⟩, fun h u c hc hlen hcl ↦ ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    have hc : ((cycleGraph.cycle k).map f.toHom).IsCycle :=
      cycleGraph.isCycle_cycle.map f.injective
    have hlen : 6 ≤ ((cycleGraph.cycle k).map f.toHom).length := by simpa using hm
    exact h hc hlen ((Walk.isChordless_map_iff).2 cycleGraph.isEulerian_cycle.isChordless)
  · exact (h c.length hlen).false (embeddingCycleGraphOfIsChordless hc hcl)

/-- Every complete bipartite graph `completeBipartiteGraph V W` is chordal bipartite. -/
protected theorem IsChordalBipartite.completeBipartiteGraph (V W : Type*) :
    (completeBipartiteGraph V W).IsChordalBipartite := by
  rw [isChordalBipartite_iff_forall_isEmpty_cycleGraph_embedding]
  refine ⟨IsBipartite.completeBipartiteGraph V W, fun m hm ↦ ⟨fun f ↦ ?_⟩⟩
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 6 := ⟨m - 6, by omega⟩
  have h01 : (cycleGraph (d + 6)).Adj 0 1 := by
    simpa using TauCeti.cycleGraph_adj_add_one (m := d + 6) (by omega) 0
  have h12 : (cycleGraph (d + 6)).Adj 1 2 := by
    have h := TauCeti.cycleGraph_adj_add_one (m := d + 6) (by omega) 1
    have heq : (1 : Fin (d + 6)) + 1 = 2 := by
      ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < d + 6)]
    rwa [heq] at h
  have h23 : (cycleGraph (d + 6)).Adj 2 3 := by
    have h := TauCeti.cycleGraph_adj_add_one (m := d + 6) (by omega) 2
    have heq : (2 : Fin (d + 6)) + 1 = 3 := by
      ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 3 < d + 6)]
    rwa [heq] at h
  have ha01 := f.map_adj_iff.2 h01
  have ha12 := f.map_adj_iff.2 h12
  have ha23 := f.map_adj_iff.2 h23
  have hadj03 : (completeBipartiteGraph V W).Adj (f 0) (f 3) := by
    rcases h0 : f 0 with v0 | w0 <;> rcases h1 : f 1 with v1 | w1 <;>
      rcases h2 : f 2 with v2 | w2 <;> rcases h3 : f 3 with v3 | w3 <;>
      simp_all [completeBipartiteGraph_adj]
  have hcg03 : (cycleGraph (d + 6)).Adj 0 3 := f.map_adj_iff.1 hadj03
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hcg03 with h1 | h2
  · have hval := congrArg Fin.val h1
    simp [Nat.mod_eq_of_lt (by omega : 3 < d + 6),
      Nat.mod_eq_of_lt (by omega : 1 < d + 6)] at hval
  · have hval := congrArg Fin.val h2
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 3 < d + 6),
      Nat.mod_eq_of_lt (by omega : 1 < d + 6),
      Nat.mod_eq_of_lt (by omega : 4 < d + 6)] at hval

/-- The `4`-vertex cycle graph `cycleGraph 4` is chordal bipartite. -/
theorem isChordalBipartite_cycleGraph_four : (cycleGraph 4).IsChordalBipartite := by
  rw [isChordalBipartite_iff_forall_isEmpty_cycleGraph_embedding]
  refine ⟨⟨Coloring.mk (fun i : Fin 4 ↦ (⟨i.val % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2)) ?_⟩,
    fun m hm ↦ ⟨fun f ↦ ?_⟩⟩
  · intro u v hadj; revert u v hadj; decide
  · have hcard := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_fin] at hcard
    omega

/-- The `6`-vertex cycle graph `cycleGraph 6` is not chordal bipartite. -/
theorem not_isChordalBipartite_cycleGraph_six : ¬ (cycleGraph 6).IsChordalBipartite := by
  rw [isChordalBipartite_iff_forall_isEmpty_cycleGraph_embedding]
  intro ⟨_, h⟩
  exact (h 6 le_rfl).false Embedding.refl

end ChordalBipartite

section DoublyLexical

/-- A binary matrix `M : Fin m → Fin n → Bool` contains a $\Gamma$-submatrix if there exist row
indices `i₁ < i₂` and column indices `j₁ < j₂` with `M i₁ j₁ = true`, `M i₁ j₂ = true`,
`M i₂ j₁ = true`, and `M i₂ j₂ = false`. -/
def HasGammaSubmatrix {m n : ℕ} (M : Fin m → Fin n → Bool) : Prop :=
  ∃ (i₁ i₂ : Fin m) (j₁ j₂ : Fin n),
    i₁ < i₂ ∧ j₁ < j₂ ∧ M i₁ j₁ = true ∧ M i₁ j₂ = true ∧ M i₂ j₁ = true ∧ M i₂ j₂ = false

lemma hasGammaSubmatrix_def {m n : ℕ} (M : Fin m → Fin n → Bool) :
    HasGammaSubmatrix M =
      ∃ (i₁ i₂ : Fin m) (j₁ j₂ : Fin n),
        i₁ < i₂ ∧ j₁ < j₂ ∧
          M i₁ j₁ = true ∧ M i₁ j₂ = true ∧ M i₂ j₁ = true ∧ M i₂ j₂ = false := by rfl

@[simp, grind =]
theorem hasGammaSubmatrix_iff {m n : ℕ} {M : Fin m → Fin n → Bool} :
    HasGammaSubmatrix M ↔
      ∃ (i₁ i₂ : Fin m) (j₁ j₂ : Fin n),
        i₁ < i₂ ∧ j₁ < j₂ ∧
          M i₁ j₁ = true ∧ M i₁ j₂ = true ∧ M i₂ j₁ = true ∧ M i₂ j₂ = false :=
  by rfl

/-- A binary matrix `M : Fin m → Fin n → Bool` is doubly lexical (Lubiw 1987) if both its rows and
its columns are ordered non-decreasingly with respect to right-to-left (co-lexicographic)
comparison: whenever two rows `i₁ < i₂` differ, at the largest column `j₀` where they differ one
has `M i₁ j₀ = false` and `M i₂ j₀ = true`, and symmetrically for any two differing columns
`j₁ < j₂`. -/
def IsDoublyLexical {m n : ℕ} (M : Fin m → Fin n → Bool) : Prop :=
  (∀ i₁ i₂ : Fin m, i₁ < i₂ → (∃ j : Fin n, M i₁ j ≠ M i₂ j) →
    ∃ j₀ : Fin n, M i₁ j₀ = false ∧ M i₂ j₀ = true ∧ ∀ j : Fin n, j₀ < j → M i₁ j = M i₂ j) ∧
  (∀ j₁ j₂ : Fin n, j₁ < j₂ → (∃ i : Fin m, M i j₁ ≠ M i j₂) →
    ∃ i₀ : Fin m, M i₀ j₁ = false ∧ M i₀ j₂ = true ∧ ∀ i : Fin m, i₀ < i → M i j₁ = M i j₂)

lemma isDoublyLexical_def {m n : ℕ} (M : Fin m → Fin n → Bool) :
    IsDoublyLexical M =
      ((∀ i₁ i₂ : Fin m, i₁ < i₂ → (∃ j : Fin n, M i₁ j ≠ M i₂ j) →
        ∃ j₀ : Fin n, M i₁ j₀ = false ∧ M i₂ j₀ = true ∧ ∀ j : Fin n, j₀ < j → M i₁ j = M i₂ j) ∧
      (∀ j₁ j₂ : Fin n, j₁ < j₂ → (∃ i : Fin m, M i j₁ ≠ M i j₂) →
        ∃ i₀ : Fin m, M i₀ j₁ = false ∧ M i₀ j₂ = true ∧
          ∀ i : Fin m, i₀ < i → M i j₁ = M i j₂)) := by rfl

@[simp, grind =]
theorem isDoublyLexical_iff {m n : ℕ} {M : Fin m → Fin n → Bool} :
    IsDoublyLexical M ↔
      (∀ i₁ i₂ : Fin m, i₁ < i₂ → (∃ j : Fin n, M i₁ j ≠ M i₂ j) →
        ∃ j₀ : Fin n, M i₁ j₀ = false ∧ M i₂ j₀ = true ∧ ∀ j : Fin n, j₀ < j → M i₁ j = M i₂ j) ∧
      (∀ j₁ j₂ : Fin n, j₁ < j₂ → (∃ i : Fin m, M i j₁ ≠ M i j₂) →
        ∃ i₀ : Fin m, M i₀ j₁ = false ∧ M i₀ j₂ = true ∧
          ∀ i : Fin m, i₀ < i → M i j₁ = M i j₂) :=
  by rfl

/-- Doubly lexical ordering is symmetric under matrix transposition. -/
theorem IsDoublyLexical.transpose {m n : ℕ} {M : Fin m → Fin n → Bool}
    (hM : IsDoublyLexical M) : IsDoublyLexical (fun j i ↦ M i j) :=
  ⟨hM.2, hM.1⟩

private def dlexCellWeight (m n : ℕ) (i : Fin m) (j : Fin n) : ℕ :=
  (m + n + 2) ^ ((i.val + 1) * (j.val + 1))

private def dlexMatrixWeight {m n : ℕ} (M : Fin m → Fin n → Bool) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin n, if M i j then dlexCellWeight m n i j else 0

private lemma dlexMatrixWeight_transpose {m n : ℕ} (M : Fin m → Fin n → Bool) :
    dlexMatrixWeight (fun j i ↦ M i j) = dlexMatrixWeight M := by
  rw [dlexMatrixWeight, dlexMatrixWeight, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hbase : n + m + 2 = m + n + 2 := by omega
  have hexp : (j.val + 1) * (i.val + 1) = (i.val + 1) * (j.val + 1) := Nat.mul_comm _ _
  simp only [dlexCellWeight, hbase, hexp]

private lemma dlexCellWeight_dom {m n : ℕ} {i₁ i₂ : Fin m} (hi : i₁ < i₂) (j₀ : Fin n) :
    dlexCellWeight m n i₁ j₀ +
      ∑ j ∈ Finset.univ.filter (· < j₀), dlexCellWeight m n i₂ j <
        dlexCellWeight m n i₂ j₀ := by
  set B : ℕ := m + n + 2
  set E : ℕ := (i₂.val + 1) * (j₀.val + 1)
  have hB : 0 < B := by omega
  have hE : 1 ≤ E := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hi_le : (i₁.val + 1) * (j₀.val + 1) ≤ E - 1 := by
    have hlt : i₁.val + 1 ≤ i₂.val := hi
    have hmul : (i₁.val + 1) * (j₀.val + 1) + (j₀.val + 1) ≤ E := by
      calc (i₁.val + 1) * (j₀.val + 1) + (j₀.val + 1)
          = (i₁.val + 1 + 1) * (j₀.val + 1) := (Nat.succ_mul (i₁.val + 1) (j₀.val + 1)).symm
        _ ≤ (i₂.val + 1) * (j₀.val + 1) := Nat.mul_le_mul_right _ (Nat.succ_le_succ hlt)
    omega
  have hw1 : dlexCellWeight m n i₁ j₀ ≤ B ^ (E - 1) :=
    Nat.pow_le_pow_right hB hi_le
  have hw_lt : ∀ j ∈ Finset.univ.filter (· < j₀), dlexCellWeight m n i₂ j ≤ B ^ (E - 1) := by
    intro j hj
    have hjlt : j.val + 1 ≤ j₀.val := (Finset.mem_filter.mp hj).2
    have hmul : (i₂.val + 1) * (j.val + 1) + (i₂.val + 1) ≤ E := by
      calc (i₂.val + 1) * (j.val + 1) + (i₂.val + 1)
          = (i₂.val + 1) * (j.val + 1 + 1) := (Nat.mul_succ (i₂.val + 1) (j.val + 1)).symm
        _ ≤ (i₂.val + 1) * (j₀.val + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ hjlt)
    exact Nat.pow_le_pow_right hB (by omega)
  have hcard : (Finset.univ.filter (· < j₀)).card ≤ n :=
    (Finset.card_le_univ _).trans (by simp)
  have hsum : ∑ j ∈ Finset.univ.filter (· < j₀), dlexCellWeight m n i₂ j ≤ n * B ^ (E - 1) :=
    (Finset.sum_le_card_nsmul _ _ _ hw_lt).trans (by simpa using Nat.mul_le_mul_right _ hcard)
  have hpow_pos : 0 < B ^ (E - 1) := Nat.pow_pos hB
  calc dlexCellWeight m n i₁ j₀ + ∑ j ∈ Finset.univ.filter (· < j₀), dlexCellWeight m n i₂ j
      ≤ B ^ (E - 1) + n * B ^ (E - 1) := Nat.add_le_add hw1 hsum
    _ = (1 + n) * B ^ (E - 1) := by rw [Nat.add_mul, one_mul]
    _ < B * B ^ (E - 1) := Nat.mul_lt_mul_of_pos_right (by omega) hpow_pos
    _ = B ^ E := by rw [← pow_succ', Nat.sub_add_cancel hE]
    _ = dlexCellWeight m n i₂ j₀ := rfl

private lemma row_colex_of_row_swap_max {m n : ℕ} {M : Fin m → Fin n → Bool}
    (hmax : ∀ σ : Equiv.Perm (Fin m), dlexMatrixWeight (fun i j ↦ M (σ i) j) ≤ dlexMatrixWeight M)
    (i₁ i₂ : Fin m) (hi : i₁ < i₂) (hdiff : ∃ j : Fin n, M i₁ j ≠ M i₂ j) :
    ∃ j₀ : Fin n, M i₁ j₀ = false ∧ M i₂ j₀ = true ∧ ∀ j : Fin n, j₀ < j → M i₁ j = M i₂ j := by
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ M i₁ j ≠ M i₂ j
  obtain ⟨jw, hjw⟩ := hdiff
  have hSne : S.Nonempty := ⟨jw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjw⟩⟩
  let j₀ : Fin n := S.max' hSne
  have hj₀_mem : M i₁ j₀ ≠ M i₂ j₀ := (Finset.mem_filter.mp (S.max'_mem hSne)).2
  have hj₀_gt : ∀ j : Fin n, j₀ < j → M i₁ j = M i₂ j := by
    intro j hj
    by_contra hne
    exact absurd (S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)) (by omega)
  have hnot_tf : ¬ (M i₁ j₀ = true ∧ M i₂ j₀ = false) := by
    rintro ⟨ht1, hf2⟩
    let σ : Equiv.Perm (Fin m) := Equiv.swap i₁ i₂
    have hle := hmax σ
    let col (M' : Fin m → Fin n → Bool) (j : Fin n) : ℕ :=
      ∑ i : Fin m, if M' i j then dlexCellWeight m n i j else 0
    have hW (M' : Fin m → Fin n → Bool) : dlexMatrixWeight M' = ∑ j : Fin n, col M' j :=
      Finset.sum_comm
    have hne_i : i₁ ≠ i₂ := ne_of_lt hi
    let R : Finset (Fin m) := (Finset.univ.erase i₁).erase i₂
    have split_col (M' : Fin m → Fin n → Bool) (j : Fin n) :
        col M' j = (if M' i₁ j then dlexCellWeight m n i₁ j else 0) +
          (if M' i₂ j then dlexCellWeight m n i₂ j else 0) +
          ∑ i ∈ R, if M' i j then dlexCellWeight m n i j else 0 := by
      have h1 : i₁ ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
      have h2 : i₂ ∈ (Finset.univ : Finset (Fin m)).erase i₁ :=
        Finset.mem_erase.mpr ⟨hne_i.symm, Finset.mem_univ _⟩
      dsimp only [col]
      rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h2, Nat.add_assoc]
    have hrest (j : Fin n) :
        (∑ i ∈ R, if M (σ i) j then dlexCellWeight m n i j else 0) =
          ∑ i ∈ R, if M i j then dlexCellWeight m n i j else 0 := by
      refine Finset.sum_congr rfl fun i hiR ↦ ?_
      have hi2 : i ≠ i₂ := (Finset.mem_erase.mp hiR).1
      have hi1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hiR).2).1
      rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
    let M' : Fin m → Fin n → Bool := fun i j ↦ M (σ i) j
    have hcol_gt {j : Fin n} (hj : j₀ < j) : col M j = col M' j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi1 : i = i₁
      · subst hi1; simp [M', σ, hj₀_gt j hj]
      · by_cases hi2 : i = i₂
        · subst hi2; simp [M', σ, hj₀_gt j hj]
        · simp [M', σ, Equiv.swap_apply_of_ne_of_ne hi1 hi2]
    have hcol_eq : col M j₀ + dlexCellWeight m n i₂ j₀ =
        col M' j₀ + dlexCellWeight m n i₁ j₀ := by
      rw [split_col M j₀, split_col M' j₀]
      simp [M', σ, Equiv.swap_apply_left, Equiv.swap_apply_right, ht1, hf2, hrest j₀]
      omega
    have hcol_lt {j : Fin n} (_ : j < j₀) :
        col M j ≤ col M' j + dlexCellWeight m n i₂ j := by
      rw [split_col M j, split_col M' j]
      simp only [M', σ, Equiv.swap_apply_left, Equiv.swap_apply_right, hrest j]
      have hw_le : dlexCellWeight m n i₁ j ≤ dlexCellWeight m n i₂ j :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega : i₁.val + 1 ≤
            i₂.val + 1))
      cases M i₁ j <;> cases M i₂ j <;> simp <;> omega
    let Lt : Finset (Fin n) := Finset.univ.filter (· < j₀)
    let Gt : Finset (Fin n) := Finset.univ.filter (j₀ < ·)
    have huniv (f : Fin n → ℕ) :
        ∑ j : Fin n, f j = f j₀ + ∑ j ∈ Lt, f j + ∑ j ∈ Gt, f j := by
      have hmem : j₀ ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ hmem]
      have hpart : (Finset.univ : Finset (Fin n)).erase j₀ = Lt ∪ Gt := by
        ext j; simp only [Lt, Gt, Finset.mem_erase, Finset.mem_univ, Finset.mem_union,
          Finset.mem_filter, true_and, and_true]
        exact ⟨fun h ↦ lt_or_gt_of_ne h, fun h ↦ h.elim ne_of_lt ne_of_gt⟩
      have hdisj : Disjoint Lt Gt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
      rw [hpart, Finset.sum_union hdisj, Nat.add_assoc]
    have hsum_lt : ∑ j ∈ Lt, col M j ≤
        ∑ j ∈ Lt, col M' j + ∑ j ∈ Lt, dlexCellWeight m n i₂ j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j hj ↦ hcol_lt (Finset.mem_filter.mp hj).2
    have hsum_gt : ∑ j ∈ Gt, col M j = ∑ j ∈ Gt, col M' j :=
      Finset.sum_congr rfl fun j hj ↦ hcol_gt (Finset.mem_filter.mp hj).2
    have hdom : dlexCellWeight m n i₁ j₀ + ∑ j ∈ Lt, dlexCellWeight m n i₂ j <
        dlexCellWeight m n i₂ j₀ := dlexCellWeight_dom (m := m) (n := n) hi j₀
    rw [hW M', hW M, huniv (col M'), huniv (col M)] at hle
    omega
  refine ⟨j₀, ?_, ?_, hj₀_gt⟩
  · cases h1 : M i₁ j₀ <;> cases h2 : M i₂ j₀ <;> simp_all
  · cases h1 : M i₁ j₀ <;> cases h2 : M i₂ j₀ <;> simp_all

/-- **Lubiw's Doubly Lexical Ordering Theorem**: every finite binary relation `A : R → C → Bool`
admits row and column bijections `eR : Fin (Fintype.card R) ≃ R` and
`eC : Fin (Fintype.card C) ≃ C` whose reindexed matrix `fun i j ↦ A (eR i) (eC j)` is doubly
lexical. -/
theorem exists_isDoublyLexical_reindex {R C : Type*} [Fintype R] [Fintype C]
    (A : R → C → Bool) :
    ∃ (eR : Fin (Fintype.card R) ≃ R) (eC : Fin (Fintype.card C) ≃ C),
      IsDoublyLexical (fun i j ↦ A (eR i) (eC j)) := by
  set m := Fintype.card R
  set n := Fintype.card C
  let UB : ℕ := ∑ i : Fin m, ∑ j : Fin n, dlexCellWeight m n i j
  let Wset : Set ℕ := {k | ∃ (eR : Fin m ≃ R) (eC : Fin n ≃ C),
    dlexMatrixWeight (fun i j ↦ A (eR i) (eC j)) = k}
  have hne : Wset.Nonempty := ⟨_, (Fintype.equivFin R).symm, (Fintype.equivFin C).symm, rfl⟩
  have hbdd : BddAbove Wset := ⟨UB, by
    rintro k ⟨eR, eC, rfl⟩
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs <;> omega⟩
  obtain ⟨eR, eC, hmax_eq⟩ := Nat.sSup_mem hne hbdd
  have hmax_all : ∀ (eR' : Fin m ≃ R) (eC' : Fin n ≃ C),
      dlexMatrixWeight (fun i j ↦ A (eR' i) (eC' j)) ≤
        dlexMatrixWeight (fun i j ↦ A (eR i) (eC j)) := by
    intro eR' eC'
    rw [hmax_eq]
    exact le_csSup hbdd ⟨eR', eC', rfl⟩
  refine ⟨eR, eC, ?_, ?_⟩
  · exact row_colex_of_row_swap_max (fun σ ↦ hmax_all (σ.trans eR) eC)
  · refine row_colex_of_row_swap_max (M := fun j i ↦ A (eR i) (eC j)) fun τ ↦ ?_
    have h1 := dlexMatrixWeight_transpose (fun i j ↦ A (eR i) (eC (τ j)))
    have h2 := dlexMatrixWeight_transpose (fun i j ↦ A (eR i) (eC j))
    rw [h1, h2]
    exact hmax_all eR (τ.trans eC)

private structure IsPartialStaircase {m n : ℕ} (M : Fin m → Fin n → Bool) (t : ℕ)
    (a : ℕ → Fin m) (b : ℕ → Fin n) : Prop where
  a_mono : ∀ s < t, a s < a (s + 1)
  b_mono : ∀ s < t, b s < b (s + 1)
  m00 : M (a 0) (b 0) = true
  m01 : M (a 0) (b 1) = true
  m10 : M (a 1) (b 0) = true
  diag_false : ∀ s, 1 ≤ s → s < t → M (a s) (b s) = false
  row_step : ∀ s, 2 ≤ s → s ≤ t →
    M (a (s - 2)) (b s) = false ∧ M (a (s - 1)) (b s) = true ∧
      ∀ c : Fin n, b s < c → M (a (s - 2)) c = M (a (s - 1)) c
  col_step : ∀ s, 2 ≤ s → s ≤ t →
    M (a s) (b (s - 2)) = false ∧ M (a s) (b (s - 1)) = true ∧
      ∀ r : Fin m, a s < r → M r (b (s - 2)) = M r (b (s - 1))

private lemma IsPartialStaircase.val_ge {m n : ℕ} {M : Fin m → Fin n → Bool} {t : ℕ}
    {a : ℕ → Fin m} {b : ℕ → Fin n} (h : IsPartialStaircase M t a b) :
    ∀ s ≤ t, s ≤ (a s).val := by
  intro s hs
  induction s with
  | zero => omega
  | succ s ih =>
    have hlt : (a s).val < (a (s + 1)).val := h.a_mono s (by omega)
    have hprev := ih (by omega)
    omega

private lemma IsPartialStaircase.step {m n : ℕ} {M : Fin m → Fin n → Bool}
    (hDL : IsDoublyLexical M) {t : ℕ} (ht : 1 ≤ t) {a : ℕ → Fin m} {b : ℕ → Fin n}
    (h : IsPartialStaircase M t a b) (hfalse : M (a t) (b t) = false) :
    ∃ a' b', IsPartialStaircase M (t + 1) a' b' := by
  have ha_lt : a (t - 1) < a t := by
    simpa [Nat.sub_add_cancel ht] using h.a_mono (t - 1) (by omega)
  have hb_lt : b (t - 1) < b t := by
    simpa [Nat.sub_add_cancel ht] using h.b_mono (t - 1) (by omega)
  have hrow_prev : M (a (t - 1)) (b t) = true := by
    rcases eq_or_lt_of_le ht with rfl | ht2
    · exact h.m01
    · exact (h.row_step t (by omega) le_rfl).2.1
  have hcol_prev : M (a t) (b (t - 1)) = true := by
    rcases eq_or_lt_of_le ht with rfl | ht2
    · exact h.m10
    · exact (h.col_step t (by omega) le_rfl).2.1
  obtain ⟨b_next, hbn_f, hbn_t, hbn_gt⟩ :=
    hDL.1 (a (t - 1)) (a t) ha_lt ⟨b t, by rw [hrow_prev, hfalse]; decide⟩
  have hbt_lt : b t < b_next := by
    rcases lt_trichotomy (b t) b_next with hlt | rfl | hgt
    · exact hlt
    · rw [hrow_prev] at hbn_f; cases hbn_f
    · have heq := hbn_gt (b t) hgt
      rw [hrow_prev, hfalse] at heq; cases heq
  obtain ⟨a_next, han_f, han_t, han_gt⟩ :=
    hDL.2 (b (t - 1)) (b t) hb_lt ⟨a t, by rw [hcol_prev, hfalse]; decide⟩
  have hat_lt : a t < a_next := by
    rcases lt_trichotomy (a t) a_next with hlt | rfl | hgt
    · exact hlt
    · rw [hcol_prev] at han_f; cases han_f
    · have heq := han_gt (a t) hgt
      rw [hcol_prev, hfalse] at heq; cases heq
  let a' : ℕ → Fin m := fun x ↦ if x = t + 1 then a_next else a x
  let b' : ℕ → Fin n := fun x ↦ if x = t + 1 then b_next else b x
  have ha'_old {x : ℕ} (hx : x ≤ t) : a' x = a x :=
    ite_eq_right_iff.mpr fun hxe ↦ absurd hxe (by omega)
  have hb'_old {x : ℕ} (hx : x ≤ t) : b' x = b x :=
    ite_eq_right_iff.mpr fun hxe ↦ absurd hxe (by omega)
  refine ⟨a', b', ?_⟩
  refine
    { a_mono := fun s hs ↦ by
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hs) with rfl | hslt
        · simpa [a', ha'_old le_rfl] using hat_lt
        · rw [ha'_old (by omega), ha'_old (by omega)]; exact h.a_mono s hslt
      b_mono := fun s hs ↦ by
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hs) with rfl | hslt
        · simpa [b', hb'_old le_rfl] using hbt_lt
        · rw [hb'_old (by omega), hb'_old (by omega)]; exact h.b_mono s hslt
      m00 := by rw [ha'_old (by omega), hb'_old (by omega)]; exact h.m00
      m01 := by rw [ha'_old (by omega), hb'_old ht]; exact h.m01
      m10 := by rw [ha'_old ht, hb'_old (by omega)]; exact h.m10
      diag_false := fun s hs1 hst ↦ by
        rw [ha'_old (by omega), hb'_old (by omega)]
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hst) with rfl | hslt
        · exact hfalse
        · exact h.diag_false s hs1 hslt
      row_step := fun s hs2 hst ↦ by
        rcases eq_or_lt_of_le hst with rfl | hslt
        · have hs1 : t + 1 - 2 = t - 1 := by omega
          have hs0 : t + 1 - 1 = t := by omega
          rw [hs1, hs0, ha'_old (by omega), ha'_old le_rfl]
          simpa [b'] using ⟨hbn_f, hbn_t, hbn_gt⟩
        · rw [ha'_old (by omega), ha'_old (by omega), hb'_old (by omega)]
          exact h.row_step s hs2 (by omega)
      col_step := fun s hs2 hst ↦ by
        rcases eq_or_lt_of_le hst with rfl | hslt
        · have hs1 : t + 1 - 2 = t - 1 := by omega
          have hs0 : t + 1 - 1 = t := by omega
          rw [hs1, hs0, hb'_old (by omega), hb'_old le_rfl]
          simpa [a'] using ⟨han_f, han_t, han_gt⟩
        · rw [ha'_old (by omega), hb'_old (by omega), hb'_old (by omega)]
          exact h.col_step s hs2 (by omega) }

private lemma exists_staircase_of_isDoublyLexical_of_hasGammaSubmatrix {m n : ℕ}
    {M : Fin m → Fin n → Bool} (hDL : IsDoublyLexical M) (hΓ : HasGammaSubmatrix M) :
    ∃ (k : ℕ) (a : Fin (k + 1) → Fin m) (b : Fin (k + 1) → Fin n),
      2 ≤ k ∧ StrictMono a ∧ StrictMono b ∧
        ∀ p q : Fin (k + 1),
          (M (a p) (b q) = true ↔
            (p.val = 0 ∧ q.val = 0) ∨ (p.val = k ∧
                q.val = k) ∨ q.val = p.val + 1 ∨ p.val = q.val + 1) := by
  obtain ⟨i₁, i₂, j₁, j₂, hi, hj, h11, h12, h21, h22⟩ := hΓ
  let a₁ : ℕ → Fin m := fun s ↦ if s = 0 then i₁ else i₂
  let b₁ : ℕ → Fin n := fun s ↦ if s = 0 then j₁ else j₂
  have hbase1 : IsPartialStaircase M 1 a₁ b₁ :=
    { a_mono := fun s hs ↦ by obtain rfl := Nat.lt_one_iff.mp hs; exact hi
      b_mono := fun s hs ↦ by obtain rfl := Nat.lt_one_iff.mp hs; exact hj
      m00 := h11
      m01 := h12
      m10 := h21
      diag_false := fun _ hs1 hst ↦ by omega
      row_step := fun _ hs2 hst ↦ by omega
      col_step := fun _ hs2 hst ↦ by omega }
  obtain ⟨a₂, b₂, hbase2⟩ := hbase1.step hDL le_rfl h22
  have loop : ∀ fuel t : ℕ, 2 ≤ t → m - t ≤ fuel → ∀ a b, IsPartialStaircase M t a b →
      ∃ k a' b', 2 ≤ k ∧ IsPartialStaircase M k a' b' ∧ M (a' k) (b' k) = true := by
    intro fuel
    induction fuel with
    | zero =>
      intro t _ hfuel a b h
      have ht_lt : t < m := lt_of_le_of_lt (h.val_ge t le_rfl) (a t).isLt
      omega
    | succ fuel ih =>
      intro t ht2 hfuel a b h
      by_cases htrue : M (a t) (b t) = true
      · exact ⟨t, a, b, ht2, h, htrue⟩
      · have hfalse : M (a t) (b t) = false := Bool.eq_false_iff.mpr htrue
        have ht_lt : t < m := lt_of_le_of_lt (h.val_ge t le_rfl) (a t).isLt
        obtain ⟨a', b', h'⟩ := h.step hDL (by omega) hfalse
        exact ih (t + 1) (by omega) (by omega) a' b' h'
  obtain ⟨k, a, b, hk2, hk, hkk⟩ := loop (m - 2) 2 le_rfl le_rfl a₂ b₂ hbase2
  have ha_strict : ∀ {x y : ℕ}, x < y → y ≤ k → a x < a y := by
    intro x y hxy hyk
    induction y with
    | zero => omega
    | succ y ihy =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hxy) with rfl | hxlt
      · exact hk.a_mono x (by omega)
      · exact lt_trans (ihy hxlt (by omega)) (hk.a_mono y (by omega))
  have hb_strict : ∀ {x y : ℕ}, x < y → y ≤ k → b x < b y := by
    intro x y hxy hyk
    induction y with
    | zero => omega
    | succ y ihy =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hxy) with rfl | hxlt
      · exact hk.b_mono x (by omega)
      · exact lt_trans (ihy hxlt (by omega)) (hk.b_mono y (by omega))
  have hupper : ∀ d p q : ℕ, p + 2 + d = q → q ≤ k → M (a p) (b q) = false := by
    intro d
    induction d with
    | zero =>
      intro p q hpq hqk
      have hp : p = q - 2 := by omega
      rw [hp]
      exact (hk.row_step q (by omega) hqk).1
    | succ d ih =>
      intro p q hpq hqk
      have hb_gt : b (p + 2) < b q := hb_strict (by omega) hqk
      have heq := (hk.row_step (p + 2) (by omega) (by omega)).2.2 (b q) hb_gt
      rw [show p + 2 - 2 = p by omega, show p + 2 - 1 = p + 1 by omega] at heq
      rw [heq]
      exact ih (p + 1) q (by omega) hqk
  have hlower : ∀ d p q : ℕ, q + 2 + d = p → p ≤ k → M (a p) (b q) = false := by
    intro d
    induction d with
    | zero =>
      intro p q hpq hpk
      have hq : q = p - 2 := by omega
      rw [hq]
      exact (hk.col_step p (by omega) hpk).1
    | succ d ih =>
      intro p q hpq hpk
      have ha_gt : a (q + 2) < a p := ha_strict (by omega) hpk
      have heq := (hk.col_step (q + 2) (by omega) (by omega)).2.2 (a p) ha_gt
      rw [show q + 2 - 2 = q by omega, show q + 2 - 1 = q + 1 by omega] at heq
      rw [heq]
      exact ih p (q + 1) (by omega) hpk
  refine ⟨k, fun p ↦ a p.val, fun q ↦ b q.val, hk2,
    fun p q hpq ↦ ha_strict hpq (by omega),
    fun p q hpq ↦ hb_strict hpq (by omega), fun p q ↦ ?_⟩
  dsimp only
  have hp_le : p.val ≤ k := by omega
  have hq_le : q.val ≤ k := by omega
  by_cases hpq2 : p.val + 2 ≤ q.val
  · rw [hupper (q.val - (p.val + 2)) p.val q.val (by omega) hq_le]
    simp; omega
  · by_cases hqp2 : q.val + 2 ≤ p.val
    · rw [hlower (p.val - (q.val + 2)) p.val q.val (by omega) hp_le]
      simp; omega
    · by_cases hq_succ : q.val = p.val + 1
      · have hm_t : M (a p.val) (b q.val) = true := by
          rw [hq_succ]
          rcases Nat.eq_zero_or_pos p.val with hp0 | hp_pos
          · rw [hp0]; exact hk.m01
          · have hrow := (hk.row_step (p.val + 1) (by omega) (by omega)).2.1
            rwa [Nat.add_sub_cancel] at hrow
        rw [hm_t]; simp [hq_succ]
      · by_cases hp_succ : p.val = q.val + 1
        · have hm_t : M (a p.val) (b q.val) = true := by
            rw [hp_succ]
            rcases Nat.eq_zero_or_pos q.val with hq0 | hq_pos
            · rw [hq0]; exact hk.m10
            · have hcol := (hk.col_step (q.val + 1) (by omega) (by omega)).2.1
              rwa [Nat.add_sub_cancel] at hcol
          rw [hm_t]; simp [hp_succ]
        · have hpq_eq : p.val = q.val := by omega
          rw [← hpq_eq]
          by_cases hp0 : p.val = 0
          · rw [hp0, hk.m00]; simp
          · by_cases hpk : p.val = k
            · rw [hpk, hkk]; simp
            · rw [hk.diag_false p.val (by omega) (by omega)]
              simp only [Bool.false_eq_true, false_iff]; omega

private def staircaseIdx (k : ℕ) (r : Fin (2 * (k + 1))) : Fin (k + 1) :=
  if h0 : r.val = 0 then ⟨0, by omega⟩
  else if h1 : r.val ≤ k + 1 then ⟨r.val - 1, by omega⟩
  else ⟨2 * (k + 1) - r.val, by omega⟩

private lemma staircase_cycleGraph_embedding {V : Type*} {G : SimpleGraph V} {m n k : ℕ}
    (hk2 : 2 ≤ k) {eR : Fin m → V} {eC : Fin n → V}
    (heR : Function.Injective eR) (heC : Function.Injective eC)
    (hdisj : Disjoint (Set.range eR) (Set.range eC))
    (hindR : G.IsIndepSet (Set.range eR)) (hindC : G.IsIndepSet (Set.range eC))
    {M : Fin m → Fin n → Bool} (hM : ∀ i j, M i j = true ↔ G.Adj (eR i) (eC j))
    {a : Fin (k + 1) → Fin m} {b : Fin (k + 1) → Fin n}
    (ha : StrictMono a) (hb : StrictMono b)
    (hentries : ∀ p q : Fin (k + 1),
      M (a p) (b q) = true ↔
        (p.val = 0 ∧ q.val = 0) ∨ (p.val = k ∧ q.val = k) ∨ q.val = p.val + 1 ∨ p.val = q.val + 1) :
    Nonempty (cycleGraph (2 * (k + 1)) ↪g G) := by
  let toV : Fin (2 * (k + 1)) → V := fun r ↦
    if r.val % 2 = 0 then eR (a (staircaseIdx k r)) else eC (b (staircaseIdx k r))
  have idx_inj : ∀ r₁ r₂ : Fin (2 * (k + 1)), r₁.val % 2 = r₂.val % 2 →
      (staircaseIdx k r₁).val = (staircaseIdx k r₂).val → r₁ = r₂ := by
    intro r₁ r₂ hpar hidx
    apply Fin.ext
    have hr1 := r₁.isLt; have hr2 := r₂.isLt
    simp only [staircaseIdx] at hidx
    split_ifs at hidx <;> simp only at hidx <;> omega
  have htoV_inj : Function.Injective toV := by
    intro r₁ r₂ heq
    by_cases hpar : r₁.val % 2 = r₂.val % 2
    · by_cases heven : r₁.val % 2 = 0
      · have heven2 : r₂.val % 2 = 0 := hpar ▸ heven
        simp only [toV, heven, heven2, ↓reduceIte] at heq
        exact idx_inj r₁ r₂ hpar (congrArg Fin.val (ha.injective (heR heq)))
      · have hodd2 : r₂.val % 2 ≠ 0 := hpar ▸ heven
        simp only [toV, heven, hodd2, ↓reduceIte] at heq
        exact idx_inj r₁ r₂ hpar (congrArg Fin.val (hb.injective (heC heq)))
    · exfalso
      by_cases heven : r₁.val % 2 = 0
      · have hodd2 : r₂.val % 2 ≠ 0 := fun h ↦ hpar (heven.trans h.symm)
        simp only [toV, heven, hodd2, ↓reduceIte] at heq
        exact Set.disjoint_left.mp hdisj ⟨_, rfl⟩ ⟨_, heq.symm⟩
      · have heven2 : r₂.val % 2 = 0 := by omega
        simp only [toV, heven, heven2, ↓reduceIte] at heq
        exact Set.disjoint_left.mp hdisj ⟨_, rfl⟩ ⟨_, heq⟩
  have adj_even_odd : ∀ r₁ r₂ : Fin (2 * (k + 1)), r₁.val % 2 = 0 → r₂.val % 2 = 1 →
      (G.Adj (toV r₁) (toV r₂) ↔ (cycleGraph (2 * (k + 1))).Adj r₁ r₂) := by
    intro r₁ r₂ hev hod
    have hod' : r₂.val % 2 ≠ 0 := by omega
    simp only [toV, hev, hod', ↓reduceIte]
    rw [← hM, hentries]
    have hr1 := r₁.isLt; have hr2 := r₂.isLt
    have hcg : (cycleGraph (2 * (k + 1))).Adj r₁ r₂ ↔
        r₂.val = r₁.val + 1 ∨ r₁.val = r₂.val + 1 ∨ (r₁.val = 0 ∧ r₂.val = 2 * k + 1) := by
      rw [cycleGraph_adj']
      have hsub1 : (r₁ - r₂).val = 1 ↔ r₁.val = r₂.val + 1 ∨ (r₁.val = 0 ∧ r₂.val = 2 * k + 1) := by
        rcases Nat.lt_or_ge r₁.val r₂.val with hlt | hge
        · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)]; omega
        · rw [Fin.sub_val_of_le (Fin.le_def.mpr hge)]; omega
      have hsub2 : (r₂ - r₁).val = 1 ↔ r₂.val = r₁.val + 1 := by
        rcases Nat.lt_or_ge r₂.val r₁.val with hlt | hge
        · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)]; omega
        · rw [Fin.sub_val_of_le (Fin.le_def.mpr hge)]; omega
      rw [hsub1, hsub2]; tauto
    have hidx_val : ∀ r : Fin (2 * (k + 1)), (staircaseIdx k r).val =
        if r.val = 0 then 0 else if r.val ≤ k + 1 then r.val - 1 else 2 * (k + 1) - r.val := by
      intro r; simp only [staircaseIdx]; split_ifs <;> rfl
    rw [hcg, hidx_val r₁, hidx_val r₂]
    split_ifs <;> (try simp only [or_false, false_or, true_and, and_true]) <;> omega
  refine ⟨{ toFun := toV, inj' := htoV_inj, map_rel_iff' := ?_ }⟩
  intro r₁ r₂
  have hr1 := r₁.isLt; have hr2 := r₂.isLt
  by_cases hpar : r₁.val % 2 = r₂.val % 2
  · have hnG : ¬ G.Adj (toV r₁) (toV r₂) := by
      intro hadj
      have hne_v : toV r₁ ≠ toV r₂ := hadj.ne
      by_cases hev : r₁.val % 2 = 0
      · have hev2 : r₂.val % 2 = 0 := hpar ▸ hev
        simp only [toV, hev, hev2, ↓reduceIte] at hadj hne_v
        exact hindR ⟨_, rfl⟩ ⟨_, rfl⟩ hne_v hadj
      · have hod2 : r₂.val % 2 ≠ 0 := hpar ▸ hev
        simp only [toV, hev, hod2, ↓reduceIte] at hadj hne_v
        exact hindC ⟨_, rfl⟩ ⟨_, rfl⟩ hne_v hadj
    have hnC : ¬ (cycleGraph (2 * (k + 1))).Adj r₁ r₂ := by
      intro hadj
      rcases cycleGraph_adj'.mp hadj with h1 | h2
      · rcases Nat.lt_or_ge r₁.val r₂.val with hlt | hge
        · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)] at h1; omega
        · rw [Fin.sub_val_of_le (Fin.le_def.mpr hge)] at h1; omega
      · rcases Nat.lt_or_ge r₂.val r₁.val with hlt | hge
        · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)] at h2; omega
        · rw [Fin.sub_val_of_le (Fin.le_def.mpr hge)] at h2; omega
    exact ⟨fun h ↦ (hnG h).elim, fun h ↦ (hnC h).elim⟩
  · by_cases hev : r₁.val % 2 = 0
    · exact adj_even_odd r₁ r₂ hev (by omega)
    · rw [adj_comm G, adj_comm (cycleGraph (2 * (k + 1)))]
      exact adj_even_odd r₂ r₁ (by omega) (by omega)

/-- **Lubiw's Staircase Lemma**: if a bipartite layout `(eR, eC)` of a simple graph `G` has a
doubly lexical biadjacency matrix `M` containing a $\Gamma$-submatrix, then `G` contains a
chordless simple cycle of even length at least `6`. -/
theorem exists_cycle_of_isDoublyLexical_of_hasGammaSubmatrix {V : Type*} {G : SimpleGraph V}
    {m n : ℕ} {eR : Fin m → V} {eC : Fin n → V}
    (heR : Function.Injective eR) (heC : Function.Injective eC)
    (hdisj : Disjoint (Set.range eR) (Set.range eC))
    (hindR : G.IsIndepSet (Set.range eR)) (hindC : G.IsIndepSet (Set.range eC))
    {M : Fin m → Fin n → Bool} (hM : ∀ i j, M i j = true ↔ G.Adj (eR i) (eC j))
    (hDL : IsDoublyLexical M) (hΓ : HasGammaSubmatrix M) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ 6 ≤ c.length ∧ Even c.length ∧ c.IsChordless := by
  obtain ⟨k, a, b, hk2, ha, hb, hentries⟩ :=
    exists_staircase_of_isDoublyLexical_of_hasGammaSubmatrix hDL hΓ
  obtain ⟨f⟩ := staircase_cycleGraph_embedding hk2 heR heC hdisj hindR hindC hM ha hb hentries
  obtain ⟨d, hd⟩ : ∃ d, 2 * (k + 1) = d + 3 := ⟨2 * k - 1, by omega⟩
  let f' : cycleGraph (d + 3) ↪g G := hd ▸ f
  let c := (cycleGraph.cycle d).map f'.toHom
  have hlen : c.length = d + 3 := by simp [c]
  exact ⟨_, c, cycleGraph.isCycle_cycle.map f'.injective, by omega,
    ⟨k + 1, by omega⟩, (Walk.isChordless_map_iff).2 cycleGraph.isEulerian_cycle.isChordless⟩

/-- In a chordal bipartite graph `G`, every doubly lexical biadjacency matrix `M` with respect to
disjoint independent vertex sets is $\Gamma$-free. -/
theorem not_hasGammaSubmatrix_of_isDoublyLexical {V : Type*} {G : SimpleGraph V}
    (hG : G.IsChordalBipartite) {m n : ℕ} {eR : Fin m → V} {eC : Fin n → V}
    (heR : Function.Injective eR) (heC : Function.Injective eC)
    (hdisj : Disjoint (Set.range eR) (Set.range eC))
    (hindR : G.IsIndepSet (Set.range eR)) (hindC : G.IsIndepSet (Set.range eC))
    {M : Fin m → Fin n → Bool} (hM : ∀ i j, M i j = true ↔ G.Adj (eR i) (eC j))
    (hDL : IsDoublyLexical M) : ¬ HasGammaSubmatrix M := by
  intro hΓ
  obtain ⟨u, c, hc, hlen, -, hcl⟩ :=
    exists_cycle_of_isDoublyLexical_of_hasGammaSubmatrix heR heC hdisj hindR hindC hM hDL hΓ
  exact hG.not_isChordless hc hlen hcl

/-- Conversely, if a bipartite graph `G` with vertex partition `S ∪ T = Set.univ` admits row and
column indexings `(eR, eC)` whose biadjacency matrix `M` is $\Gamma$-free, then `G` is chordal
bipartite. -/
theorem isChordalBipartite_of_not_hasGammaSubmatrix {V : Type*} {G : SimpleGraph V}
    {S T : Set V} (hbip : G.IsBipartiteWith S T) (hcov : S ∪ T = Set.univ)
    {m n : ℕ} (eR : Fin m ≃ S) (eC : Fin n ≃ T) {M : Fin m → Fin n → Bool}
    (hM : ∀ i j, M i j = true ↔ G.Adj (eR i).val (eC j).val) (hnoΓ : ¬ HasGammaSubmatrix M) :
    G.IsChordalBipartite := by
  classical
  rw [isChordalBipartite_iff_forall_isEmpty_cycleGraph_embedding]
  refine ⟨hbip.isBipartite, fun L hL ↦ ⟨fun f ↦ hnoΓ ?_⟩⟩
  obtain ⟨d, rfl⟩ : ∃ d, L = d + 6 := ⟨L - 6, by omega⟩
  let sh (x : Fin (d + 6)) (t : ℕ) : Fin (d + 6) := ⟨(x.val + t) % (d + 6), Nat.mod_lt _ (by omega)⟩
  have sh_adj (x : Fin (d + 6)) : (cycleGraph (d + 6)).Adj x (sh x 1) := by
    have heq : sh x 1 = x + 1 := by
      ext; simp [sh, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < d + 6)]
    rw [heq]
    exact TauCeti.cycleGraph_adj_add_one (by omega) x
  have sh_add (x : Fin (d + 6)) (a b : ℕ) : sh (sh x a) b = sh x (a + b) := by
    ext; simp [sh, Nat.add_assoc]
  have sh_full (x : Fin (d + 6)) : sh x (d + 6) = x := by
    ext; simp [sh, Nat.mod_eq_of_lt x.isLt]
  have sh_ne (x : Fin (d + 6)) {t : ℕ} (ht1 : 0 < t) (ht2 : t < d + 6) : sh x t ≠ x := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp only [sh] at hval
    have hx := x.isLt
    by_cases hlt : x.val + t < d + 6
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · rw [show x.val + t = (d + 6) + (x.val + t - (d + 6)) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)] at hval
      omega
  have sh_not_adj (x : Fin (d + 6)) {t : ℕ} (ht1 : 2 ≤ t) (ht2 : t ≤ d + 4) :
      ¬ (cycleGraph (d + 6)).Adj x (sh x t) := by
    intro hadj
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h1 | h2
    · have hxt : sh x t = sh x 1 := by
        rw [h1]; ext; simp [sh, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < d + 6)]
      have hsub : sh (sh x 1) (t - 1) = sh x 1 := by
        rw [sh_add, show 1 + (t - 1) = t by omega, hxt]
      exact sh_ne (sh x 1) (by omega) (by omega) hsub
    · have hxt : sh (sh x t) 1 = x := by
        calc sh (sh x t) 1 = sh x t + 1 := by
              ext; simp [sh, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < d + 6)]
          _ = x := h2.symm
      rw [sh_add] at hxt
      exact sh_ne x (by omega) (by omega) hxt
  have hexS : ∃ r : Fin (d + 6), f r ∈ S := by
    rcases hcov.ge (Set.mem_univ (f 0)) with hS0 | hT0
    · exact ⟨0, hS0⟩
    · exact ⟨sh 0 1, hbip.symm.mem_of_mem_adj hT0 (f.map_adj_iff.2 (sh_adj 0))⟩
  let Aset : Finset (Fin (d + 6)) := Finset.univ.filter fun r ↦ f r ∈ S
  obtain ⟨r_wit, hr_wit⟩ := hexS
  have hAne : Aset.Nonempty := ⟨r_wit, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_wit⟩⟩
  let rowOf : Fin (d + 6) → ℕ := fun r ↦ if hr : f r ∈ S then (eR.symm ⟨f r, hr⟩).val else m
  obtain ⟨r, hrA, hr_min⟩ := Aset.exists_min_image rowOf hAne
  have hrS : f r ∈ S := (Finset.mem_filter.mp hrA).2
  let i₀ : Fin m := eR.symm ⟨f r, hrS⟩
  have heR_i₀ : (eR i₀).val = f r := congrArg Subtype.val (eR.apply_symm_apply ⟨f r, hrS⟩)
  let u_prev : Fin (d + 6) := sh r (d + 5)
  let u_next : Fin (d + 6) := sh r 1
  have hadj_next : (cycleGraph (d + 6)).Adj r u_next := sh_adj r
  have hadj_prev : (cycleGraph (d + 6)).Adj r u_prev := by
    have h1 : sh u_prev 1 = r := (sh_add r (d + 5) 1).trans (sh_full r)
    simpa [h1] using (sh_adj u_prev).symm
  have hnextT : f u_next ∈ T := hbip.mem_of_mem_adj hrS (f.map_adj_iff.2 hadj_next)
  have hprevT : f u_prev ∈ T := hbip.mem_of_mem_adj hrS (f.map_adj_iff.2 hadj_prev)
  let ja : Fin n := eC.symm ⟨f u_prev, hprevT⟩
  let jb : Fin n := eC.symm ⟨f u_next, hnextT⟩
  have hne_pn : u_prev ≠ u_next := by
    intro heq
    have h1 : sh u_prev 1 = r := (sh_add r (d + 5) 1).trans (sh_full r)
    have h2 : sh u_prev 2 = u_prev := by
      calc sh u_prev 2 = sh (sh u_prev 1) 1 := (sh_add u_prev 1 1).symm
        _ = sh r 1 := by rw [h1]
        _ = u_prev := heq.symm
    exact sh_ne u_prev (by omega) (by omega) h2
  have hne_jab : ja ≠ jb := by
    intro h
    have heC_eq : f u_prev = f u_next := by
      have hsub := congrArg (fun x ↦ (eC x).val) h
      simpa [ja, jb] using hsub
    exact hne_pn (f.injective heC_eq)
  have build_gamma {u₁ u₂ w : Fin (d + 6)} (hu₁T : f u₁ ∈ T) (hu₂T : f u₂ ∈ T)
      (hadj1 : (cycleGraph (d + 6)).Adj r u₁) (hadj2 : (cycleGraph (d + 6)).Adj r u₂)
      (hadjw1 : (cycleGraph (d + 6)).Adj w u₁) (hwr : w ≠ r)
      (hnadj_wu2 : ¬ (cycleGraph (d + 6)).Adj w u₂)
      (hjlt : eC.symm ⟨f u₁, hu₁T⟩ < eC.symm ⟨f u₂, hu₂T⟩) : HasGammaSubmatrix M := by
    have hwS : f w ∈ S := hbip.symm.mem_of_mem_adj hu₁T (f.map_adj_iff.2 hadjw1).symm
    let i₂ : Fin m := eR.symm ⟨f w, hwS⟩
    have hi_le : i₀ ≤ i₂ := by
      have hmin := hr_min w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS⟩)
      simpa [rowOf, hrS, hwS, i₀, i₂] using hmin
    have heR_i₂ : (eR i₂).val = f w := congrArg Subtype.val (eR.apply_symm_apply _)
    have hi_ne : i₀ ≠ i₂ := fun h ↦
      hwr (f.injective (heR_i₂.symm.trans ((congrArg (fun x ↦ (eR x).val) h.symm).trans heR_i₀)))
    let j₁ : Fin n := eC.symm ⟨f u₁, hu₁T⟩
    let j₂ : Fin n := eC.symm ⟨f u₂, hu₂T⟩
    have heC_j₁ : (eC j₁).val = f u₁ := congrArg Subtype.val (eC.apply_symm_apply _)
    have heC_j₂ : (eC j₂).val = f u₂ := congrArg Subtype.val (eC.apply_symm_apply _)
    refine ⟨i₀, i₂, j₁, j₂, lt_of_le_of_ne hi_le hi_ne, hjlt, ?_, ?_, ?_, ?_⟩
    · rw [hM, heR_i₀, heC_j₁]; exact f.map_adj_iff.2 hadj1
    · rw [hM, heR_i₀, heC_j₂]; exact f.map_adj_iff.2 hadj2
    · rw [hM, heR_i₂, heC_j₁]; exact f.map_adj_iff.2 hadjw1
    · rw [Bool.eq_false_iff, Ne, hM, heR_i₂, heC_j₂]
      exact fun hadjG ↦ hnadj_wu2 (f.map_adj_iff.1 hadjG)
  rcases lt_or_gt_of_ne hne_jab with hjlt | hjgt
  · refine build_gamma hprevT hnextT hadj_prev hadj_next (w := sh r (d + 4)) ?_ ?_ ?_ hjlt
    · have hw1 : sh (sh r (d + 4)) 1 = u_prev := by
        rw [sh_add, show d + 4 + 1 = d + 5 by omega]
      simpa [hw1] using sh_adj (sh r (d + 4))
    · exact sh_ne r (by omega) (by omega)
    · have hu2 : u_next = sh (sh r (d + 4)) 3 := by
        calc u_next = sh (sh r (d + 6)) 1 := by rw [sh_full]
          _ = sh r (d + 7) := sh_add r (d + 6) 1
          _ = sh (sh r (d + 4)) 3 := by rw [sh_add, show d + 4 + 3 = d + 7 by omega]
      rw [hu2]
      exact sh_not_adj (sh r (d + 4)) (by omega) (by omega)
  · refine build_gamma hnextT hprevT hadj_next hadj_prev (w := sh r 2) ?_ ?_ ?_ hjgt
    · have hw1 : sh u_next 1 = sh r 2 := sh_add r 1 1
      simpa [hw1] using (sh_adj u_next).symm
    · exact sh_ne r (by omega) (by omega)
    · have hu2 : u_prev = sh (sh r 2) (d + 3) := by
        rw [sh_add, show 2 + (d + 3) = d + 5 by omega]
      rw [hu2]
      exact sh_not_adj (sh r 2) (by omega) (by omega)

/-- **$\Gamma$-Free Biadjacency Characterization of Chordal Bipartite Graphs**: a finite simple
graph `G` is chordal bipartite if and only if `G` admits a vertex bipartition `S ∪ T = Set.univ`
and row/column indexings `(eR, eC)` whose biadjacency matrix is $\Gamma$-free. -/
theorem isChordalBipartite_iff_exists_not_hasGammaSubmatrix {V : Type*} [Finite V]
    {G : SimpleGraph V} :
    G.IsChordalBipartite ↔
      ∃ (S T : Set V) (_ : G.IsBipartiteWith S T) (_ : S ∪ T = Set.univ)
        (m n : ℕ) (eR : Fin m ≃ S) (eC : Fin n ≃ T) (M : Fin m → Fin n → Bool),
          (∀ i j, M i j = true ↔ G.Adj (eR i).val (eC j).val) ∧ ¬ HasGammaSubmatrix M := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨fun hG ↦ ?_, fun ⟨S, T, hbip, hcov, m, n, eR, eC, M, hM, hnoΓ⟩ ↦
    isChordalBipartite_of_not_hasGammaSubmatrix hbip hcov eR eC hM hnoΓ⟩
  obtain ⟨c⟩ := hG.isBipartite
  let S : Set V := {v | c v = 0}
  let T : Set V := {v | c v = 1}
  have hcov : S ∪ T = Set.univ := by
    ext v
    simp only [S, T, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases c v with ⟨val, hlt⟩
    have : val = 0 ∨ val = 1 := by omega
    rcases this with rfl | rfl <;> simp
  have hbip : G.IsBipartiteWith S T :=
    { disjoint := Set.disjoint_left.mpr fun v hv0 hv1 ↦ by
        simp only [S, T, Set.mem_ofPred_eq] at hv0 hv1
        rw [hv0] at hv1; exact Fin.zero_ne_one hv1
      mem_of_adj := fun v w hadj ↦ by
        have hne : c v ≠ c w := c.valid hadj
        rcases hcov.ge (Set.mem_univ v) with hv0 | hv1 <;>
          rcases hcov.ge (Set.mem_univ w) with hw0 | hw1
        · exfalso; exact hne (hv0.trans hw0.symm)
        · exact .inl ⟨hv0, hw1⟩
        · exact .inr ⟨hv1, hw0⟩
        · exfalso; exact hne (hv1.trans hw1.symm) }
  let A : S → T → Bool := fun x y ↦ decide (G.Adj x.val y.val)
  obtain ⟨eR, eC, hDL⟩ := exists_isDoublyLexical_reindex A
  let M : Fin (Fintype.card S) → Fin (Fintype.card T) → Bool := fun i j ↦ A (eR i) (eC j)
  have hM : ∀ i j, M i j = true ↔ G.Adj (eR i).val (eC j).val := fun _ _ ↦ decide_eq_true_iff
  have heR_inj : Function.Injective (fun i ↦ (eR i).val) := Subtype.val_injective.comp eR.injective
  have heC_inj : Function.Injective (fun j ↦ (eC j).val) := Subtype.val_injective.comp eC.injective
  have hrangeR : Set.range (fun i ↦ (eR i).val) ⊆ S := by rintro _ ⟨i, rfl⟩; exact (eR i).property
  have hrangeC : Set.range (fun j ↦ (eC j).val) ⊆ T := by rintro _ ⟨j, rfl⟩; exact (eC j).property
  have hdisj : Disjoint (Set.range fun i ↦ (eR i).val) (Set.range fun j ↦ (eC j).val) :=
    hbip.disjoint.mono hrangeR hrangeC
  have hindR : G.IsIndepSet (Set.range fun i ↦ (eR i).val) := fun x hx y hy _ hadj ↦
    Set.disjoint_left.mp hbip.disjoint (hrangeR hy) (hbip.mem_of_mem_adj (hrangeR hx) hadj)
  have hindC : G.IsIndepSet (Set.range fun j ↦ (eC j).val) := fun x hx y hy _ hadj ↦
    Set.disjoint_left.mp hbip.symm.disjoint (hrangeC hy)
      (hbip.symm.mem_of_mem_adj (hrangeC hx) hadj)
  exact ⟨S, T, hbip, hcov, _, _, eR, eC, M, hM,
    not_hasGammaSubmatrix_of_isDoublyLexical hG heR_inj heC_inj hdisj hindR hindC hM hDL⟩

end DoublyLexical

end SimpleGraph
