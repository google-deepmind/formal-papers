module

public import PaperLib.Combinatorics.SimpleGraph.ThresholdGraph
public import PaperLib.Combinatorics.StructuralDecomposition.Split
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Alternating 4-Cycles, Threshold Graph Characterization, and Creation Sequences

This module develops the forbidden induced-subgraph and sequential construction theory of
threshold graphs on canonical `SimpleGraph` carriers:

1. **Alternating 4-cycles (`def:at_alternating_four_cycle`, `prop:at_alternating_properties`,
   `prop:at_alternating_embeddings`)**:
   `SimpleGraph.IsAlternatingFourCycle` and `SimpleGraph.HasAlternatingFourCycle`, decidability,
   symmetries, complement invariance, pullback along induced embeddings and graph isomorphisms,
   and equivalence with induced embeddings of `pathGraph 4`, `cycleGraph 4`, or `twoK2Graph`.
2. **Chvátal–Hammer / Mahadev–Peled characterization (`thm:at_mahadev_peled`)**:
   Threshold graphs avoid alternating 4-cycles on arbitrary vertex types, finite nonempty
   alternating-4-cycle-free graphs have an isolated or universal vertex, and finite threshold
   graphs are characterized by `{pathGraph 4, cycleGraph 4, twoK2Graph}`-freeness.
3. **Creation sequences and star graphs (`def:at_creation_graph`, `thm:at_creation_and_stars`)**:
   `SimpleGraph.creationGraph` on `Fin bs.length`, proof that creation graphs and star graphs
   are threshold, and sequential characterization of finite threshold graphs.
4. **Concrete witnesses (`rem:at_witnesses`)**:
   Alternating-4-cycle-freeness and creation isomorphism for `diamondGraph`, and non-thresholdness
   of `twoK2Graph`.

## Main declarations

- `SimpleGraph.IsAlternatingFourCycle`, `SimpleGraph.HasAlternatingFourCycle`
- `SimpleGraph.hasAlternatingFourCycle_iff_exists_embedding`,
  `SimpleGraph.not_hasAlternatingFourCycle_iff_isEmpty_embeddings`
- `SimpleGraph.exists_isIsolated_or_isUniversal_of_not_hasAlternatingFourCycle`,
  `SimpleGraph.IsThresholdGraph.not_hasAlternatingFourCycle`,
  `SimpleGraph.isThresholdGraph_of_not_hasAlternatingFourCycle`,
  `SimpleGraph.isThresholdGraph_iff_not_hasAlternatingFourCycle`,
  `SimpleGraph.isThresholdGraph_iff_isEmpty_forbidden_embeddings`
- `SimpleGraph.creationGraph`, `SimpleGraph.creationGraph_isThresholdGraph`,
  `SimpleGraph.isThresholdGraph_iff_exists_iso_creationGraph`,
  `SimpleGraph.isThresholdGraph_starGraph`
- `SimpleGraph.not_hasAlternatingFourCycle_diamondGraph`,
  `SimpleGraph.hasAlternatingFourCycle_twoK2Graph`, `SimpleGraph.twoK2Graph_not_isThresholdGraph`,
  `SimpleGraph.creationGraphDiamondIso`

## References

* Rameez Raja, Samir Ahmad Wagay, *Realization of zero-divisor graphs of finite commutative
  rings as threshold graphs*, arXiv:2203.14217 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section AlternatingFourCycle

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-! ### Alternating 4-cycles and forbidden induced subgraphs -/

/-- Four pairwise distinct vertices `(a, b, c, d)` form an alternating 4-cycle in `G` when
`a` is adjacent to `b`, `c` is adjacent to `d`, `a` is non-adjacent to `c`, and `b` is
non-adjacent to `d`. -/
def IsAlternatingFourCycle (G : SimpleGraph V) (a b c d : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.Adj a b ∧ G.Adj c d ∧ ¬ G.Adj a c ∧ ¬ G.Adj b d

/-- Definitional expansion of `SimpleGraph.IsAlternatingFourCycle`. -/
lemma isAlternatingFourCycle_def (G : SimpleGraph V) (a b c d : V) :
    G.IsAlternatingFourCycle a b c d =
      (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj a b ∧ G.Adj c d ∧ ¬ G.Adj a c ∧ ¬ G.Adj b d) := by rfl

/-- Logical characterization of `SimpleGraph.IsAlternatingFourCycle`. -/
@[simp, grind =]
theorem isAlternatingFourCycle_iff {a b c d : V} :
    G.IsAlternatingFourCycle a b c d ↔
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj a b ∧ G.Adj c d ∧ ¬ G.Adj a c ∧ ¬ G.Adj b d := by rfl

/-- Decidable instance for `SimpleGraph.IsAlternatingFourCycle`. -/
instance instDecidableIsAlternatingFourCycle (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (a b c d : V) : Decidable (G.IsAlternatingFourCycle a b c d) :=
  decidable_of_iff' _ isAlternatingFourCycle_iff

/-- Swapping the two edges `(a, b)` and `(c, d)` preserves `IsAlternatingFourCycle`. -/
theorem IsAlternatingFourCycle.symm {a b c d : V} (h : G.IsAlternatingFourCycle a b c d) :
    G.IsAlternatingFourCycle c d a b := by
  rw [isAlternatingFourCycle_iff] at h ⊢
  rcases h with ⟨hab, hac, had, hbc, hbd, hcd, eab, ecd, nac, nbd⟩
  exact ⟨hcd, hac.symm, hbc.symm, had.symm, hbd.symm, hab, ecd, eab,
    fun h ↦ nac h.symm, fun h ↦ nbd h.symm⟩

/-- Reversing both edges `(a, b)` and `(c, d)` preserves `IsAlternatingFourCycle`. -/
theorem IsAlternatingFourCycle.flip {a b c d : V} (h : G.IsAlternatingFourCycle a b c d) :
    G.IsAlternatingFourCycle b a d c := by
  rw [isAlternatingFourCycle_iff] at h ⊢
  rcases h with ⟨hab, hac, had, hbc, hbd, hcd, eab, ecd, nac, nbd⟩
  exact ⟨hab.symm, hbd, hbc, had, hac, hcd.symm, eab.symm, ecd.symm, nbd, nac⟩

/-- Swapping the right edge endpoints `(c, d)` preserves `IsAlternatingFourCycle` whenever the
remaining two cross-pairs `(a, d)` and `(b, c)` are non-adjacent. -/
theorem IsAlternatingFourCycle.symm_right {a b c d : V} (h : G.IsAlternatingFourCycle a b c d)
    (had : ¬ G.Adj a d) (hbc : ¬ G.Adj b c) : G.IsAlternatingFourCycle a b d c := by
  rw [isAlternatingFourCycle_iff] at h ⊢
  rcases h with ⟨hab, hac, had_ne, hbc_ne, hbd, hcd, eab, ecd, _, _⟩
  exact ⟨hab, had_ne, hac, hbd, hbc_ne, hcd.symm, eab, ecd.symm, had, hbc⟩

/-- Taking graph complements converts an alternating 4-cycle `(a, b, c, d)` in `G` into
`(a, c, b, d)` in `Gᶜ`. -/
theorem IsAlternatingFourCycle.compl {a b c d : V} (h : G.IsAlternatingFourCycle a b c d) :
    Gᶜ.IsAlternatingFourCycle a c b d := by
  rw [isAlternatingFourCycle_iff] at h ⊢
  rcases h with ⟨hab, hac, had, hbc, hbd, hcd, eab, ecd, nac, nbd⟩
  refine ⟨hac, hab, had, hbc.symm, hcd, hbd, ?_, ?_, ?_, ?_⟩ <;> simp [*, compl_adj]

/-- An induced graph embedding preserves `IsAlternatingFourCycle`. -/
theorem Embedding.isAlternatingFourCycle (f : H ↪g G) {a b c d : W}
    (h : H.IsAlternatingFourCycle a b c d) :
    G.IsAlternatingFourCycle (f a) (f b) (f c) (f d) := by
  rw [isAlternatingFourCycle_iff] at h ⊢
  rcases h with ⟨hab, hac, had, hbc, hbd, hcd, eab, ecd, nac, nbd⟩
  exact ⟨f.injective.ne hab, f.injective.ne hac, f.injective.ne had,
    f.injective.ne hbc, f.injective.ne hbd, f.injective.ne hcd,
    f.map_adj_iff.mpr eab, f.map_adj_iff.mpr ecd,
    mt f.map_adj_iff.mp nac, mt f.map_adj_iff.mp nbd⟩

/-- An alternating 4-cycle contained in `S : Set V` restricts to `G.induce S`. -/
theorem IsAlternatingFourCycle.induce {S : Set V} {a b c d : V}
    (h : G.IsAlternatingFourCycle a b c d) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hd : d ∈ S) : (G.induce S).IsAlternatingFourCycle ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ := by
  rw [isAlternatingFourCycle_iff] at h ⊢
  rcases h with ⟨hab, hac, had, hbc, hbd, hcd, eab, ecd, nac, nbd⟩
  exact ⟨fun e ↦ hab (congrArg Subtype.val e), fun e ↦ hac (congrArg Subtype.val e),
    fun e ↦ had (congrArg Subtype.val e), fun e ↦ hbc (congrArg Subtype.val e),
    fun e ↦ hbd (congrArg Subtype.val e), fun e ↦ hcd (congrArg Subtype.val e),
    eab, ecd, nac, nbd⟩

/-- A simple graph `G` has an alternating 4-cycle if there exist four vertices satisfying
`SimpleGraph.IsAlternatingFourCycle`. -/
def HasAlternatingFourCycle (G : SimpleGraph V) : Prop :=
  ∃ a b c d : V, G.IsAlternatingFourCycle a b c d

/-- Definitional expansion of `SimpleGraph.HasAlternatingFourCycle`. -/
lemma hasAlternatingFourCycle_def (G : SimpleGraph V) :
    G.HasAlternatingFourCycle = ∃ a b c d : V, G.IsAlternatingFourCycle a b c d := by rfl

/-- Logical characterization of `SimpleGraph.HasAlternatingFourCycle`. -/
@[simp, grind =]
theorem hasAlternatingFourCycle_iff :
    G.HasAlternatingFourCycle ↔ ∃ a b c d : V, G.IsAlternatingFourCycle a b c d := by rfl

/-- An induced graph embedding pushes forward `HasAlternatingFourCycle`. -/
theorem Embedding.hasAlternatingFourCycle (f : H ↪g G) (hH : H.HasAlternatingFourCycle) :
    G.HasAlternatingFourCycle := by
  rcases hH with ⟨a, b, c, d, h⟩
  exact ⟨f a, f b, f c, f d, f.isAlternatingFourCycle h⟩

/-- Having an alternating 4-cycle is invariant under graph isomorphism. -/
theorem Iso.hasAlternatingFourCycle_iff (e : G ≃g H) :
    G.HasAlternatingFourCycle ↔ H.HasAlternatingFourCycle :=
  ⟨e.toEmbedding.hasAlternatingFourCycle, e.symm.toEmbedding.hasAlternatingFourCycle⟩

/-- A graph has an alternating 4-cycle if and only if its complement does. -/
theorem hasAlternatingFourCycle_compl :
    Gᶜ.HasAlternatingFourCycle ↔ G.HasAlternatingFourCycle := by
  refine ⟨fun ⟨a, b, c, d, h⟩ ↦ ?_, fun ⟨a, b, c, d, h⟩ ↦ ⟨a, c, b, d, h.compl⟩⟩
  have hc := h.compl
  rw [compl_compl] at hc
  exact ⟨a, c, b, d, hc⟩

/-- An induced `pathGraph 4` produces an alternating 4-cycle. -/
theorem HasAlternatingFourCycle.of_pathGraph_four (h : Nonempty (pathGraph 4 ↪g G)) :
    G.HasAlternatingFourCycle := by
  rcases h with ⟨f⟩
  exact ⟨f 0, f 1, f 2, f 3, f.isAlternatingFourCycle (by decide)⟩

/-- An induced `cycleGraph 4` produces an alternating 4-cycle. -/
theorem HasAlternatingFourCycle.of_cycleGraph_four (h : Nonempty (cycleGraph 4 ↪g G)) :
    G.HasAlternatingFourCycle := by
  rcases h with ⟨f⟩
  exact ⟨f 0, f 1, f 2, f 3, f.isAlternatingFourCycle (by decide)⟩

/-- An induced `twoK2Graph` produces an alternating 4-cycle. -/
theorem HasAlternatingFourCycle.of_twoK2Graph (h : Nonempty (twoK2Graph ↪g G)) :
    G.HasAlternatingFourCycle := by
  rcases h with ⟨f⟩
  exact ⟨f (.inl 0), f (.inl 1), f (.inr 0), f (.inr 1), f.isAlternatingFourCycle (by decide)⟩

private def pathFourEmbeddingOfAlt {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (eab : G.Adj a b) (ebc : G.Adj b c)
    (ecd : G.Adj c d) (nac : ¬ G.Adj a c) (nad : ¬ G.Adj a d) (nbd : ¬ G.Adj b d) :
    pathGraph 4 ↪g G where
  toFun | 0 => a | 1 => b | 2 => c | 3 => d
  inj' i j heq := by
    fin_cases i <;> fin_cases j <;> dsimp at heq <;>
      first | rfl | exact absurd heq (by first
        | exact hab | exact hab.symm | exact hac | exact hac.symm | exact had | exact had.symm
        | exact hbc | exact hbc.symm | exact hbd | exact hbd.symm | exact hcd | exact hcd.symm)
  map_rel_iff' {i j} := by
    have hba := eab.symm; have hcb := ebc.symm; have hdc := ecd.symm
    have nca : ¬ G.Adj c a := fun h ↦ nac h.symm
    have nda : ¬ G.Adj d a := fun h ↦ nad h.symm
    have ndb : ¬ G.Adj d b := fun h ↦ nbd h.symm
    have naa := G.loopless.irrefl a; have nbb := G.loopless.irrefl b
    have ncc := G.loopless.irrefl c; have ndd := G.loopless.irrefl d
    fin_cases i <;> fin_cases j <;> dsimp <;>
      first | exact iff_of_true (by assumption) (by decide)
            | exact iff_of_false (by assumption) (by decide)

private def cycleFourEmbeddingOfAlt {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (eab : G.Adj a b) (ebc : G.Adj b c)
    (ecd : G.Adj c d) (eda : G.Adj d a) (nac : ¬ G.Adj a c) (nbd : ¬ G.Adj b d) :
    cycleGraph 4 ↪g G where
  toFun | 0 => a | 1 => b | 2 => c | 3 => d
  inj' i j heq := by
    fin_cases i <;> fin_cases j <;> dsimp at heq <;>
      first | rfl | exact absurd heq (by first
        | exact hab | exact hab.symm | exact hac | exact hac.symm | exact had | exact had.symm
        | exact hbc | exact hbc.symm | exact hbd | exact hbd.symm | exact hcd | exact hcd.symm)
  map_rel_iff' {i j} := by
    have hba := eab.symm; have hcb := ebc.symm; have hdc := ecd.symm; have had' := eda.symm
    have nca : ¬ G.Adj c a := fun h ↦ nac h.symm
    have ndb : ¬ G.Adj d b := fun h ↦ nbd h.symm
    have naa := G.loopless.irrefl a; have nbb := G.loopless.irrefl b
    have ncc := G.loopless.irrefl c; have ndd := G.loopless.irrefl d
    fin_cases i <;> fin_cases j <;> dsimp <;>
      first | exact iff_of_true (by assumption) (by decide)
            | exact iff_of_false (by assumption) (by decide)

private def twoK2EmbeddingOfAlt {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (eab : G.Adj a b) (ecd : G.Adj c d)
    (nac : ¬ G.Adj a c) (nad : ¬ G.Adj a d) (nbc : ¬ G.Adj b c) (nbd : ¬ G.Adj b d) :
    twoK2Graph ↪g G where
  toFun | .inl 0 => a | .inl 1 => b | .inr 0 => c | .inr 1 => d
  inj' x y heq := by
    rcases x with u | u <;> rcases y with v | v <;> fin_cases u <;> fin_cases v <;>
      dsimp at heq <;> first | rfl | exact absurd heq (by first
        | exact hab | exact hab.symm | exact hac | exact hac.symm | exact had | exact had.symm
        | exact hbc | exact hbc.symm | exact hbd | exact hbd.symm | exact hcd | exact hcd.symm)
  map_rel_iff' {x y} := by
    have hba := eab.symm; have hdc := ecd.symm
    have nca : ¬ G.Adj c a := fun h ↦ nac h.symm; have nda : ¬ G.Adj d a := fun h ↦ nad h.symm
    have ncb : ¬ G.Adj c b := fun h ↦ nbc h.symm; have ndb : ¬ G.Adj d b := fun h ↦ nbd h.symm
    have naa := G.loopless.irrefl a; have nbb := G.loopless.irrefl b
    have ncc := G.loopless.irrefl c; have ndd := G.loopless.irrefl d
    rcases x with u | u <;> rcases y with v | v <;> fin_cases u <;> fin_cases v <;> dsimp <;>
      first | exact iff_of_true (by assumption) (by decide)
            | exact iff_of_false (by assumption) (by decide)

/-- A simple graph `G` has an alternating 4-cycle if and only if at least one of
`pathGraph 4`, `cycleGraph 4`, or `twoK2Graph` embeds into `G` as an induced subgraph. -/
theorem hasAlternatingFourCycle_iff_exists_embedding :
    G.HasAlternatingFourCycle ↔
      Nonempty (pathGraph 4 ↪g G) ∨ Nonempty (cycleGraph 4 ↪g G) ∨ Nonempty (twoK2Graph ↪g G) := by
  refine ⟨fun ⟨a, b, c, d, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [isAlternatingFourCycle_iff] at h
    rcases h with ⟨hab, hac, had_ne, hbc_ne, hbd, hcd, eab, ecd, nac, nbd⟩
    by_cases had : G.Adj a d <;> by_cases hbc : G.Adj b c
    · exact .inr (.inl ⟨cycleFourEmbeddingOfAlt hab hac had_ne hbc_ne hbd hcd
        eab hbc ecd had.symm nac nbd⟩)
    · exact .inl ⟨pathFourEmbeddingOfAlt hab.symm hbd hbc_ne had_ne hac hcd.symm
        eab.symm had ecd.symm nbd hbc nac⟩
    · exact .inl ⟨pathFourEmbeddingOfAlt hab hac had_ne hbc_ne hbd hcd
        eab hbc ecd nac had nbd⟩
    · exact .inr (.inr ⟨twoK2EmbeddingOfAlt hab hac had_ne hbc_ne hbd hcd
        eab ecd nac had hbc nbd⟩)
  · rcases h with hP | hC | hK
    · exact HasAlternatingFourCycle.of_pathGraph_four hP
    · exact HasAlternatingFourCycle.of_cycleGraph_four hC
    · exact HasAlternatingFourCycle.of_twoK2Graph hK

/-- A simple graph `G` avoids alternating 4-cycles if and only if it excludes induced embeddings
of `pathGraph 4`, `cycleGraph 4`, and `twoK2Graph`. -/
theorem not_hasAlternatingFourCycle_iff_isEmpty_embeddings :
    ¬ G.HasAlternatingFourCycle ↔
      IsEmpty (pathGraph 4 ↪g G) ∧ IsEmpty (cycleGraph 4 ↪g G) ∧ IsEmpty (twoK2Graph ↪g G) := by
  rw [hasAlternatingFourCycle_iff_exists_embedding]
  simp only [not_or, not_nonempty_iff]

end AlternatingFourCycle

section MahadevPeled

universe u

variable {V : Type*} {G : SimpleGraph V}

/-! ### Chvátal–Hammer / Mahadev–Peled Theorem 1.2.4 -/

/-- Every finite nonempty simple graph without alternating 4-cycles contains either an isolated
vertex or a universal vertex. -/
theorem exists_isIsolated_or_isUniversal_of_not_hasAlternatingFourCycle
    [Finite V] [Nonempty V] (hG : ¬ G.HasAlternatingFourCycle) :
    ∃ v : V, G.IsIsolated v ∨ G.IsUniversal v := by
  by_cases hiso : ∃ v : V, G.IsIsolated v
  · obtain ⟨v, hv⟩ := hiso; exact ⟨v, .inl hv⟩
  · push Not at hiso
    cases nonempty_fintype V
    classical
    obtain ⟨v, _, hvmax⟩ :=
      Finset.exists_max_image (Finset.univ : Finset V) (fun u ↦ G.degree u) Finset.univ_nonempty
    refine ⟨v, .inr ?_⟩
    by_contra hnotUniv
    rw [IsUniversal] at hnotUniv
    push Not at hnotUniv
    obtain ⟨y, hvy, hnvy⟩ := hnotUniv
    have hny : ∃ x : V, G.Adj y x := by
      by_contra hnone; push Not at hnone; exact hiso y hnone
    obtain ⟨x, hyx⟩ := hny
    have hvx : G.Adj v x := by
      by_contra hnvx
      have hsub : G.neighborFinset v ⊆ G.neighborFinset y := by
        intro u hu
        rw [mem_neighborFinset] at hu ⊢
        by_contra hnuy
        have hux : u ≠ x := fun h ↦ hnvx (h ▸ hu)
        have huy : u ≠ y := fun h ↦ hnvy (h ▸ hu)
        have hvx_ne : v ≠ x := fun h ↦ hnvy (h ▸ hyx.symm)
        exact hG ⟨v, u, x, y, (isAlternatingFourCycle_iff).mpr
          ⟨hu.ne, hvx_ne, hvy, hux, huy, hyx.ne.symm, hu, hyx.symm, hnvx,
            fun h ↦ hnuy h.symm⟩⟩
      have hlt : G.degree v < G.degree y := by
        simp only [← card_neighborFinset_eq_degree]
        exact Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub |>.mpr
          ⟨x, (mem_neighborFinset G y x).mpr hyx, fun h ↦ hnvx ((mem_neighborFinset G v x).mp h)⟩)
      exact absurd (hvmax y (Finset.mem_univ y)) (not_le_of_gt hlt)
    have hsub : insert v (insert y ((G.neighborFinset v).erase x)) ⊆ G.neighborFinset x := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_erase, mem_neighborFinset] at hz ⊢
      rcases hz with rfl | rfl | ⟨hzx, hvz⟩
      · exact hvx.symm
      · exact hyx.symm
      · by_contra hnxz
        exact hG ⟨v, z, y, x, (isAlternatingFourCycle_iff).mpr
          ⟨hvz.ne, hvy, hvx.ne, fun h ↦ hnvy (h ▸ hvz), hzx, hyx.ne, hvz, hyx, hnvy,
            fun h ↦ hnxz h.symm⟩⟩
    have hx_mem : x ∈ G.neighborFinset v := (mem_neighborFinset G v x).mpr hvx
    have hv_not : v ∉ insert y ((G.neighborFinset v).erase x) := by
      simp only [Finset.mem_insert, Finset.mem_erase, mem_neighborFinset]
      rintro (rfl | ⟨_, hvv⟩)
      · exact hvy rfl
      · exact G.loopless.irrefl v hvv
    have hy_not : y ∉ (G.neighborFinset v).erase x := by
      simp only [Finset.mem_erase, mem_neighborFinset]; exact fun ⟨_, h⟩ ↦ hnvy h
    have hcard_pos : 1 ≤ G.degree v := by
      rw [← card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨x, hx_mem⟩
    have hlt : G.degree v < G.degree x := by
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hv_not, Finset.card_insert_of_notMem hy_not,
        Finset.card_erase_of_mem hx_mem, card_neighborFinset_eq_degree,
        card_neighborFinset_eq_degree] at hcard
      omega
    exact absurd (hvmax x (Finset.mem_univ x)) (not_le_of_gt hlt)

/-- Every threshold graph (on an arbitrary, possibly infinite vertex type) is free of alternating
4-cycles. -/
theorem IsThresholdGraph.not_hasAlternatingFourCycle (hG : G.IsThresholdGraph) :
    ¬ G.HasAlternatingFourCycle := by
  rintro ⟨a, b, c, d, h⟩
  rcases hG with ⟨w, t, rfl⟩
  rw [isAlternatingFourCycle_iff] at h
  rcases h with ⟨_, hac, _, _, hbd, _, eab, ecd, nac, nbd⟩
  have h1 : t < w a + w b := (weightedThresholdGraph_adj.mp eab).2
  have h2 : t < w c + w d := (weightedThresholdGraph_adj.mp ecd).2
  have h3 : w a + w c ≤ t := by
    by_contra hgt; exact nac (weightedThresholdGraph_adj.mpr ⟨hac, lt_of_not_ge hgt⟩)
  have h4 : w b + w d ≤ t := by
    by_contra hgt; exact nbd (weightedThresholdGraph_adj.mpr ⟨hbd, lt_of_not_ge hgt⟩)
  linarith

private lemma isThresholdGraph_of_card_eq_of_not_hasAlternatingFourCycle :
    ∀ (n : ℕ) {W : Type u} [Fintype W], Fintype.card W = n →
      ∀ {H : SimpleGraph W}, ¬ H.HasAlternatingFourCycle → H.IsThresholdGraph := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ hcard H hH
    classical
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
      have hbot : H = ⊥ := by ext x; exact isEmptyElim x
      rw [hbot]; exact isThresholdGraph_bot
    · have : Nonempty W := Fintype.card_pos_iff.mp (hcard ▸ hn)
      obtain ⟨v, hv⟩ := exists_isIsolated_or_isUniversal_of_not_hasAlternatingFourCycle hH
      let S : Set W := {v}ᶜ
      have hHS : ¬ (H.induce S).HasAlternatingFourCycle := fun h ↦
        hH ((Embedding.induce S).hasAlternatingFourCycle h)
      have hcardS : Fintype.card S < n := by
        have hsc : Fintype.card S = Fintype.card W - 1 := by
          change Fintype.card {x : W // ¬ x = v} = Fintype.card W - 1
          rw [Fintype.card_subtype_compl]; simp
        omega
      obtain ⟨w', t', hw'⟩ := ih (Fintype.card S) hcardS rfl hHS
      let M : ℝ := 1 + |t'| + ∑ s : S, |w' s|
      have hsum_bound : ∀ s : S, |w' s| ≤ ∑ x : S, |w' x| := fun s ↦
        Finset.single_le_sum (fun x _ ↦ abs_nonneg (w' x)) (Finset.mem_univ s)
      have hsum_neg : ∀ s : S, -M + w' s ≤ t' := fun s ↦ by
        have := (le_abs_self (w' s)).trans (hsum_bound s); have := neg_abs_le t'; linarith
      have hsum_pos : ∀ s : S, t' < M + w' s := fun s ↦ by
        have := neg_abs_le (w' s); have := hsum_bound s; have := le_abs_self t'; linarith
      rcases hv with hiso | huniv
      · refine ⟨fun x ↦ if hx : x = v then -M else w' ⟨x, hx⟩, t', ?_⟩
        ext a b
        rw [weightedThresholdGraph_adj]
        by_cases ha : a = v
        · refine iff_of_false (ha ▸ hiso b) fun ⟨hab, hlt⟩ ↦ ?_
          rw [dite_eq_left ha, dite_eq_right (ha ▸ hab.symm)] at hlt
          exact absurd hlt (not_lt_of_ge (hsum_neg ⟨b, fun h ↦ hab (ha.trans h.symm)⟩))
        · by_cases hb : b = v
          · refine iff_of_false (fun h ↦ (hb ▸ hiso a) h.symm) fun ⟨_, hlt⟩ ↦ ?_
            rw [dite_eq_right ha, dite_eq_left hb] at hlt
            exact absurd hlt (not_lt_of_ge (by linarith [hsum_neg ⟨a, ha⟩]))
          · have hadj : H.Adj a b ↔ (H.induce S).Adj ⟨a, ha⟩ ⟨b, hb⟩ := Iff.rfl
            rw [hadj, hw', weightedThresholdGraph_adj, dite_eq_right ha, dite_eq_right hb]
            simp [Subtype.ext_iff]
      · refine ⟨fun x ↦ if hx : x = v then M else w' ⟨x, hx⟩, t', ?_⟩
        ext a b
        rw [weightedThresholdGraph_adj]
        by_cases ha : a = v
        · by_cases hb : b = v
          · rw [ha, hb]; simp
          · refine iff_of_true (ha ▸ huniv (Ne.symm hb)) ⟨ha ▸ Ne.symm hb, ?_⟩
            rw [dite_eq_left ha, dite_eq_right hb]; exact hsum_pos ⟨b, hb⟩
        · by_cases hb : b = v
          · refine iff_of_true (hb ▸ (huniv (Ne.symm ha)).symm) ⟨hb ▸ ha, ?_⟩
            rw [dite_eq_right ha, dite_eq_left hb]; linarith [hsum_pos ⟨a, ha⟩]
          · have hadj : H.Adj a b ↔ (H.induce S).Adj ⟨a, ha⟩ ⟨b, hb⟩ := Iff.rfl
            rw [hadj, hw', weightedThresholdGraph_adj, dite_eq_right ha, dite_eq_right hb]
            simp [Subtype.ext_iff]

/-- **Chvátal–Hammer / Mahadev–Peled Theorem (sufficient direction)**: every finite simple graph
without alternating 4-cycles is a threshold graph. -/
theorem isThresholdGraph_of_not_hasAlternatingFourCycle [Finite V]
    (hG : ¬ G.HasAlternatingFourCycle) : G.IsThresholdGraph := by
  cases nonempty_fintype V
  exact isThresholdGraph_of_card_eq_of_not_hasAlternatingFourCycle (Fintype.card V) rfl hG

/-- **Chvátal–Hammer / Mahadev–Peled Theorem**: a finite simple graph is a threshold graph if and
only if it has no alternating 4-cycle. -/
theorem isThresholdGraph_iff_not_hasAlternatingFourCycle [Finite V] :
    G.IsThresholdGraph ↔ ¬ G.HasAlternatingFourCycle :=
  ⟨IsThresholdGraph.not_hasAlternatingFourCycle, isThresholdGraph_of_not_hasAlternatingFourCycle⟩

/-- **Chvátal–Hammer Forbidden Induced-Subgraph Characterization**: a finite simple graph is a
threshold graph if and only if it excludes induced copies of `pathGraph 4`, `cycleGraph 4`, and
`twoK2Graph`. -/
theorem isThresholdGraph_iff_isEmpty_forbidden_embeddings [Finite V] :
    G.IsThresholdGraph ↔
      IsEmpty (pathGraph 4 ↪g G) ∧ IsEmpty (cycleGraph 4 ↪g G) ∧ IsEmpty (twoK2Graph ↪g G) :=
  isThresholdGraph_iff_not_hasAlternatingFourCycle.trans
    not_hasAlternatingFourCycle_iff_isEmpty_embeddings

end MahadevPeled

section CreationSequences

universe u

variable {V : Type*} {G : SimpleGraph V}

/-! ### Creation sequences and star graphs -/

/-- The creation-sequence graph associated with `bs : List Bool` on vertex set `Fin bs.length`:
distinct vertices `i ≠ j` are adjacent if and only if `bs[max i.1 j.1] = true`. Thus, adding
vertex `k ≥ 1` with `bs[k] = false` attaches an isolated vertex, while `bs[k] = true` attaches a
universal vertex among `{0, ..., k}`. -/
@[expose] def creationGraph (bs : List Bool) : SimpleGraph (Fin bs.length) where
  Adj i j := i ≠ j ∧ bs[max i.val j.val]'(max_lt i.isLt j.isLt) = true
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [max_comm] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance for `SimpleGraph.creationGraph`. -/
instance instDecidableRelCreationGraphAdj (bs : List Bool) :
    DecidableRel (creationGraph bs).Adj :=
  fun i j ↦ inferInstanceAs
    (Decidable (i ≠ j ∧ bs[max i.val j.val]'(max_lt i.isLt j.isLt) = true))

/-- Definitional expansion of `SimpleGraph.creationGraph`. -/
lemma creationGraph_def (bs : List Bool) :
    creationGraph bs =
      { Adj := fun i j ↦ i ≠ j ∧ bs[max i.val j.val]'(max_lt i.isLt j.isLt) = true
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [max_comm] using h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

/-- Adjacency characterization of `SimpleGraph.creationGraph`. -/
@[simp, grind =]
theorem creationGraph_adj {bs : List Bool} {i j : Fin bs.length} :
    (creationGraph bs).Adj i j ↔
      i ≠ j ∧ bs[max i.val j.val]'(max_lt i.isLt j.isLt) = true := by rfl

/-- Every creation-sequence graph `creationGraph bs` is a threshold graph, realized by the
weights `if bs[i] then (i : ℝ) else -(i : ℝ)` with threshold `0`. -/
theorem creationGraph_isThresholdGraph (bs : List Bool) : (creationGraph bs).IsThresholdGraph := by
  let w : Fin bs.length → ℝ := fun i ↦ if bs[i.val] then (i.val : ℝ) else -(i.val : ℝ)
  refine ⟨w, 0, ?_⟩
  ext i j
  rw [creationGraph_adj, weightedThresholdGraph_adj]
  by_cases hij : i = j
  · subst hij; simp
  · have hlt : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hij)
    suffices h : (bs[max i.val j.val]'(max_lt i.isLt j.isLt) = true) ↔ 0 < w i + w j by
      exact ⟨fun ⟨_, hb⟩ ↦ ⟨hij, h.mp hb⟩, fun ⟨_, hw⟩ ↦ ⟨hij, h.mpr hw⟩⟩
    have aux {a b : Fin bs.length} (hab : a.val < b.val) :
        bs[b.val] = true ↔ 0 < w a + w b := by
      have hdiff : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by exact_mod_cast hab
      have hwa_le : w a ≤ (a.val : ℝ) := by
        dsimp [w]; split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) a.val]
      have hwa_ge : -(a.val : ℝ) ≤ w a := by
        dsimp [w]; split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) a.val]
      cases hb : bs[b.val]
      · refine iff_of_false (by decide) ?_
        have hwb : w b = -(b.val : ℝ) := by simp [w, hb]
        linarith
      · refine iff_of_true rfl ?_
        have hwb : w b = (b.val : ℝ) := by simp [w, hb]
        linarith
    rcases hlt with h1 | h2
    · simp only [max_eq_right (le_of_lt h1)]
      exact aux h1
    · simp only [max_eq_left (le_of_lt h2), add_comm (w i) (w j)]
      exact aux h2

private lemma exists_iso_creationGraph_of_card_eq :
    ∀ (n : ℕ) {W : Type u} [Fintype W], Fintype.card W = n →
      ∀ {H : SimpleGraph W}, ¬ H.HasAlternatingFourCycle →
        ∃ bs : List Bool, Nonempty (H ≃g creationGraph bs) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ hcard H hH
    classical
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
      refine ⟨[], ⟨⟨Equiv.equivOfIsEmpty W (Fin 0), fun {a _} ↦ isEmptyElim a⟩⟩⟩
    · have : Nonempty W := Fintype.card_pos_iff.mp (hcard ▸ hn)
      obtain ⟨v, hv⟩ := exists_isIsolated_or_isUniversal_of_not_hasAlternatingFourCycle hH
      let S : Set W := {v}ᶜ
      have hHS : ¬ (H.induce S).HasAlternatingFourCycle := fun h ↦
        hH ((Embedding.induce S).hasAlternatingFourCycle h)
      have hcardS : Fintype.card S < n := by
        have hsc : Fintype.card S = Fintype.card W - 1 := by
          change Fintype.card {x : W // ¬ x = v} = Fintype.card W - 1
          rw [Fintype.card_subtype_compl]; simp
        omega
      obtain ⟨bs', ⟨e'⟩⟩ := ih (Fintype.card S) hcardS rfl hHS
      let b : Bool := if H.IsIsolated v then false else true
      let bs : List Bool := bs' ++ [b]
      have hlen : bs.length = bs'.length + 1 := List.length_append
      have hget_lt : ∀ {k : ℕ} (hk : k < bs'.length),
          bs[k]'(hlen ▸ Nat.lt_succ_of_lt hk) = bs'[k]'hk := fun {k} hk ↦ by
        simp [bs, List.getElem_append_left hk]
      have hget_last : bs[bs'.length]'(hlen ▸ Nat.lt_succ_self _) = b := by simp [bs]
      let toFun (x : W) : Fin bs.length :=
        if hx : x = v then ⟨bs'.length, hlen ▸ Nat.lt_succ_self _⟩
        else ⟨(e' ⟨x, hx⟩).val, hlen ▸ Nat.lt_succ_of_lt (e' ⟨x, hx⟩).isLt⟩
      let invFun (j : Fin bs.length) : W :=
        if hj : j.val < bs'.length then (e'.symm ⟨j.val, hj⟩).val else v
      have hvy_rel : ∀ {z : W} (hz : z ≠ v),
          (creationGraph bs).Adj (toFun v) (toFun z) ↔ H.Adj v z := fun {z} hz ↦ by
        rw [creationGraph_adj]
        have hz_lt : (e' ⟨z, hz⟩).val < bs'.length := (e' ⟨z, hz⟩).isLt
        have hto_v : toFun v = ⟨bs'.length, hlen ▸ Nat.lt_succ_self _⟩ := dite_eq_left rfl
        have hto_z : toFun z = ⟨(e' ⟨z, hz⟩).val, hlen ▸ Nat.lt_succ_of_lt hz_lt⟩ :=
          dite_eq_right hz
        have hne_fin : toFun v ≠ toFun z := by
          intro h; have hv1 := congrArg Fin.val h; rw [hto_v, hto_z] at hv1; dsimp at hv1; omega
        have hmax : max (toFun v).val (toFun z).val = bs'.length := by
          rw [hto_v, hto_z]; exact max_eq_left (le_of_lt hz_lt)
        simp only [hmax, hget_last]
        rcases hv with hiso | huniv
        · simp [b, hiso, hiso z]
        · have hnotiso : ¬ H.IsIsolated v := fun hiso' ↦ hiso' z (huniv (fun h ↦ hz h.symm))
          simp [b, hnotiso, huniv (fun h ↦ hz h.symm), hne_fin]
      refine ⟨bs, ⟨{
        toFun := toFun
        invFun := invFun
        left_inv := fun x ↦ by
          dsimp [toFun, invFun]
          by_cases hx : x = v
          · simp [hx]
          · have hlt : (e' ⟨x, hx⟩).val < bs'.length := (e' ⟨x, hx⟩).isLt
            simp [hx, hlt]
        right_inv := fun j ↦ by
          dsimp [toFun, invFun]
          by_cases hj : j.val < bs'.length
          · have hne : (e'.symm ⟨j.val, hj⟩).val ≠ v := (e'.symm ⟨j.val, hj⟩).property
            simp only [hj, ↓reduceDIte, hne, Subtype.coe_eta, e'.apply_symm_apply]
          · have hjlt : j.val < bs'.length + 1 := j.isLt.trans_eq hlen
            have hj_eq : j.val = bs'.length := by omega
            simp only [hj, ↓reduceDIte]; ext; simp [hj_eq]
        map_rel_iff' := fun {x y} ↦ by
          change (creationGraph bs).Adj (toFun x) (toFun y) ↔ H.Adj x y
          by_cases hx : x = v <;> by_cases hy : y = v
          · rw [hx, hy]; simp
          · rw [hx]; exact hvy_rel hy
          · rw [hy, adj_comm, H.adj_comm]; exact hvy_rel hx
          · rw [creationGraph_adj]
            have hx_lt : (e' ⟨x, hx⟩).val < bs'.length := (e' ⟨x, hx⟩).isLt
            have hy_lt : (e' ⟨y, hy⟩).val < bs'.length := (e' ⟨y, hy⟩).isLt
            have hto_x : toFun x = ⟨(e' ⟨x, hx⟩).val, hlen ▸ Nat.lt_succ_of_lt hx_lt⟩ :=
              dite_eq_right hx
            have hto_y : toFun y = ⟨(e' ⟨y, hy⟩).val, hlen ▸ Nat.lt_succ_of_lt hy_lt⟩ :=
              dite_eq_right hy
            have hne_iff : toFun x ≠ toFun y ↔ e' ⟨x, hx⟩ ≠ e' ⟨y, hy⟩ := by
              rw [hto_x, hto_y, ne_eq, ne_eq, Fin.ext_iff, Fin.ext_iff]
            have hadj_bs' :
                (creationGraph bs').Adj (e' ⟨x, hx⟩) (e' ⟨y, hy⟩) ↔ H.Adj x y := by
              rw [e'.map_adj_iff]; rfl
            rw [← hadj_bs', creationGraph_adj, hne_iff]
            have hmax_eq : max (toFun x).val (toFun y).val =
                max (e' ⟨x, hx⟩).val (e' ⟨y, hy⟩).val := by
              rw [hto_x, hto_y]
            simp only [hmax_eq, hget_lt (max_lt hx_lt hy_lt)] }⟩⟩

/-- **Creation-Sequence Characterization**: a finite simple graph is a threshold graph if and only
if it is isomorphic to `creationGraph bs` for some boolean creation sequence `bs`. -/
theorem isThresholdGraph_iff_exists_iso_creationGraph [Finite V] :
    G.IsThresholdGraph ↔ ∃ bs : List Bool, Nonempty (G ≃g creationGraph bs) := by
  refine ⟨fun hG ↦ ?_, fun ⟨bs, ⟨e⟩⟩ ↦ ?_⟩
  · cases nonempty_fintype V
    exact exists_iso_creationGraph_of_card_eq (Fintype.card V) rfl
      hG.not_hasAlternatingFourCycle
  · exact e.isThresholdGraph_iff.mpr (creationGraph_isThresholdGraph bs)

/-- Every star graph `starGraph r` on an arbitrary vertex type is a threshold graph. -/
private theorem isThresholdGraph_starGraph (r : V) : (starGraph r).IsThresholdGraph := by
  classical
  refine ⟨fun x ↦ if x = r then (1 : ℝ) else 0, 0, ?_⟩
  ext x y
  rw [starGraph_adj, weightedThresholdGraph_adj]
  by_cases hx : x = r <;> by_cases hy : y = r <;> simp [hx, hy]

end CreationSequences

section Witnesses

/-! ### Concrete alternating-4-cycle and creation-sequence witnesses -/

/-- `diamondGraph` on `Fin 4` avoids alternating 4-cycles. -/
theorem not_hasAlternatingFourCycle_diamondGraph : ¬ diamondGraph.HasAlternatingFourCycle :=
  isThresholdGraph_diamondGraph.not_hasAlternatingFourCycle

/-- `twoK2Graph` contains an alternating 4-cycle. -/
theorem hasAlternatingFourCycle_twoK2Graph : twoK2Graph.HasAlternatingFourCycle :=
  ⟨.inl 0, .inl 1, .inr 0, .inr 1, by decide⟩

/-- `twoK2Graph` is not a threshold graph. -/
theorem twoK2Graph_not_isThresholdGraph : ¬ twoK2Graph.IsThresholdGraph :=
  fun h ↦ h.not_hasAlternatingFourCycle hasAlternatingFourCycle_twoK2Graph

/-- Explicit graph isomorphism realizing `diamondGraph` via the creation sequence
`[false, false, true, true]`. -/
def creationGraphDiamondIso : creationGraph [false, false, true, true] ≃g diamondGraph where
  toFun | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2
  invFun | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

end Witnesses

end SimpleGraph
