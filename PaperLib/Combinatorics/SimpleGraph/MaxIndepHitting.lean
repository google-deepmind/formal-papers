module

public import PaperLib.Combinatorics.FractionalColoring.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Lattice.Fold

import PaperLib.Combinatorics.SimpleGraph.Kneser
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Maximum Independent Sets, Hitting Sets, Hajnal's Theorem, and Bollobás–Erdős–Tuza

Reusable foundations on finite simple graphs for maximum independent set transversals (hitting
sets), Hajnal's 1965 intersection–union inequality, and the Bollobás–Erdős–Tuza conjecture:

1. **Maximum independent sets**: `SimpleGraph.maxIndepFamily` as the finset of all independent sets
   of cardinality `G.indepNum`, with `_def`, `@[simp]` membership, nonemptiness, and equivalence
   with `SimpleGraph.IsMaximumIndepSet` and `SimpleGraph.IsNIndepSet`.
2. **Hitting sets and transversal number**: `SimpleGraph.IsMaxIndepTransversal` and
   `SimpleGraph.maxIndepHittingNum`, including monotonicity, closed-neighborhood hitting of every
   maximal and maximum independent set, degree upper bound `G.degree v + 1`, isomorphism
   invariance, and explicit `[IsEmpty V]` boundary behavior.
3. **Hajnal's intersection theorem (1965)**: `SimpleGraph.hajnal_inter_add_union_ge` showing
   `2 * α(G) ≤ |⋂ ℱ| + |⋃ ℱ|` for any nonempty subfamily `ℱ` of maximum independent sets,
   filtered and full-family corollaries, and the unconditional `maxIndepHittingNum = 1` theorem
   when `|V| < 2 * α(G)`.
4. **Bollobás–Erdős–Tuza Conjecture**: `SimpleGraph.BollobasErdosTuzaHittingConjecture`, its
   universe-polymorphic finite-graph characterization, and an unconditional proof of the
   `α > 1 / 2` regime via Hajnal's theorem.
5. **Nontrivial witnesses**: exact evaluations on `K_3`, `\overline{K}_3`, and `Fin 0`, plus a
   tight nontrivial `Fin 4` Hajnal intersection witness.

## Main declarations

- **Maximum independent sets**: `SimpleGraph.maxIndepFamily`, `SimpleGraph.maxIndepFamily_def`,
  `SimpleGraph.mem_maxIndepFamily_iff`, `SimpleGraph.isIndepSet_of_mem_maxIndepFamily`,
  `SimpleGraph.card_eq_indepNum_of_mem_maxIndepFamily`, `SimpleGraph.maxIndepFamily_nonempty`,
  `SimpleGraph.mem_maxIndepFamily_iff_isNIndepSet`,
  `SimpleGraph.mem_maxIndepFamily_iff_isMaximumIndepSet`.
- **Hitting sets & hitting number**: `SimpleGraph.IsMaxIndepTransversal`,
  `SimpleGraph.isMaxIndepTransversal_def`, `SimpleGraph.isMaxIndepTransversal_iff`,
  `SimpleGraph.isMaxIndepTransversal_iff_inter_nonempty`,
  `SimpleGraph.IsMaxIndepTransversal.mono`, `SimpleGraph.isMaxIndepTransversal_univ`,
  `SimpleGraph.exists_mem_insert_neighborFinset_of_maximal_isIndepSet`,
  `SimpleGraph.isMaxIndepTransversal_closedNeighbor`, `SimpleGraph.maxIndepHittingNum`,
  `SimpleGraph.maxIndepHittingNum_def`,
  `SimpleGraph.maxIndepHittingNum_le_of_isMaxIndepTransversal`,
  `SimpleGraph.exists_isMaxIndepTransversal_card_eq`, `SimpleGraph.le_maxIndepHittingNum_iff`,
  `SimpleGraph.maxIndepHittingNum_le_iff`, `SimpleGraph.maxIndepHittingNum_pos`,
  `SimpleGraph.maxIndepHittingNum_le_card`, `SimpleGraph.maxIndepHittingNum_of_isEmpty`,
  `SimpleGraph.maxIndepHittingNum_le_degree_add_one`,
  `SimpleGraph.isMaxIndepTransversal_map_iso_iff`, `SimpleGraph.maxIndepHittingNum_eq_of_iso`.
- **Hajnal's theorem**: `SimpleGraph.hajnal_inter_add_union_ge`,
  `SimpleGraph.hajnal_filter_card_inter_ge`, `SimpleGraph.hajnal_filter_int_sub_le_card_inter`,
  `SimpleGraph.hajnal_card_inter_maxIndepFamily_ge`,
  `SimpleGraph.maxIndepHittingNum_eq_one_of_card_lt_two_mul_indepNum`.
- **Bollobás–Erdős–Tuza Conjecture**: `SimpleGraph.BollobasErdosTuzaHittingConjecture`,
  `SimpleGraph.bollobasErdosTuzaHittingConjecture_def`,
  `SimpleGraph.bollobasErdosTuzaHittingConjecture_iff`,
  `SimpleGraph.bollobasErdosTuzaHittingConjecture_iff_forall_finite`,
  `SimpleGraph.bollobasErdosTuzaHitting_of_half_lt`.
- **Witnesses**: `SimpleGraph.maxIndepHittingNum_top`,
  `SimpleGraph.maxIndepHittingNum_top_fin_three`, `SimpleGraph.maxIndepHittingNum_bot_of_nonempty`,
  `SimpleGraph.maxIndepHittingNum_bot_fin_three`, `SimpleGraph.maxIndepHittingNum_empty_fin_zero`,
  `SimpleGraph.hajnal_witness_fin_four`, `SimpleGraph.exists_maxIndepHittingNum_eq_two_fin_four`.

## References

* Noga Alon, Ehud Friedgut, Gil Kalai, Guy Kindler, *The Success Probability in Levine’s Hat
  Problem, and Independent Sets in Graphs*, arXiv:2208.06858 (2022) (source licensed under CC BY
  4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Maximum Independent Sets -/

section MaxIndepSets

variable {V : Type*}

private lemma indepNum_pos_of_nonempty [Finite V] [Nonempty V] (G : SimpleGraph V) :
    0 < G.indepNum := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv : G.IsIndepSet (({v} : Finset V) : Set V) := by simp [IsIndepSet]
  have h1 : 1 ≤ G.indepNum := by simpa using hv.card_le_indepNum
  exact Nat.succ_le_iff.mp h1

variable [Fintype V]

/-- The finset of all maximum independent sets of a finite simple graph `G`, i.e., independent
subsets of `V` having cardinality equal to `G.indepNum`. -/
noncomputable def maxIndepFamily (G : SimpleGraph V) : Finset (Finset V) :=
  G.indepSets.filter fun I ↦ I.card = G.indepNum

/-- Definitional equation for `SimpleGraph.maxIndepFamily`. -/
theorem maxIndepFamily_def (G : SimpleGraph V) :
    G.maxIndepFamily = G.indepSets.filter fun I ↦ I.card = G.indepNum := by
  rw [maxIndepFamily]

@[simp, grind =]
theorem mem_maxIndepFamily_iff {G : SimpleGraph V} {I : Finset V} :
    I ∈ G.maxIndepFamily ↔ G.IsIndepSet (I : Set V) ∧ I.card = G.indepNum := by
  simp [maxIndepFamily_def]

/-- Every member of `G.maxIndepFamily` is an independent set of `G`. -/
theorem isIndepSet_of_mem_maxIndepFamily {G : SimpleGraph V} {I : Finset V}
    (hI : I ∈ G.maxIndepFamily) : G.IsIndepSet (I : Set V) :=
  (mem_maxIndepFamily_iff.mp hI).1

/-- Every member of `G.maxIndepFamily` has cardinality `G.indepNum`. -/
theorem card_eq_indepNum_of_mem_maxIndepFamily {G : SimpleGraph V} {I : Finset V}
    (hI : I ∈ G.maxIndepFamily) : I.card = G.indepNum :=
  (mem_maxIndepFamily_iff.mp hI).2

/-- A finset belongs to `G.maxIndepFamily` iff it is a `G.indepNum`-independent set of `G`. -/
theorem mem_maxIndepFamily_iff_isNIndepSet {G : SimpleGraph V} {I : Finset V} :
    I ∈ G.maxIndepFamily ↔ G.IsNIndepSet G.indepNum I := by
  rw [mem_maxIndepFamily_iff, isNIndepSet_iff]

/-- A finset belongs to `G.maxIndepFamily` iff it is a maximum independent set in the sense of
`SimpleGraph.IsMaximumIndepSet`. -/
theorem mem_maxIndepFamily_iff_isMaximumIndepSet {G : SimpleGraph V} {I : Finset V} :
    I ∈ G.maxIndepFamily ↔ G.IsMaximumIndepSet I := by
  rw [mem_maxIndepFamily_iff, isMaximumIndepSet_iff]
  constructor
  · rintro ⟨hI, hcard⟩
    exact ⟨hI, fun t ht ↦ hcard ▸ ht.card_le_indepNum⟩
  · rintro ⟨hI, hmax⟩
    exact ⟨hI, G.maximumIndepSet_card_eq_indepNum I ⟨hI, hmax⟩⟩

/-- Every finite simple graph has at least one maximum independent set (on an empty vertex type
this is the empty set). -/
theorem maxIndepFamily_nonempty (G : SimpleGraph V) : G.maxIndepFamily.Nonempty := by
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  exact ⟨I, mem_maxIndepFamily_iff_isNIndepSet.mpr hI⟩

/-- On a nonempty finite vertex type, every maximum independent set is nonempty. -/
theorem nonempty_of_mem_maxIndepFamily [Nonempty V] {G : SimpleGraph V} {I : Finset V}
    (hI : I ∈ G.maxIndepFamily) : I.Nonempty := by
  rw [← Finset.card_pos, card_eq_indepNum_of_mem_maxIndepFamily hI]
  exact indepNum_pos_of_nonempty G

/-- On an empty vertex type, the unique maximum independent set is `∅`. -/
theorem maxIndepFamily_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : G.maxIndepFamily = {∅} := by
  ext I
  rw [mem_maxIndepFamily_iff, Finset.mem_singleton, Subsingleton.elim I ∅]
  simp [IsIndepSet]

end MaxIndepSets

/-! ### 2. Hitting Sets and the Maximum-Independent Hitting Number -/

section HittingSets

variable {V W : Type*}

/-- On any graph, the closed neighborhood `insert v (G.neighborFinset v)` of any vertex `v` meets
every maximal independent set of `G`. -/
theorem exists_mem_insert_neighborFinset_of_maximal_isIndepSet {G : SimpleGraph V} [DecidableEq V]
    (v : V) [Fintype (G.neighborSet v)] {I : Finset V}
    (hI : Maximal G.IsIndepSet (I : Set V)) :
    ∃ u ∈ insert v (G.neighborFinset v), u ∈ I := by
  by_cases hv : v ∈ I
  · exact ⟨v, Finset.mem_insert_self v _, hv⟩
  · by_contra! hno
    have hdisj : ∀ w ∈ I, ¬ G.Adj v w := fun w hw hadj ↦
      hno w (Finset.mem_insert_of_mem ((G.mem_neighborFinset v w).mpr hadj)) hw
    have hins : G.IsIndepSet ((insert v I : Finset V) : Set V) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (hxy rfl).elim
      · exact hdisj y hy
      · exact fun hadj ↦ hdisj x hx hadj.symm
      · exact hI.prop hx hy hxy
    have hsub := hI.le_of_ge hins (by intro x hx; simp [hx])
    have hvI : v ∈ (I : Set V) := hsub (by simp)
    exact hv hvI

private lemma isIndepSet_map_iso_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (I : Finset V) :
    G'.IsIndepSet ((I.map e.toEquiv.toEmbedding : Finset W) : Set W) ↔
      G.IsIndepSet (I : Set V) := by
  simp only [Finset.coe_map, RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk, Set.mem_image,
    Finset.mem_coe, isIndepSet_iff, Set.Pairwise]
  constructor
  · intro h u hu v hv huv hadj
    exact h ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ (e.injective.ne huv) (e.map_adj_iff.mpr hadj)
  · rintro h x ⟨u, hu, rfl⟩ y ⟨v, hv, rfl⟩ hxy hadj
    exact h hu hv (fun h' ↦ hxy (congrArg e h')) (e.map_adj_iff.mp hadj)

variable [Fintype V]

/-- A vertex subset `H : Finset V` is a *maximum-independent hitting set* of `G` if `H`
intersects every maximum independent set of `G`. -/
def IsMaxIndepTransversal (G : SimpleGraph V) (H : Finset V) : Prop :=
  ∀ I ∈ G.maxIndepFamily, ¬ Disjoint H I

/-- Definitional equation for `SimpleGraph.IsMaxIndepTransversal`. -/
theorem isMaxIndepTransversal_def (G : SimpleGraph V) (H : Finset V) :
    G.IsMaxIndepTransversal H ↔ ∀ I ∈ G.maxIndepFamily, ¬ Disjoint H I :=
  Iff.rfl

/-- Elementwise characterization of `SimpleGraph.IsMaxIndepTransversal`. -/
theorem isMaxIndepTransversal_iff (G : SimpleGraph V) (H : Finset V) :
    G.IsMaxIndepTransversal H ↔ ∀ I ∈ G.maxIndepFamily, ∃ v ∈ H, v ∈ I := by
  simp only [isMaxIndepTransversal_def, Finset.not_disjoint_iff]

/-- Intersection-nonemptiness characterization of `SimpleGraph.IsMaxIndepTransversal`. -/
theorem isMaxIndepTransversal_iff_inter_nonempty [DecidableEq V] (G : SimpleGraph V)
    (H : Finset V) :
    G.IsMaxIndepTransversal H ↔ ∀ I ∈ G.maxIndepFamily, (H ∩ I).Nonempty := by
  simp only [isMaxIndepTransversal_def, Finset.not_disjoint_iff_nonempty_inter]

/-- Any superset of a maximum-independent hitting set is again a maximum-independent hitting
set. -/
theorem IsMaxIndepTransversal.mono {G : SimpleGraph V} {H₁ H₂ : Finset V} (hsub : H₁ ⊆ H₂)
    (hH₁ : G.IsMaxIndepTransversal H₁) : G.IsMaxIndepTransversal H₂ := by
  rw [isMaxIndepTransversal_def] at hH₁ ⊢
  intro I hI hdisj
  exact hH₁ I hI (hdisj.mono_left hsub)

/-- The empty set is never a maximum-independent hitting set (since `G.maxIndepFamily` is
nonempty). -/
theorem not_isMaxIndepTransversal_empty (G : SimpleGraph V) : ¬ G.IsMaxIndepTransversal ∅ := by
  rw [isMaxIndepTransversal_def]
  obtain ⟨I, hI⟩ := G.maxIndepFamily_nonempty
  exact fun h ↦ h I hI (Finset.disjoint_empty_left I)

/-- On an empty vertex type, no finset is a maximum-independent hitting set because `∅` is a
maximum independent set. -/
theorem not_isMaxIndepTransversal_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (H : Finset V) :
    ¬ G.IsMaxIndepTransversal H := by
  rw [Subsingleton.elim H ∅]
  exact G.not_isMaxIndepTransversal_empty

/-- On a nonempty finite vertex type, `Finset.univ` is a maximum-independent hitting set. -/
theorem isMaxIndepTransversal_univ [Nonempty V] (G : SimpleGraph V) :
    G.IsMaxIndepTransversal Finset.univ := by
  rw [isMaxIndepTransversal_iff]
  intro I hI
  obtain ⟨v, hv⟩ := nonempty_of_mem_maxIndepFamily hI
  exact ⟨v, Finset.mem_univ v, hv⟩

/-- For any vertex `v`, the closed neighborhood `insert v (G.neighborFinset v)` hits every
maximum independent set of `G`. -/
theorem isMaxIndepTransversal_closedNeighbor [DecidableEq V] (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] :
    G.IsMaxIndepTransversal (insert v (G.neighborFinset v)) := by
  rw [isMaxIndepTransversal_iff]
  intro I hI
  have hmax : Maximal G.IsIndepSet (I : Set V) :=
    ((mem_maxIndepFamily_iff_isMaximumIndepSet.mp hI).isMaximalIndepSet I)
  exact exists_mem_insert_neighborFinset_of_maximal_isIndepSet v hmax

/-- The *maximum-independent hitting number* of a finite simple graph `G`: the minimum
cardinality of a vertex set meeting every maximum independent set of `G` (returning `0` when
`V` is empty, where no hitting set exists). -/
noncomputable def maxIndepHittingNum (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ H : Finset V, G.IsMaxIndepTransversal H ∧ H.card = k}

/-- Definitional equation for `SimpleGraph.maxIndepHittingNum`. -/
theorem maxIndepHittingNum_def (G : SimpleGraph V) :
    G.maxIndepHittingNum =
      sInf {k : ℕ | ∃ H : Finset V, G.IsMaxIndepTransversal H ∧ H.card = k} := by
  rw [maxIndepHittingNum]

/-- Any maximum-independent hitting set `H` gives an upper bound `G.maxIndepHittingNum ≤ H.card`.
-/
theorem maxIndepHittingNum_le_of_isMaxIndepTransversal {G : SimpleGraph V} {H : Finset V}
    (hH : G.IsMaxIndepTransversal H) : G.maxIndepHittingNum ≤ H.card := by
  rw [maxIndepHittingNum_def]
  exact Nat.sInf_le ⟨H, hH, rfl⟩

/-- On a nonempty finite vertex type, `G.maxIndepHittingNum` is attained by some
maximum-independent hitting set. -/
theorem exists_isMaxIndepTransversal_card_eq [Nonempty V] (G : SimpleGraph V) :
    ∃ H : Finset V, G.IsMaxIndepTransversal H ∧ H.card = G.maxIndepHittingNum := by
  rw [maxIndepHittingNum_def]
  have hmem : (Fintype.card V) ∈
      {k : ℕ | ∃ H : Finset V, G.IsMaxIndepTransversal H ∧ H.card = k} :=
    ⟨Finset.univ, G.isMaxIndepTransversal_univ, Finset.card_univ⟩
  exact Nat.sInf_mem ⟨Fintype.card V, hmem⟩

/-- Lower-bound characterization of `G.maxIndepHittingNum` on a nonempty finite vertex type. -/
theorem le_maxIndepHittingNum_iff [Nonempty V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ G.maxIndepHittingNum ↔ ∀ H : Finset V, G.IsMaxIndepTransversal H → k ≤ H.card := by
  constructor
  · intro hk H hH
    exact hk.trans (maxIndepHittingNum_le_of_isMaxIndepTransversal hH)
  · intro h
    obtain ⟨H, hH, hcard⟩ := G.exists_isMaxIndepTransversal_card_eq
    exact hcard ▸ h H hH

/-- Upper-bound characterization of `G.maxIndepHittingNum` on a nonempty finite vertex type. -/
theorem maxIndepHittingNum_le_iff [Nonempty V] {G : SimpleGraph V} {k : ℕ} :
    G.maxIndepHittingNum ≤ k ↔ ∃ H : Finset V, G.IsMaxIndepTransversal H ∧ H.card ≤ k := by
  constructor
  · intro hk
    obtain ⟨H, hH, hcard⟩ := G.exists_isMaxIndepTransversal_card_eq
    exact ⟨H, hH, hcard ▸ hk⟩
  · rintro ⟨H, hH, hk⟩
    exact (maxIndepHittingNum_le_of_isMaxIndepTransversal hH).trans hk

/-- On a nonempty finite vertex type, `G.maxIndepHittingNum` is strictly positive. -/
theorem maxIndepHittingNum_pos [Nonempty V] (G : SimpleGraph V) : 0 < G.maxIndepHittingNum := by
  obtain ⟨H, hH, hcard⟩ := G.exists_isMaxIndepTransversal_card_eq
  rw [← hcard, Finset.card_pos, ← Finset.ne_empty_iff_nonempty]
  rintro rfl
  exact G.not_isMaxIndepTransversal_empty hH

/-- Every finite simple graph satisfies `G.maxIndepHittingNum ≤ Fintype.card V`. -/
theorem maxIndepHittingNum_le_card (G : SimpleGraph V) :
    G.maxIndepHittingNum ≤ Fintype.card V := by
  by_cases hV : Nonempty V
  · simpa using maxIndepHittingNum_le_of_isMaxIndepTransversal G.isMaxIndepTransversal_univ
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [maxIndepHittingNum_def]
    have hempty :
        {k : ℕ | ∃ H : Finset V, G.IsMaxIndepTransversal H ∧ H.card = k} = ∅ := by
      ext k
      simp [G.not_isMaxIndepTransversal_of_isEmpty]
    simp [hempty]

/-- On an empty vertex type, `G.maxIndepHittingNum` is `0` (as no hitting set exists). -/
@[simp]
theorem maxIndepHittingNum_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.maxIndepHittingNum = 0 :=
  Nat.le_zero.mp (by simpa using G.maxIndepHittingNum_le_card)

/-- For every vertex `v`, `G.maxIndepHittingNum ≤ G.degree v + 1`. -/
theorem maxIndepHittingNum_le_degree_add_one (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] :
    G.maxIndepHittingNum ≤ G.degree v + 1 := by
  classical
  have hle :=
    maxIndepHittingNum_le_of_isMaxIndepTransversal (G.isMaxIndepTransversal_closedNeighbor v)
  rwa [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
    G.card_neighborFinset_eq_degree] at hle

private lemma mem_maxIndepFamily_map_iso_iff [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (I : Finset V) :
    I.map e.toEquiv.toEmbedding ∈ G'.maxIndepFamily ↔ I ∈ G.maxIndepFamily := by
  rw [mem_maxIndepFamily_iff, mem_maxIndepFamily_iff, isIndepSet_map_iso_iff e,
    Finset.card_map, indepNum_eq_of_iso e]

/-- Graph isomorphisms preserve maximum-independent hitting sets. -/
theorem isMaxIndepTransversal_map_iso_iff [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (H : Finset V) :
    G'.IsMaxIndepTransversal (H.map e.toEquiv.toEmbedding) ↔ G.IsMaxIndepTransversal H := by
  rw [isMaxIndepTransversal_iff, isMaxIndepTransversal_iff]
  constructor
  · intro h I hI
    obtain ⟨w, hwH, hwI⟩ :=
      h (I.map e.toEquiv.toEmbedding) ((mem_maxIndepFamily_map_iso_iff e I).mpr hI)
    simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk] at hwH hwI
    obtain ⟨v, hvH, rfl⟩ := hwH
    obtain ⟨v', hvI, heq⟩ := hwI
    exact ⟨v, hvH, (e.injective heq) ▸ hvI⟩
  · intro h J hJ
    let I := J.map e.symm.toEquiv.toEmbedding
    have hI : I ∈ G.maxIndepFamily := by
      have := (mem_maxIndepFamily_map_iso_iff e.symm J).mpr hJ
      simpa [I] using this
    obtain ⟨v, hvH, hvI⟩ := h I hI
    refine ⟨e v, Finset.mem_map.mpr ⟨v, hvH, rfl⟩, ?_⟩
    simp only [I, Finset.mem_map, RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk] at hvI
    obtain ⟨w, hwJ, hwe⟩ := hvI
    have hew : e v = w := (e.toEquiv.apply_symm_apply w) ▸ congrArg e hwe.symm
    exact hew ▸ hwJ

/-- Graph isomorphisms preserve `SimpleGraph.maxIndepHittingNum`. -/
theorem maxIndepHittingNum_eq_of_iso [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') : G.maxIndepHittingNum = G'.maxIndepHittingNum := by
  have hset :
      {k : ℕ | ∃ H : Finset V, G.IsMaxIndepTransversal H ∧ H.card = k} =
        {k : ℕ | ∃ H' : Finset W, G'.IsMaxIndepTransversal H' ∧ H'.card = k} := by
    ext k
    constructor
    · rintro ⟨H, hH, rfl⟩
      exact ⟨H.map e.toEquiv.toEmbedding, (isMaxIndepTransversal_map_iso_iff e H).mpr hH,
        Finset.card_map _⟩
    · rintro ⟨H', hH', rfl⟩
      refine ⟨H'.map e.symm.toEquiv.toEmbedding, ?_, Finset.card_map _⟩
      exact (isMaxIndepTransversal_map_iso_iff e.symm H').mpr hH'
  simp only [maxIndepHittingNum_def, hset]

end HittingSets

/-! ### 3. Hajnal's Intersection Theorem (1965) -/

section Hajnal

variable {V : Type*} [Fintype V]

/-- **Hajnal's Theorem (1965)**: for any nonempty family `ℱ` of maximum independent sets of a
finite simple graph `G`,
`2 * G.indepNum ≤ (ℱ.inf' hℱ id).card + (ℱ.biUnion id).card`. -/
theorem hajnal_inter_add_union_ge [DecidableEq V] (G : SimpleGraph V)
    {ℱ : Finset (Finset V)} (hℱ : ℱ.Nonempty) (hsub : ℱ ⊆ G.maxIndepFamily) :
    2 * G.indepNum ≤ (ℱ.inf' hℱ id).card + (ℱ.biUnion id).card := by
  classical
  induction ℱ using Finset.induction_on with
  | empty => exact absurd rfl hℱ.ne_empty
  | @insert A ℱ' hAnot ih =>
    by_cases hℱ' : ℱ'.Nonempty
    · have hsub' : ℱ' ⊆ G.maxIndepFamily := (Finset.subset_insert A ℱ').trans hsub
      have hih := ih hℱ' hsub'
      have hA : A ∈ G.maxIndepFamily := hsub (Finset.mem_insert_self A ℱ')
      have hA_ind : G.IsIndepSet (A : Set V) := isIndepSet_of_mem_maxIndepFamily hA
      have hA_card : A.card = G.indepNum := card_eq_indepNum_of_mem_maxIndepFamily hA
      let I' : Finset V := ℱ'.inf' hℱ' id
      let U' : Finset V := ℱ'.biUnion id
      let S : Finset V := I' \ A
      let N_A : Finset V := A.filter fun u ↦ ∃ s ∈ S, G.Adj s u
      have hNA_sub_sdiff : N_A ⊆ A \ U' := by
        intro u hu
        simp only [N_A, Finset.mem_filter, Finset.mem_sdiff] at hu ⊢
        rcases hu with ⟨huA, s, hsS, hadj⟩
        refine ⟨huA, fun huU ↦ ?_⟩
        simp only [U', Finset.mem_biUnion, id_eq] at huU
        obtain ⟨M, hMℱ', huM⟩ := huU
        have hsI' : s ∈ I' := (Finset.mem_sdiff.mp hsS).1
        have hI'sub : I' ⊆ M := Finset.inf'_le id hMℱ'
        have hsM : s ∈ M := hI'sub hsI'
        have hM_ind : G.IsIndepSet (M : Set V) := isIndepSet_of_mem_maxIndepFamily (hsub' hMℱ')
        exact hM_ind hsM huM (G.ne_of_adj hadj) hadj
      have hJ_ind : G.IsIndepSet (((A \ N_A) ∪ S : Finset V) : Set V) := by
        intro x hx y hy hxy hadj
        simp only [Finset.coe_union, Finset.coe_sdiff, Set.mem_union, Set.mem_sdiff,
          Finset.mem_coe] at hx hy
        rcases hx with ⟨hxA, hxNA⟩ | hxS <;> rcases hy with ⟨hyA, hyNA⟩ | hyS
        · exact hA_ind hxA hyA hxy hadj
        · exact hxNA (show x ∈ N_A from Finset.mem_filter.mpr ⟨hxA, y, hyS, hadj.symm⟩)
        · exact hyNA (show y ∈ N_A from Finset.mem_filter.mpr ⟨hyA, x, hxS, hadj⟩)
        · obtain ⟨M, hMℱ'⟩ := hℱ'
          have hI'sub : I' ⊆ M := Finset.inf'_le id hMℱ'
          have hxM : x ∈ M := hI'sub (Finset.mem_sdiff.mp hxS).1
          have hyM : y ∈ M := hI'sub (Finset.mem_sdiff.mp hyS).1
          exact (isIndepSet_of_mem_maxIndepFamily (hsub' hMℱ')) hxM hyM hxy hadj
      have hJ_le : ((A \ N_A) ∪ S).card ≤ A.card :=
        hA_card ▸ hJ_ind.card_le_indepNum
      have hdisj : Disjoint (A \ N_A) S := by
        rw [Finset.disjoint_left]
        intro x hx hxS
        exact (Finset.mem_sdiff.mp hxS).2 (Finset.mem_sdiff.mp hx).1
      have hNA_sub_A : N_A ⊆ A := show N_A ⊆ A from Finset.filter_subset _ _
      have hcard_J : ((A \ N_A) ∪ S).card = (A \ N_A).card + S.card :=
        Finset.card_union_of_disjoint hdisj
      have hcard_A : (A \ N_A).card + N_A.card = A.card :=
        Finset.card_sdiff_add_card_eq_card hNA_sub_A
      have hS_le_NA : S.card ≤ N_A.card := by omega
      have hNA_le_sdiff : N_A.card ≤ (A \ U').card := Finset.card_le_card hNA_sub_sdiff
      have hS_le_sdiff : S.card ≤ (A \ U').card := hS_le_NA.trans hNA_le_sdiff
      have hI_eq : (insert A ℱ').inf' hℱ id = A ∩ I' := Finset.inf'_insert hℱ' id
      have hU_eq : (insert A ℱ').biUnion id = A ∪ U' := Finset.biUnion_insert
      have hI'_card : (A ∩ I').card + S.card = I'.card := by
        simpa [S, Finset.inter_comm] using Finset.card_inter_add_card_sdiff I' A
      have hU_card : (A ∪ U').card = (A \ U').card + U'.card :=
        (Finset.card_sdiff_add_card A U').symm
      have hih' : 2 * G.indepNum ≤ I'.card + U'.card := hih
      rw [hI_eq, hU_eq]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hℱ'
      subst hℱ'
      have hA : A ∈ G.maxIndepFamily := hsub (Finset.mem_insert_self A ∅)
      have hA_card : A.card = G.indepNum := card_eq_indepNum_of_mem_maxIndepFamily hA
      simp [hA_card, two_mul]

/-- Filtered version of Hajnal's theorem: if at least one maximum independent set is contained
in `C : Finset V`, then `2 * G.indepNum ≤ (ℳ.inf' hℳ id).card + C.card` for the subfamily
`ℳ := G.maxIndepFamily.filter (· ⊆ C)`. -/
theorem hajnal_filter_card_inter_ge [DecidableEq V] (G : SimpleGraph V) (C : Finset V)
    (hℳ : (G.maxIndepFamily.filter (· ⊆ C)).Nonempty) :
    2 * G.indepNum ≤ ((G.maxIndepFamily.filter (· ⊆ C)).inf' hℳ id).card + C.card := by
  have h := hajnal_inter_add_union_ge G hℳ (Finset.filter_subset _ _)
  have hunion_sub : (G.maxIndepFamily.filter (· ⊆ C)).biUnion id ⊆ C := by
    intro v hv
    simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq] at hv
    rcases hv with ⟨I, ⟨_, hIC⟩, hvI⟩
    exact hIC hvI
  exact h.trans (Nat.add_le_add_left (Finset.card_le_card hunion_sub) _)

/-- Integer-valued lower bound from Hajnal's theorem on `G.maxIndepFamily.filter (· ⊆ C)`,
avoiding natural-number truncated subtraction. -/
theorem hajnal_filter_int_sub_le_card_inter [DecidableEq V] (G : SimpleGraph V) (C : Finset V)
    (hℳ : (G.maxIndepFamily.filter (· ⊆ C)).Nonempty) :
    2 * (G.indepNum : ℤ) - (C.card : ℤ) ≤
      (((G.maxIndepFamily.filter (· ⊆ C)).inf' hℳ id).card : ℤ) := by
  have h := hajnal_filter_card_inter_ge G C hℳ
  omega

/-- Full-family Hajnal inequality: the intersection of all maximum independent sets of `G`
satisfies `2 * G.indepNum ≤ (G.maxIndepFamily.inf' G.maxIndepFamily_nonempty id).card + |V|`. -/
theorem hajnal_card_inter_maxIndepFamily_ge [DecidableEq V] (G : SimpleGraph V) :
    2 * G.indepNum ≤
      (G.maxIndepFamily.inf' G.maxIndepFamily_nonempty id).card + Fintype.card V := by
  have h := hajnal_inter_add_union_ge G G.maxIndepFamily_nonempty Finset.Subset.rfl
  exact h.trans (Nat.add_le_add_left (Finset.card_le_univ _) _)

/-- If `Fintype.card V < 2 * G.indepNum`, then all maximum independent sets share a common
vertex, so `G.maxIndepHittingNum = 1`. -/
theorem maxIndepHittingNum_eq_one_of_card_lt_two_mul_indepNum (G : SimpleGraph V)
    (h : Fintype.card V < 2 * G.indepNum) : G.maxIndepHittingNum = 1 := by
  classical
  have hV : Nonempty V := by
    by_contra hnot
    have : IsEmpty V := not_nonempty_iff.mp hnot
    simp [indepNum_of_isEmpty] at h
  have hne : (G.maxIndepFamily.inf' G.maxIndepFamily_nonempty id).Nonempty := by
    have hcard := G.hajnal_card_inter_maxIndepFamily_ge
    rw [← Finset.card_pos]
    omega
  obtain ⟨v, hv⟩ := hne
  have hhit : G.IsMaxIndepTransversal {v} := by
    rw [isMaxIndepTransversal_iff]
    intro I hI
    exact ⟨v, Finset.mem_singleton_self v, Finset.inf'_le id hI hv⟩
  have hle : G.maxIndepHittingNum ≤ 1 := by
    simpa using maxIndepHittingNum_le_of_isMaxIndepTransversal hhit
  have hpos : 1 ≤ G.maxIndepHittingNum := G.maxIndepHittingNum_pos
  omega

end Hajnal

/-! ### 4. The Bollobás–Erdős–Tuza Conjecture -/

section BollobasErdosTuza

/-- The **Bollobás–Erdős–Tuza Conjecture** (1992): for every `α > 0` and `ε > 0`, there exists
`n₀ : ℕ` such that every graph `G` on `n ≥ n₀` vertices with `α(G) ≥ α * n` admits a maximum
independent set hitting set of cardinality at most `ε * n`. -/
def BollobasErdosTuzaHittingConjecture : Prop :=
  ∀ α : ℝ, 0 < α → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    n₀ ≤ n → α * (n : ℝ) ≤ (G.indepNum : ℝ) → (G.maxIndepHittingNum : ℝ) ≤ ε * (n : ℝ)

/-- Definitional equality for `SimpleGraph.BollobasErdosTuzaHittingConjecture`. -/
theorem bollobasErdosTuzaHittingConjecture_def :
    BollobasErdosTuzaHittingConjecture =
      (∀ α : ℝ, 0 < α → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        n₀ ≤ n → α * (n : ℝ) ≤ (G.indepNum : ℝ) →
          (G.maxIndepHittingNum : ℝ) ≤ ε * (n : ℝ)) := by
  rw [BollobasErdosTuzaHittingConjecture]

/-- Logical equivalence unfolding `SimpleGraph.BollobasErdosTuzaHittingConjecture`. -/
theorem bollobasErdosTuzaHittingConjecture_iff :
    BollobasErdosTuzaHittingConjecture ↔
      ∀ α : ℝ, 0 < α → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        n₀ ≤ n → α * (n : ℝ) ≤ (G.indepNum : ℝ) → (G.maxIndepHittingNum : ℝ) ≤ ε * (n : ℝ) :=
  Iff.rfl

/-- Universe-polymorphic characterization of `SimpleGraph.BollobasErdosTuzaHittingConjecture` over
arbitrary finite vertex types. -/
theorem bollobasErdosTuzaHittingConjecture_iff_forall_finite.{u} :
    BollobasErdosTuzaHittingConjecture ↔
      ∀ α : ℝ, 0 < α → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ,
        ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
          n₀ ≤ Fintype.card V → α * (Fintype.card V : ℝ) ≤ (G.indepNum : ℝ) →
            (G.maxIndepHittingNum : ℝ) ≤ ε * (Fintype.card V : ℝ) := by
  rw [bollobasErdosTuzaHittingConjecture_iff]
  refine ⟨fun h α hα ε hε ↦ ?_, fun h α hα ε hε ↦ ?_⟩
  · obtain ⟨n₀, hn₀⟩ := h α hα ε hε
    refine ⟨n₀, fun V _ G hcard hind ↦ ?_⟩
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let G' : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
    let iso : G ≃g G' := Iso.map e G
    have hind' : α * (Fintype.card V : ℝ) ≤ (G'.indepNum : ℝ) := by
      rwa [← indepNum_eq_of_iso iso]
    have hhit := hn₀ (Fintype.card V) G' hcard hind'
    rwa [← maxIndepHittingNum_eq_of_iso iso] at hhit
  · obtain ⟨n₀, hn₀⟩ := h α hα ε hε
    refine ⟨n₀, fun n G hn hind ↦ ?_⟩
    let G' : SimpleGraph (ULift.{u} (Fin n)) := G.comap Equiv.ulift.{u}
    let iso : G' ≃g G := Iso.comap Equiv.ulift.{u} G
    have hcard : Fintype.card (ULift.{u} (Fin n)) = n := by simp
    have hind' : α * (Fintype.card (ULift.{u} (Fin n)) : ℝ) ≤ (G'.indepNum : ℝ) := by
      rwa [hcard, indepNum_eq_of_iso iso]
    have hhit := hn₀ (ULift.{u} (Fin n)) G' (by simpa [hcard] using hn) hind'
    rwa [hcard, maxIndepHittingNum_eq_of_iso iso] at hhit

/-- **Unconditional `α > 1 / 2` case of Bollobás–Erdős–Tuza**: by Hajnal's theorem, whenever
`1 / 2 < α` and `n` is sufficiently large (`1 ≤ ε * n`), `α(G) ≥ α * n` implies `G` has a
single vertex hitting all maximum independent sets (`G.maxIndepHittingNum = 1 ≤ ε * n`). -/
theorem bollobasErdosTuzaHitting_of_half_lt {α : ℝ} (hα : 1 / 2 < α) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      n₀ ≤ n → α * (n : ℝ) ≤ (G.indepNum : ℝ) → (G.maxIndepHittingNum : ℝ) ≤ ε * (n : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨max 1 N, fun n G hn hind ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 N).trans hn
  have hnN : N ≤ n := (le_max_right 1 N).trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hhalf : (1 / 2 : ℝ) * (n : ℝ) < α * (n : ℝ) := mul_lt_mul_of_pos_right hα hn_pos
  have hlt : (n : ℝ) < 2 * (G.indepNum : ℝ) := by linarith
  have hlt_nat : Fintype.card (Fin n) < 2 * G.indepNum := by
    rw [Fintype.card_fin]
    exact_mod_cast hlt
  rw [G.maxIndepHittingNum_eq_one_of_card_lt_two_mul_indepNum hlt_nat]
  have h1n : (1 / ε : ℝ) < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hnN)
  have hmul : (1 : ℝ) ≤ ε * (n : ℝ) := by
    have := (div_lt_iff₀' hε).mp h1n
    linarith
  simpa using hmul

end BollobasErdosTuza

/-! ### 5. Nontrivial Witnesses and Boundary Evaluations -/

section Witnesses

/-- On a complete graph `(⊤ : SimpleGraph V)`, every singleton `{v}` is a maximum independent
set, so `maxIndepHittingNum` equals `Fintype.card V`. -/
theorem maxIndepHittingNum_top (V : Type*) [Fintype V] :
    (⊤ : SimpleGraph V).maxIndepHittingNum = Fintype.card V := by
  by_cases hV : Nonempty V
  · refine le_antisymm (maxIndepHittingNum_le_card _) ?_
    rw [le_maxIndepHittingNum_iff]
    intro H hH
    rw [isMaxIndepTransversal_iff] at hH
    have hall : ∀ v : V, v ∈ H := fun v ↦ by
      have hv_mem : ({v} : Finset V) ∈ (⊤ : SimpleGraph V).maxIndepFamily := by
        rw [mem_maxIndepFamily_iff]
        exact ⟨by simp [IsIndepSet], by simp [indepNum_top_of_nonempty]⟩
      obtain ⟨w, hwH, hwv⟩ := hH {v} hv_mem
      rw [Finset.mem_singleton] at hwv
      exact hwv ▸ hwH
    rw [← Finset.card_univ]
    exact Finset.card_le_card fun v _ ↦ hall v
  · have : IsEmpty V := not_nonempty_iff.mp hV
    simp

/-- Concrete evaluation on `K_3`: `(⊤ : SimpleGraph (Fin 3)).maxIndepHittingNum = 3`. -/
theorem maxIndepHittingNum_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).maxIndepHittingNum = 3 := by
  simpa using maxIndepHittingNum_top (Fin 3)

/-- On a nonempty edgeless graph `(⊥ : SimpleGraph V)`, `Finset.univ` is the unique maximum
independent set, so `maxIndepHittingNum` equals `1`. -/
theorem maxIndepHittingNum_bot_of_nonempty {V : Type*} [Fintype V] [Nonempty V] :
    (⊥ : SimpleGraph V).maxIndepHittingNum = 1 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hle : (⊥ : SimpleGraph V).maxIndepHittingNum ≤ 1 := by
    have hhit : (⊥ : SimpleGraph V).IsMaxIndepTransversal {v} := by
      rw [isMaxIndepTransversal_iff]
      intro I hI
      have hcard := card_eq_indepNum_of_mem_maxIndepFamily hI
      rw [indepNum_bot, Nat.card_eq_fintype_card] at hcard
      have hIuniv : I = Finset.univ := Finset.eq_univ_of_card I hcard
      exact ⟨v, Finset.mem_singleton_self v, hIuniv ▸ Finset.mem_univ v⟩
    simpa using maxIndepHittingNum_le_of_isMaxIndepTransversal hhit
  have hpos : 1 ≤ (⊥ : SimpleGraph V).maxIndepHittingNum :=
    (⊥ : SimpleGraph V).maxIndepHittingNum_pos
  omega

/-- Concrete evaluation on the edgeless graph on `3` vertices:
`(⊥ : SimpleGraph (Fin 3)).maxIndepHittingNum = 1`. -/
theorem maxIndepHittingNum_bot_fin_three :
    (⊥ : SimpleGraph (Fin 3)).maxIndepHittingNum = 1 :=
  maxIndepHittingNum_bot_of_nonempty

/-- Boundary check on an empty vertex type (`Fin 0`): `G.maxIndepHittingNum = 0` and no finset
hits `∅ ∈ G.maxIndepFamily`. -/
theorem maxIndepHittingNum_empty_fin_zero (G : SimpleGraph (Fin 0)) :
    G.maxIndepHittingNum = 0 ∧ ∀ H : Finset (Fin 0), ¬ G.IsMaxIndepTransversal H :=
  ⟨G.maxIndepHittingNum_of_isEmpty, G.not_isMaxIndepTransversal_of_isEmpty⟩

/-- Nontrivial `Fin 4` Hajnal intersection witness (`K_1 ⊔ K_3` on `Fin 4` with isolated vertex
`0` and triangle on `{1, 2, 3}`): the family `ℱ = {{0, 1}, {0, 2}}` of two distinct maximum
independent sets has a nontrivial nonempty intersection `{0}` of size strictly less than
`α(G) = 2`, attains exact equality `2 * α(G) = |⋂ ℱ| + |⋃ ℱ|` (`4 = 1 + 3`), and satisfies
`G.maxIndepHittingNum = 1`. -/
theorem hajnal_witness_fin_four :
    ∃ G : SimpleGraph (Fin 4), ∃ ℱ : Finset (Finset (Fin 4)), ∃ hℱ : ℱ.Nonempty,
      ℱ ⊆ G.maxIndepFamily ∧ 1 < ℱ.card ∧ (ℱ.inf' hℱ id).Nonempty ∧
        (ℱ.inf' hℱ id).card < G.indepNum ∧
        2 * G.indepNum = (ℱ.inf' hℱ id).card + (ℱ.biUnion id).card ∧
        G.maxIndepHittingNum = 1 := by
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun x y ↦ x ≠ y ∧ x ≠ 0 ∧ y ≠ 0
      symm := ⟨fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h3, h2⟩⟩
      loopless := ⟨fun _ ⟨h1, _⟩ ↦ h1 rfl⟩ }
  have hind01 : G.IsIndepSet (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by
    intro x hx y hy hxy hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hxy rfl
    · exact hadj.2.1 rfl
    · exact hadj.2.2 rfl
    · exact hxy rfl
  have hind02 : G.IsIndepSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    intro x hx y hy hxy hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hxy rfl
    · exact hadj.2.1 rfl
    · exact hadj.2.2 rfl
    · exact hxy rfl
  have hα_le : G.indepNum ≤ 2 := by
    obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
    rw [← hI.card_eq]
    by_contra! hgt
    have hcard_le : (I.erase 0).card ≤ 1 := by
      by_contra! htwo
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp htwo
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
      exact hI.isIndepSet (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hy).2 hxy ⟨hxy, hx0, hy0⟩
    have hI_le : I.card ≤ (I.erase 0).card + 1 := by
      by_cases h0 : (0 : Fin 4) ∈ I
      · rw [Finset.card_erase_of_mem h0]; omega
      · rw [Finset.erase_eq_of_notMem h0]; omega
    omega
  have hα_ge : 2 ≤ G.indepNum := by simpa using hind01.card_le_indepNum
  have hα : G.indepNum = 2 := le_antisymm hα_le hα_ge
  let ℱ : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}}
  have hℱ : ℱ.Nonempty := ⟨{0, 1}, by simp [ℱ]⟩
  have h01_mem : ({0, 1} : Finset (Fin 4)) ∈ G.maxIndepFamily :=
    mem_maxIndepFamily_iff.mpr ⟨hind01, by simp [hα]⟩
  have h02_mem : ({0, 2} : Finset (Fin 4)) ∈ G.maxIndepFamily :=
    mem_maxIndepFamily_iff.mpr ⟨hind02, by simp [hα]⟩
  have hsub : ℱ ⊆ G.maxIndepFamily := by
    intro I hI
    simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl <;> assumption
  have hne_pair : ({0, 1} : Finset (Fin 4)) ≠ {0, 2} := by decide
  have hℱ_card : 1 < ℱ.card := by simp [ℱ, Finset.card_pair hne_pair]
  have hinf_eq : ℱ.inf' hℱ id = {0} := by
    rw [Finset.inf'_insert (by simp : ({({0, 2} : Finset (Fin 4))} : Finset _).Nonempty) id,
      Finset.inf'_singleton]
    decide
  have hunion_eq : ℱ.biUnion id = {0, 1, 2} := by
    simp only [ℱ, Finset.biUnion_insert, id_eq]
    decide
  have hhit_one : G.maxIndepHittingNum = 1 := by
    have hle : G.maxIndepHittingNum ≤ 1 := by
      have hhit0 : G.IsMaxIndepTransversal {0} := by
        rw [isMaxIndepTransversal_iff]
        intro I hI
        have hI_ind := isIndepSet_of_mem_maxIndepFamily hI
        have hI_card : I.card = 2 := hα ▸ card_eq_indepNum_of_mem_maxIndepFamily hI
        refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
        by_contra h0
        have h1lt : 1 < I.card := by omega
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1lt
        exact hI_ind hx hy hxy ⟨hxy, fun h ↦ h0 (h ▸ hx), fun h ↦ h0 (h ▸ hy)⟩
      simpa using maxIndepHittingNum_le_of_isMaxIndepTransversal hhit0
    have hpos : 1 ≤ G.maxIndepHittingNum := G.maxIndepHittingNum_pos
    omega
  refine ⟨G, ℱ, hℱ, hsub, hℱ_card, ?_, ?_, ?_, hhit_one⟩
  · rw [hinf_eq]; simp
  · rw [hinf_eq, hα]; simp
  · rw [hinf_eq, hunion_eq, hα]; decide

/-- Intermediate `Fin 4` witness (`C_4 ≅ K_{2,2}`): there exists a graph on `Fin 4` with
`G.indepNum = 2` and `G.maxIndepHittingNum = 2` (strictly between `1` and `Fintype.card (Fin 4)`).
-/
theorem exists_maxIndepHittingNum_eq_two_fin_four :
    ∃ G : SimpleGraph (Fin 4), G.indepNum = 2 ∧ G.maxIndepHittingNum = 2 := by
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun x y ↦ (x.val + y.val) % 2 = 1
      symm := ⟨fun x y h ↦ by omega⟩
      loopless := ⟨fun x h ↦ by omega⟩ }
  have hind02 : G.IsIndepSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    intro x hx y hy hxy hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [G] at hadj
  have hind13 : G.IsIndepSet (({1, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
    intro x hx y hy hxy hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [G] at hadj
  have hα_le : G.indepNum ≤ 2 := by
    obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
    rw [← hI.card_eq]
    by_contra! hgt
    have hcard_lo : (I.filter fun x : Fin 4 ↦ x.val < 2).card ≤ 1 := by
      by_contra! htwo
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp htwo
      have hxI := (Finset.mem_filter.mp hx).1
      have hyI := (Finset.mem_filter.mp hy).1
      have hx2 := (Finset.mem_filter.mp hx).2
      have hy2 := (Finset.mem_filter.mp hy).2
      have hadj : G.Adj x y := by simp only [G]; omega
      exact hI.isIndepSet hxI hyI hxy hadj
    have hcard_hi : (I.filter fun x : Fin 4 ↦ 2 ≤ x.val).card ≤ 1 := by
      by_contra! htwo
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp htwo
      have hxI := (Finset.mem_filter.mp hx).1
      have hyI := (Finset.mem_filter.mp hy).1
      have hx2 := (Finset.mem_filter.mp hx).2
      have hy2 := (Finset.mem_filter.mp hy).2
      have hadj : G.Adj x y := by simp only [G]; omega
      exact hI.isIndepSet hxI hyI hxy hadj
    have hdisj : Disjoint (I.filter fun x : Fin 4 ↦ x.val < 2)
        (I.filter fun x : Fin 4 ↦ 2 ≤ x.val) := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      have := (Finset.mem_filter.mp hx0).2
      have := (Finset.mem_filter.mp hx1).2
      omega
    have hunion : (I.filter fun x : Fin 4 ↦ x.val < 2) ∪
        (I.filter fun x : Fin 4 ↦ 2 ≤ x.val) = I := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases hlt : x.val < 2
        · exact Or.inl ⟨hx, hlt⟩
        · exact Or.inr ⟨hx, Nat.le_of_not_lt hlt⟩
    have hsplit : (I.filter fun x : Fin 4 ↦ x.val < 2).card +
        (I.filter fun x : Fin 4 ↦ 2 ≤ x.val).card = I.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    omega
  have hα : G.indepNum = 2 :=
    le_antisymm hα_le (by simpa using hind02.card_le_indepNum)
  have h02_mem : ({0, 2} : Finset (Fin 4)) ∈ G.maxIndepFamily :=
    mem_maxIndepFamily_iff.mpr ⟨hind02, by simp [hα]⟩
  have h13_mem : ({1, 3} : Finset (Fin 4)) ∈ G.maxIndepFamily :=
    mem_maxIndepFamily_iff.mpr ⟨hind13, by simp [hα]⟩
  have hhit_le : G.maxIndepHittingNum ≤ 2 := by
    have hhit01 : G.IsMaxIndepTransversal {0, 1} := by
      rw [isMaxIndepTransversal_iff]
      intro I hI
      have hI_ind := isIndepSet_of_mem_maxIndepFamily hI
      have hI_card : I.card = 2 := hα ▸ card_eq_indepNum_of_mem_maxIndepFamily hI
      by_contra! hno
      have h0I : (0 : Fin 4) ∉ I := fun h ↦ hno 0 (by simp) h
      have h1I : (1 : Fin 4) ∉ I := fun h ↦ hno 1 (by simp) h
      have hsub23 : I ⊆ ({2, 3} : Finset (Fin 4)) := by
        intro x hx
        fin_cases x <;> simp_all
      have hcard23 : ({2, 3} : Finset (Fin 4)).card = 2 := by decide
      have hIeq : I = {2, 3} := Finset.eq_of_subset_of_card_le hsub23 (by omega)
      have hadj23 : G.Adj 2 3 := by simp [G]
      exact hI_ind (hIeq ▸ by simp) (hIeq ▸ by simp) (by decide) hadj23
    simpa using maxIndepHittingNum_le_of_isMaxIndepTransversal hhit01
  have hhit_ge : 2 ≤ G.maxIndepHittingNum := by
    rw [le_maxIndepHittingNum_iff]
    intro H hH
    rw [isMaxIndepTransversal_iff] at hH
    obtain ⟨a, haH, ha02⟩ := hH {0, 2} h02_mem
    obtain ⟨b, hbH, hb13⟩ := hH {1, 3} h13_mem
    have hab : a ≠ b := by
      fin_cases a <;> fin_cases b <;> simp_all
    exact Finset.one_lt_card.mpr ⟨a, haH, b, hbH, hab⟩
  exact ⟨G, hα, le_antisymm hhit_le hhit_ge⟩

end Witnesses

end SimpleGraph
