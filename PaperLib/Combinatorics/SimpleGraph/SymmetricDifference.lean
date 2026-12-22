module

public import PaperLib.Combinatorics.HereditaryGraph.Speed
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Data.Finset.Sort

/-!
# Neighborhood Symmetric Difference, Graph Contiguity, Graph $h$-Index, and Elimination Speed

This module develops graph invariants governing neighborhood complexity and labeled enumeration
speed in hereditary graph classes under standard Lean axioms:

1. **Vertex-pair and hereditary symmetric difference** (`SimpleGraph.symmDiffPair`,
   `SimpleGraph.HasSymmDiffLE`, `SimpleGraph.symmDiff`): `G.symmDiffPair x y` counts vertices
   `z ∉ {x, y}` adjacent to exactly one of `x` and `y`, and `G.symmDiff` is the least `d` such
   that every finite induced subgraph on at least two vertices has a distinct pair with symmetric
   difference at most `d`.
2. **Graph contiguity and double counting** (`SimpleGraph.IsIntervalInFin`,
   `SimpleGraph.HasContiguityOrdering`, `SimpleGraph.HasContiguityLE`, `SimpleGraph.contiguity`,
   `SimpleGraph.exists_symmDiffPair_le_two_mul_of_hasContiguityLE`,
   `SimpleGraph.symmDiff_le_two_mul_contiguity`): linear vertex orderings in which every open
   neighborhood is a union of `k` order-intervals yield a distinct pair with symmetric difference
   at most `2 * k`, implying `G.symmDiff ≤ 2 * G.contiguity`.
3. **Graph $h$-index** (`SimpleGraph.HasHIndexAtLeast`, `SimpleGraph.HasHIndexLE`,
   `SimpleGraph.hIndex`): maximum `k` such that `G` has `k` vertices of degree at least `k`.
4. **At-most-factorial speed via vertex elimination**
   (`SimpleGraph.hasAtMostFactorialSpeed_of_degree_or_symmDiff_elimination`,
   `SimpleGraph.hasAtMostFactorialSpeed_of_hasSymmDiffLE`,
   `SimpleGraph.hasAtMostFactorialSpeed_of_hasContiguityLE`): iterative deletion of low-degree or
   low-symmetric-difference vertices down to an isomorphism-closed factorial-speed base class `Y`.
5. **Open conjecture and concrete witnesses** (`SimpleGraph.SymmetricDiffP7BipartiteConjecture`,
   evaluations on `pathGraph 3`, `pathGraph 4`, `completeGraph (Fin 3)`, `completeGraph (Fin 4)`).

## Main declarations

- `SimpleGraph.symmDiffPair`, `SimpleGraph.symmDiffPair_eq_add_ncard_sdiff_of_not_adj`,
  `SimpleGraph.HasSymmDiffLE`, `SimpleGraph.symmDiff`, `SimpleGraph.symmDiff_le_iff`,
  `SimpleGraph.symmDiff_induce_le`, `SimpleGraph.Iso.symmDiff_eq`, `SimpleGraph.symmDiff_compl`.
- `SimpleGraph.IsIntervalInFin`, `SimpleGraph.HasContiguityOrdering`,
  `SimpleGraph.HasContiguityLE`, `SimpleGraph.contiguity`, `SimpleGraph.contiguity_le_iff`,
  `SimpleGraph.HasContiguityLE.induce`, `SimpleGraph.HasContiguityLE.of_embedding`,
  `SimpleGraph.exists_symmDiffPair_le_two_mul_of_hasContiguityLE`,
  `SimpleGraph.HasContiguityLE.hasSymmDiffLE_two_mul`,
  `SimpleGraph.symmDiff_le_two_mul_contiguity`.
- `SimpleGraph.HasHIndexAtLeast`, `SimpleGraph.HasHIndexLE`, `SimpleGraph.hIndex`,
  `SimpleGraph.hIndex_le_iff`, `SimpleGraph.le_hIndex_iff`, `SimpleGraph.hIndex_induce_le`,
  `SimpleGraph.hIndex_le_of_embedding`, `SimpleGraph.Iso.hIndex_eq`, `SimpleGraph.hIndex_bot`.
- `SimpleGraph.hasAtMostFactorialSpeed_of_degree_or_symmDiff_elimination`,
  `SimpleGraph.hasAtMostFactorialSpeed_of_hasSymmDiffLE`,
  `SimpleGraph.hasAtMostFactorialSpeed_of_hasContiguityLE`.
- `SimpleGraph.SymmetricDiffP7BipartiteConjecture`,
  `SimpleGraph.symmetricDiffP7BipartiteConjecture_iff_fin`.
- `SimpleGraph.contiguity_pathGraph_three`, `SimpleGraph.contiguity_pathGraph_four`,
  `SimpleGraph.symmDiff_pathGraph_four`, `SimpleGraph.symmDiff_pathGraph_four_le_two`,
  `SimpleGraph.contiguity_completeGraph_fin_three`, `SimpleGraph.hIndex_completeGraph_fin_four`.

## References

* Bogdan Alecu, Vladimir E. Alekseev, Aistis Atminas, Vadim Lozin, Viktor Zamaraev, *Graph
  parameters, implicit representations and factorial properties*, arXiv:2303.04453 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Vertex-Pair Symmetric Difference and Hereditary Symmetric Difference -/

section SymmetricDifference

variable {V W : Type*}

/-- The **neighborhood symmetric difference** $\mathrm{sd}_G(x, y)$ of vertices `x` and `y` in a
simple graph `G`: the cardinal (`Set.ncard`) of the set of vertices `z ∉ {x, y}` adjacent to
exactly one of `x` and `y` (equal to `0` if that distinguishing set is infinite). -/
noncomputable def symmDiffPair (G : SimpleGraph V) (x y : V) : ℕ :=
  {z : V | z ≠ x ∧ z ≠ y ∧ (G.Adj x z ↔ ¬ G.Adj y z)}.ncard

lemma symmDiffPair_def (G : SimpleGraph V) (x y : V) :
    G.symmDiffPair x y = {z : V | z ≠ x ∧ z ≠ y ∧ (G.Adj x z ↔ ¬ G.Adj y z)}.ncard := by rfl

/-- Neighborhood symmetric difference is symmetric in its two vertex arguments. -/
theorem symmDiffPair_comm (G : SimpleGraph V) (x y : V) :
    G.symmDiffPair x y = G.symmDiffPair y x := by
  rw [symmDiffPair_def, symmDiffPair_def]
  congr 1; ext z; simp only [Set.mem_ofPred_eq]; tauto

/-- Every vertex has neighborhood symmetric difference `0` with itself. -/
@[simp, grind =]
theorem symmDiffPair_self (G : SimpleGraph V) (x : V) : G.symmDiffPair x x = 0 := by
  rw [symmDiffPair_def]
  have hemp : {z : V | z ≠ x ∧ z ≠ x ∧ (G.Adj x z ↔ ¬ G.Adj x z)} = ∅ := by ext z; simp
  rw [hemp, Set.ncard_empty]

/-- Graph isomorphisms preserve vertex-pair neighborhood symmetric differences. -/
theorem Iso.symmDiffPair_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (x y : V) :
    H.symmDiffPair (e x) (e y) = G.symmDiffPair x y := by
  rw [symmDiffPair_def, symmDiffPair_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine Nat.card_congr
    { toFun := fun z ↦ ⟨e.symm z.val, ?_⟩
      invFun := fun z ↦ ⟨e z.val, ?_⟩
      left_inv := fun z ↦ Subtype.ext (e.apply_symm_apply z.val)
      right_inv := fun z ↦ Subtype.ext (e.symm_apply_apply z.val) }
  · obtain ⟨hzx, hzy, hadj⟩ := z.property
    refine ⟨fun h ↦ hzx (by simpa using congrArg e h),
      fun h ↦ hzy (by simpa using congrArg e h), ?_⟩
    have hx : G.Adj x (e.symm z.val) ↔ H.Adj (e x) z.val := by
      rw [← e.map_rel_iff, e.apply_symm_apply]
    have hy : G.Adj y (e.symm z.val) ↔ H.Adj (e y) z.val := by
      rw [← e.map_rel_iff, e.apply_symm_apply]
    tauto
  · obtain ⟨hzx, hzy, hadj⟩ := z.property
    exact ⟨fun h ↦ hzx (e.injective h), fun h ↦ hzy (e.injective h), by
      rw [e.map_rel_iff, e.map_rel_iff]; exact hadj⟩

/-- Vertex-pair symmetric difference is invariant under taking the graph complement. -/
@[simp, grind =]
theorem symmDiffPair_compl (G : SimpleGraph V) (x y : V) :
    Gᶜ.symmDiffPair x y = G.symmDiffPair x y := by
  rw [symmDiffPair_def, symmDiffPair_def]
  congr 1; ext z; simp only [Set.mem_ofPred_eq, compl_adj]
  refine ⟨fun ⟨hzx, hzy, h⟩ ↦ ⟨hzx, hzy, ?_⟩, fun ⟨hzx, hzy, h⟩ ↦ ⟨hzx, hzy, ?_⟩⟩
  · have hxz : x ≠ z := hzx.symm; have hyz : y ≠ z := hzy.symm; tauto
  · have hxz : x ≠ z := hzx.symm; have hyz : y ≠ z := hzy.symm; tauto

/-- On a finite vertex set, any two distinct vertices have symmetric difference at most
`Nat.card V - 2`. -/
theorem symmDiffPair_le_natCard_sub_two [Finite V] (G : SimpleGraph V) {x y : V} (hxy : x ≠ y) :
    G.symmDiffPair x y ≤ Nat.card V - 2 := by
  rw [symmDiffPair_def]
  have hsub : {z : V | z ≠ x ∧ z ≠ y ∧ (G.Adj x z ↔ ¬ G.Adj y z)} ⊆
      Set.univ \ ({x, y} : Set V) := fun _ ⟨hzx, hzy, _⟩ ↦ ⟨trivial, by simp [hzx, hzy]⟩
  calc {z : V | z ≠ x ∧ z ≠ y ∧ (G.Adj x z ↔ ¬ G.Adj y z)}.ncard
      ≤ (Set.univ \ ({x, y} : Set V)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = (Set.univ : Set V).ncard - ({x, y} : Set V).ncard :=
        Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _)
    _ = Nat.card V - 2 := by rw [Set.ncard_univ, Set.ncard_pair hxy]

/-- For non-adjacent vertices `x` and `y` in a finite graph `G`, `G.symmDiffPair x y` equals the
sum of cardinalities of `(G.neighborSet x \ G.neighborSet y)` and
`(G.neighborSet y \ G.neighborSet x)`. -/
theorem symmDiffPair_eq_add_ncard_sdiff_of_not_adj [Finite V] (G : SimpleGraph V) {x y : V}
    (hxy : ¬ G.Adj x y) :
    G.symmDiffPair x y =
      (G.neighborSet x \ G.neighborSet y).ncard +
        (G.neighborSet y \ G.neighborSet x).ncard := by
  rw [symmDiffPair_def,
    ← Set.ncard_union_eq disjoint_sdiff_sdiff (Set.toFinite _) (Set.toFinite _)]
  congr 1; ext z
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff, mem_neighborSet]
  constructor
  · rintro ⟨_, _, h⟩
    by_cases hxz : G.Adj x z
    · exact Or.inl ⟨hxz, h.mp hxz⟩
    · exact Or.inr ⟨of_not_not (mt h.mpr hxz), hxz⟩
  · rintro (⟨hxz, hyz⟩ | ⟨hyz, hxz⟩)
    · exact ⟨fun h ↦ G.ne_of_adj hxz h.symm, fun h ↦ hxy (h ▸ hxz), by tauto⟩
    · exact ⟨fun h ↦ hxy ((G.adj_comm y x).mp (h ▸ hyz)),
        fun h ↦ G.ne_of_adj hyz h.symm, by tauto⟩

/-- In the edgeless graph `⊥`, every vertex pair has symmetric difference `0`. -/
@[simp, grind =]
theorem symmDiffPair_bot (x y : V) : (⊥ : SimpleGraph V).symmDiffPair x y = 0 := by
  rw [symmDiffPair_def]
  have hemp : {z : V | z ≠ x ∧ z ≠ y ∧ ((⊥ : SimpleGraph V).Adj x z ↔
      ¬ (⊥ : SimpleGraph V).Adj y z)} = ∅ := by ext z; simp
  rw [hemp, Set.ncard_empty]

/-- In the complete graph `⊤`, every vertex pair has symmetric difference `0`. -/
@[simp, grind =]
theorem symmDiffPair_top (x y : V) : (⊤ : SimpleGraph V).symmDiffPair x y = 0 := by
  rw [← compl_bot, symmDiffPair_compl, symmDiffPair_bot]

/-- A graph `G` has **hereditary symmetric difference at most `d`** if every finite vertex subset
`S` of cardinality at least `2` contains two distinct vertices whose neighborhood symmetric
difference in `G.induce S` is at most `d`. -/
def HasSymmDiffLE (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ S : Set V, S.Finite → 2 ≤ S.ncard →
    ∃ (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S),
      x ≠ y ∧ (G.induce S).symmDiffPair ⟨x, hx⟩ ⟨y, hy⟩ ≤ d

lemma hasSymmDiffLE_def (G : SimpleGraph V) (d : ℕ) :
    G.HasSymmDiffLE d =
      (∀ S : Set V, S.Finite → 2 ≤ S.ncard →
        ∃ (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S),
          x ≠ y ∧ (G.induce S).symmDiffPair ⟨x, hx⟩ ⟨y, hy⟩ ≤ d) := by rfl

@[grind =] theorem hasSymmDiffLE_iff (G : SimpleGraph V) (d : ℕ) :
    G.HasSymmDiffLE d ↔
      ∀ S : Set V, S.Finite → 2 ≤ S.ncard →
        ∃ (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S),
          x ≠ y ∧ (G.induce S).symmDiffPair ⟨x, hx⟩ ⟨y, hy⟩ ≤ d := Iff.rfl

/-- Subtype reformulation of `SimpleGraph.HasSymmDiffLE`. -/
theorem hasSymmDiffLE_iff_subtype (G : SimpleGraph V) (d : ℕ) :
    G.HasSymmDiffLE d ↔
      ∀ S : Set V, S.Finite → 2 ≤ S.ncard →
        ∃ x y : S, x ≠ y ∧ (G.induce S).symmDiffPair x y ≤ d := by
  rw [hasSymmDiffLE_iff]
  refine ⟨fun h S hS h2 ↦ ?_, fun h S hS h2 ↦ ?_⟩
  · obtain ⟨x, hx, y, hy, hxy, hle⟩ := h S hS h2
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, fun heq ↦ hxy (congrArg Subtype.val heq), hle⟩
  · obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy, hle⟩ := h S hS h2
    exact ⟨x, hx, y, hy, fun heq ↦ hxy (Subtype.ext heq), hle⟩

/-- `SimpleGraph.HasSymmDiffLE` is upward-closed in the bound `d`. -/
theorem HasSymmDiffLE.mono {G : SimpleGraph V} {d₁ d₂ : ℕ} (h : G.HasSymmDiffLE d₁)
    (hd : d₁ ≤ d₂) : G.HasSymmDiffLE d₂ := fun S hS h2 ↦ by
  obtain ⟨x, hx, y, hy, hxy, hle⟩ := h S hS h2
  exact ⟨x, hx, y, hy, hxy, hle.trans hd⟩

/-- `SimpleGraph.HasSymmDiffLE` is downward-closed under induced graph embeddings. -/
theorem HasSymmDiffLE.of_embedding {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (hH : H.HasSymmDiffLE d) (f : G ↪g H) : G.HasSymmDiffLE d := by
  rw [hasSymmDiffLE_iff_subtype] at hH ⊢
  intro S hS h2
  let T : Set W := f '' S
  have hT_card : 2 ≤ T.ncard := by rwa [Set.ncard_image_of_injective S f.injective]
  let e : G.induce S ≃g H.induce T :=
    { toEquiv := Equiv.Set.image f S f.injective
      map_rel_iff' := fun {a b} ↦ f.map_rel_iff' }
  obtain ⟨u, v, huv, hle⟩ := hH T (hS.image f) hT_card
  exact ⟨e.symm u, e.symm v, fun heq ↦ huv (e.symm.injective heq),
    (e.symm.symmDiffPair_eq u v).trans_le hle⟩

/-- `SimpleGraph.HasSymmDiffLE` passes to induced subgraphs. -/
theorem HasSymmDiffLE.induce {G : SimpleGraph V} {d : ℕ} (hG : G.HasSymmDiffLE d) (T : Set V) :
    (G.induce T).HasSymmDiffLE d := hG.of_embedding (Embedding.induce T)

/-- Graph isomorphisms preserve `SimpleGraph.HasSymmDiffLE`. -/
theorem Iso.hasSymmDiffLE_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {d : ℕ} :
    G.HasSymmDiffLE d ↔ H.HasSymmDiffLE d :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- `SimpleGraph.HasSymmDiffLE` is invariant under graph complementation. -/
@[simp, grind =]
theorem hasSymmDiffLE_compl_iff (G : SimpleGraph V) (d : ℕ) :
    Gᶜ.HasSymmDiffLE d ↔ G.HasSymmDiffLE d := by
  simp only [hasSymmDiffLE_iff_subtype, induce_compl, symmDiffPair_compl]

/-- The edgeless graph `⊥` satisfies `HasSymmDiffLE d` for all `d`. -/
@[simp]
theorem hasSymmDiffLE_bot (d : ℕ) : (⊥ : SimpleGraph V).HasSymmDiffLE d := by
  rw [hasSymmDiffLE_iff_subtype]
  intro S hS h2
  obtain ⟨x, y, hx, hy, hxy⟩ := (Set.one_lt_ncard_iff hS).mp (by omega)
  have hbot : (⊥ : SimpleGraph V).induce S = ⊥ := by ext; simp
  refine ⟨⟨x, hx⟩, ⟨y, hy⟩, fun heq ↦ hxy (congrArg Subtype.val heq), ?_⟩
  rw [hbot, symmDiffPair_bot]; exact Nat.zero_le d

/-- The **hereditary symmetric difference** $\mathrm{sd}(G)$ of a simple graph `G`: the infimum of
all `d : ℕ` for which `G.HasSymmDiffLE d` holds. -/
noncomputable def symmDiff (G : SimpleGraph V) : ℕ := sInf {d : ℕ | G.HasSymmDiffLE d}

lemma symmDiff_def (G : SimpleGraph V) : G.symmDiff = sInf {d : ℕ | G.HasSymmDiffLE d} := by rfl

private lemma hasSymmDiffLE_natCard [Finite V] (G : SimpleGraph V) :
    G.HasSymmDiffLE (Nat.card V) := by
  rw [hasSymmDiffLE_iff_subtype]
  intro S hS h2
  obtain ⟨x, y, hx, hy, hxy⟩ := (Set.one_lt_ncard_iff hS).mp (by omega)
  have hxy' : (⟨x, hx⟩ : S) ≠ ⟨y, hy⟩ := fun heq ↦ hxy (congrArg Subtype.val heq)
  refine ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy', ?_⟩
  have hle1 := (G.induce S).symmDiffPair_le_natCard_sub_two hxy'
  have hle2 : Nat.card S ≤ Nat.card V :=
    (Nat.card_coe_set_eq S).trans_le
      ((Set.ncard_le_ncard (Set.subset_univ S) (Set.toFinite _)).trans_eq (Set.ncard_univ V))
  omega

/-- On a finite vertex set, `G.symmDiff ≤ d` holds if and only if `G.HasSymmDiffLE d`. -/
theorem symmDiff_le_iff [Finite V] (G : SimpleGraph V) (d : ℕ) :
    G.symmDiff ≤ d ↔ G.HasSymmDiffLE d := by
  rw [symmDiff_def]
  have hne : {k : ℕ | G.HasSymmDiffLE k}.Nonempty := ⟨Nat.card V, hasSymmDiffLE_natCard G⟩
  exact ⟨fun hle ↦ (Nat.sInf_mem hne).mono hle, fun hd ↦ Nat.sInf_le hd⟩

/-- Every finite graph satisfies `HasSymmDiffLE` at `G.symmDiff`. -/
theorem hasSymmDiffLE_symmDiff [Finite V] (G : SimpleGraph V) : G.HasSymmDiffLE G.symmDiff :=
  (G.symmDiff_le_iff G.symmDiff).mp le_rfl

/-- On a finite vertex set, `G.symmDiff ≤ Nat.card V`. -/
theorem symmDiff_le_natCard [Finite V] (G : SimpleGraph V) : G.symmDiff ≤ Nat.card V :=
  (G.symmDiff_le_iff (Nat.card V)).mpr (hasSymmDiffLE_natCard G)

/-- Hereditary symmetric difference does not increase when passing to an induced subgraph of a
finite graph. -/
theorem symmDiff_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) :
    (G.induce S).symmDiff ≤ G.symmDiff :=
  ((G.induce S).symmDiff_le_iff G.symmDiff).mpr (G.hasSymmDiffLE_symmDiff.induce S)

/-- Hereditary symmetric difference is monotone under induced embeddings into a finite graph. -/
theorem Embedding.symmDiff_le [Finite W] {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) :
    G.symmDiff ≤ H.symmDiff := by
  have : Finite V := Finite.of_injective f f.injective
  exact (G.symmDiff_le_iff H.symmDiff).mpr (H.hasSymmDiffLE_symmDiff.of_embedding f)

/-- Isomorphic graphs have equal hereditary symmetric difference. -/
theorem Iso.symmDiff_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.symmDiff = H.symmDiff := by simp only [symmDiff_def, e.hasSymmDiffLE_iff]

/-- Graph complementation preserves hereditary symmetric difference. -/
@[simp, grind =]
theorem symmDiff_compl (G : SimpleGraph V) : Gᶜ.symmDiff = G.symmDiff := by
  simp only [symmDiff_def, hasSymmDiffLE_compl_iff]

/-- The edgeless graph `⊥` has hereditary symmetric difference `0`. -/
@[simp, grind =]
theorem symmDiff_bot : (⊥ : SimpleGraph V).symmDiff = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le (hasSymmDiffLE_bot 0))

/-- The complete graph `⊤` has hereditary symmetric difference `0`. -/
@[simp, grind =]
theorem symmDiff_top : (⊤ : SimpleGraph V).symmDiff = 0 := by
  rw [← compl_bot, symmDiff_compl, symmDiff_bot]

end SymmetricDifference

/-! ### 2. Graph Contiguity and the Symmetric-Difference Double-Counting Bound -/

section Contiguity

variable {V W : Type*}

/-- A subset `I` of `Fin n` is an **order-interval** if it is order-convex: whenever `a, c ∈ I`
and `a ≤ b ≤ c`, we also have `b ∈ I`. -/
def IsIntervalInFin {n : ℕ} (I : Set (Fin n)) : Prop :=
  ∀ ⦃a b c : Fin n⦄, a ∈ I → c ∈ I → a ≤ b → b ≤ c → b ∈ I

lemma isIntervalInFin_def {n : ℕ} (I : Set (Fin n)) :
    IsIntervalInFin I = (∀ ⦃a b c : Fin n⦄, a ∈ I → c ∈ I → a ≤ b → b ≤ c → b ∈ I) := by rfl

@[grind =] theorem isIntervalInFin_iff {n : ℕ} (I : Set (Fin n)) :
    IsIntervalInFin I ↔ ∀ ⦃a b c : Fin n⦄, a ∈ I → c ∈ I → a ≤ b → b ≤ c → b ∈ I := Iff.rfl

private lemma isIntervalInFin_empty (n : ℕ) : IsIntervalInFin (∅ : Set (Fin n)) :=
  fun _ _ _ ha _ _ _ ↦ False.elim ha

private lemma isIntervalInFin_singleton {n : ℕ} (r : Fin n) :
    IsIntervalInFin ({r} : Set (Fin n)) := fun _ _ _ ha hc hab hbc ↦ by
  rw [Set.mem_singleton_iff] at ha hc ⊢; exact le_antisymm (hbc.trans_eq hc) (ha ▸ hab)

private lemma isIntervalInFin_Icc {n : ℕ} (u v : Fin n) : IsIntervalInFin (Set.Icc u v) :=
  fun _ _ _ ha hc hab hbc ↦ ⟨ha.1.trans hab, hbc.trans hc.2⟩

private lemma IsIntervalInFin.preimage_orderEmbedding {m n : ℕ} {I : Set (Fin n)}
    (hI : IsIntervalInFin I) (f : Fin m ↪o Fin n) : IsIntervalInFin (f ⁻¹' I) :=
  fun _ _ _ ha hc hab hbc ↦ hI ha hc (f.map_rel_iff.mpr hab) (f.map_rel_iff.mpr hbc)

/-- A linear vertex ordering `σ : Fin n ≃ V` witnesses **contiguity at most `k`** for `G` if every
vertex's open neighborhood in index space `Fin n` is a union of `k` order-intervals. -/
def HasContiguityOrdering (G : SimpleGraph V) (k : ℕ) {n : ℕ} (σ : Fin n ≃ V) : Prop :=
  ∀ v : V, ∃ P : Fin k → Set (Fin n),
    (∀ r, IsIntervalInFin (P r)) ∧ {i : Fin n | G.Adj v (σ i)} = ⋃ r, P r

lemma hasContiguityOrdering_def (G : SimpleGraph V) (k : ℕ) {n : ℕ} (σ : Fin n ≃ V) :
    G.HasContiguityOrdering k σ =
      (∀ v : V, ∃ P : Fin k → Set (Fin n),
        (∀ r, IsIntervalInFin (P r)) ∧ {i : Fin n | G.Adj v (σ i)} = ⋃ r, P r) := by rfl

@[grind =] theorem hasContiguityOrdering_iff (G : SimpleGraph V) (k : ℕ) {n : ℕ} (σ : Fin n ≃ V) :
    G.HasContiguityOrdering k σ ↔
      ∀ v : V, ∃ P : Fin k → Set (Fin n),
        (∀ r, IsIntervalInFin (P r)) ∧ {i : Fin n | G.Adj v (σ i)} = ⋃ r, P r := Iff.rfl

/-- A graph `G` has **contiguity at most `k`** if it admits a finite bijection `σ : Fin n ≃ V`
satisfying `G.HasContiguityOrdering k σ`. -/
def HasContiguityLE (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (σ : Fin n ≃ V), G.HasContiguityOrdering k σ

lemma hasContiguityLE_def (G : SimpleGraph V) (k : ℕ) :
    G.HasContiguityLE k = ∃ (n : ℕ) (σ : Fin n ≃ V), G.HasContiguityOrdering k σ := by rfl

@[grind =] theorem hasContiguityLE_iff (G : SimpleGraph V) (k : ℕ) :
    G.HasContiguityLE k ↔ ∃ (n : ℕ) (σ : Fin n ≃ V), G.HasContiguityOrdering k σ := Iff.rfl

/-- The **contiguity** of a simple graph `G`: the infimum of all `k : ℕ` for which
`G.HasContiguityLE k` holds. -/
noncomputable def contiguity (G : SimpleGraph V) : ℕ := sInf {k : ℕ | G.HasContiguityLE k}

lemma contiguity_def (G : SimpleGraph V) :
    G.contiguity = sInf {k : ℕ | G.HasContiguityLE k} := by rfl

/-- `SimpleGraph.HasContiguityLE` is upward-closed in `k`. -/
theorem HasContiguityLE.mono {G : SimpleGraph V} {k₁ k₂ : ℕ} (h : G.HasContiguityLE k₁)
    (hk : k₁ ≤ k₂) : G.HasContiguityLE k₂ := by
  obtain ⟨n, σ, hord⟩ := h
  refine ⟨n, σ, fun v ↦ ?_⟩
  obtain ⟨P, hP_int, hP_eq⟩ := hord v
  refine ⟨fun r ↦ if hr : r.val < k₁ then P ⟨r.val, hr⟩ else ∅, fun r ↦ ?_, ?_⟩
  · dsimp only; split_ifs with hr
    · exact hP_int ⟨r.val, hr⟩
    · exact isIntervalInFin_empty n
  · rw [hP_eq]; ext i; simp only [Set.mem_iUnion]
    refine ⟨fun ⟨r, hi⟩ ↦ ⟨⟨r.val, r.isLt.trans_le hk⟩, by simpa [r.isLt] using hi⟩, fun ⟨r, hi⟩ ↦
        ?_⟩
    split_ifs at hi with hr
    · exact ⟨⟨r.val, hr⟩, hi⟩
    · exact False.elim hi

/-- `SimpleGraph.HasContiguityLE` is downward-closed under induced graph embeddings: restricting a
linear ordering `σ : Fin n ≃ W` via `Finset.orderIsoOfFin` pulls back intervals in `Fin n` to
intervals in `Fin m`. -/
theorem HasContiguityLE.of_embedding {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hH : H.HasContiguityLE k) (f : G ↪g H) : G.HasContiguityLE k := by
  classical
  obtain ⟨n, σ, hord⟩ := hH
  let T : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ σ i ∈ Set.range f)
  let m : ℕ := T.card
  let oIso : Fin m ≃o T := T.orderIsoOfFin rfl
  let emb : Fin m ↪o Fin n := T.orderEmbOfFin rfl
  have hemb_apply : ∀ j : Fin m, (oIso j).val = emb j := fun _ ↦ rfl
  let eRange : T ≃ Set.range f :=
    { toFun := fun i ↦ ⟨σ i.val, (Finset.mem_filter.mp i.property).2⟩
      invFun := fun y ↦ ⟨σ.symm y.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
      left_inv := fun i ↦ Subtype.ext (σ.symm_apply_apply i.val)
      right_inv := fun y ↦ Subtype.ext (σ.apply_symm_apply y.val) }
  let eV : V ≃ Set.range f := Equiv.ofInjective f f.injective
  let τ : Fin m ≃ V := oIso.toEquiv.trans (eRange.trans eV.symm)
  have hfτ : ∀ j : Fin m, f (τ j) = σ (emb j) := fun j ↦ by
    have h1 : (eV (τ j)).val = f (τ j) := rfl
    rw [← h1]; simp [τ, eRange, hemb_apply]
  refine ⟨m, τ, fun v ↦ ?_⟩
  obtain ⟨P, hP_int, hP_eq⟩ := hord (f v)
  refine ⟨fun r ↦ emb ⁻¹' (P r), fun r ↦ (hP_int r).preimage_orderEmbedding emb, ?_⟩
  ext j
  have hadj : G.Adj v (τ j) ↔ H.Adj (f v) (σ (emb j)) := by rw [← hfτ j]; exact f.map_rel_iff.symm
  have hmem : emb j ∈ {i : Fin n | H.Adj (f v) (σ i)} ↔ emb j ∈ ⋃ r, P r := by rw [hP_eq]
  simpa [Set.mem_iUnion] using hadj.trans hmem

/-- `SimpleGraph.HasContiguityLE` passes to induced subgraphs. -/
theorem HasContiguityLE.induce {G : SimpleGraph V} {k : ℕ} (hG : G.HasContiguityLE k)
    (S : Set V) : (G.induce S).HasContiguityLE k := hG.of_embedding (Embedding.induce S)

/-- Graph isomorphisms preserve `SimpleGraph.HasContiguityLE`. -/
theorem Iso.hasContiguityLE_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    G.HasContiguityLE k ↔ H.HasContiguityLE k :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- Isomorphic graphs have equal contiguity. -/
theorem Iso.contiguity_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.contiguity = H.contiguity := by simp only [contiguity_def, e.hasContiguityLE_iff]

private lemma hasContiguityLE_natCard [Finite V] (G : SimpleGraph V) :
    G.HasContiguityLE (Nat.card V) := by
  classical
  let σ : Fin (Nat.card V) ≃ V := (Finite.equivFin V).symm
  refine ⟨Nat.card V, σ, fun v ↦ ⟨fun r ↦ if G.Adj v (σ r) then {r} else ∅, fun r ↦ ?_, ?_⟩⟩
  · dsimp only; split_ifs
    · exact isIntervalInFin_singleton r
    · exact isIntervalInFin_empty _
  · ext i; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun h ↦ ⟨i, by simp [h]⟩, fun ⟨r, hr⟩ ↦ by
      split_ifs at hr with h
      · rw [Set.mem_singleton_iff] at hr; exact hr ▸ h
      · exact False.elim hr⟩

/-- On a finite vertex set, `G.contiguity ≤ k` holds if and only if `G.HasContiguityLE k`. -/
theorem contiguity_le_iff [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.contiguity ≤ k ↔ G.HasContiguityLE k := by
  rw [contiguity_def]
  have hne : {m : ℕ | G.HasContiguityLE m}.Nonempty := ⟨Nat.card V, hasContiguityLE_natCard G⟩
  exact ⟨fun hle ↦ (Nat.sInf_mem hne).mono hle, fun hk ↦ Nat.sInf_le hk⟩

/-- Every finite graph satisfies `HasContiguityLE` at its contiguity `G.contiguity`. -/
theorem hasContiguityLE_contiguity [Finite V] (G : SimpleGraph V) :
    G.HasContiguityLE G.contiguity := (G.contiguity_le_iff G.contiguity).mp le_rfl

/-- On a finite vertex set, `G.contiguity ≤ Nat.card V`. -/
theorem contiguity_le_natCard [Finite V] (G : SimpleGraph V) : G.contiguity ≤ Nat.card V :=
  (G.contiguity_le_iff (Nat.card V)).mpr (hasContiguityLE_natCard G)

/-- Contiguity does not increase when passing to an induced subgraph of a finite graph. -/
theorem contiguity_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) :
    (G.induce S).contiguity ≤ G.contiguity :=
  ((G.induce S).contiguity_le_iff G.contiguity).mpr (G.hasContiguityLE_contiguity.induce S)

/-- Contiguity is monotone under induced embeddings into a finite graph. -/
theorem Embedding.contiguity_le [Finite W] {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) :
    G.contiguity ≤ H.contiguity := by
  have : Finite V := Finite.of_injective f f.injective
  exact (G.contiguity_le_iff H.contiguity).mpr (H.hasContiguityLE_contiguity.of_embedding f)

/-- On a finite vertex set, `G.HasContiguityLE 0` holds if and only if `G = ⊥`. -/
@[simp, grind =]
theorem hasContiguityLE_zero_iff [Finite V] (G : SimpleGraph V) :
    G.HasContiguityLE 0 ↔ G = ⊥ := by
  constructor
  · rintro ⟨n, σ, hord⟩
    ext u v; simp only [bot_adj, iff_false]; intro huv
    obtain ⟨P, _, hP_eq⟩ := hord u
    have hmem : σ.symm v ∈ {i : Fin n | G.Adj u (σ i)} := by simpa using huv
    rw [hP_eq, Set.iUnion_of_empty] at hmem; exact hmem
  · rintro rfl
    exact ⟨Nat.card V, (Finite.equivFin V).symm, fun _ ↦ ⟨Fin.elim0, fun r ↦ r.elim0, by simp⟩⟩

/-- The edgeless graph `⊥` has contiguity `0`. -/
@[simp, grind =]
theorem contiguity_bot : (⊥ : SimpleGraph V).contiguity = 0 := by
  by_cases hfin : Finite V
  · exact Nat.eq_zero_of_le_zero
      (((⊥ : SimpleGraph V).contiguity_le_iff 0).mpr ((hasContiguityLE_zero_iff ⊥).mpr rfl))
  · rw [contiguity_def]
    have hemp : {k : ℕ | (⊥ : SimpleGraph V).HasContiguityLE k} = ∅ := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨n, σ, _⟩; exact hfin (Finite.of_equiv (Fin n) σ)
    rw [hemp, Nat.sInf_empty]

private lemma ncard_exit_le_one_of_isIntervalInFin {n : ℕ} {I : Set (Fin n)}
    (hI : IsIntervalInFin I) :
    {t : Fin (n - 1) | (⟨t.val, by omega⟩ : Fin n) ∈ I ∧
      (⟨t.val + 1, by omega⟩ : Fin n) ∉ I}.ncard ≤ 1 := by
  refine (Set.ncard_le_one_iff (Set.toFinite _)).mpr fun {t₁ t₂} ht₁ ht₂ ↦ ?_
  by_contra hne
  wlog hlt : t₁ < t₂ generalizing t₁ t₂
  · exact this ht₂ ht₁ (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  exact ht₁.2 (hI ht₁.1 ht₂.1 (Fin.mk_le_mk.mpr (by omega))
    (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hlt)))

private lemma ncard_enter_le_one_of_isIntervalInFin {n : ℕ} {I : Set (Fin n)}
    (hI : IsIntervalInFin I) :
    {t : Fin (n - 1) | (⟨t.val, by omega⟩ : Fin n) ∉ I ∧
      (⟨t.val + 1, by omega⟩ : Fin n) ∈ I}.ncard ≤ 1 := by
  refine (Set.ncard_le_one_iff (Set.toFinite _)).mpr fun {t₁ t₂} ht₁ ht₂ ↦ ?_
  by_contra hne
  wlog hlt : t₁ < t₂ generalizing t₁ t₂
  · exact this ht₂ ht₁ (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  exact ht₂.1 (hI ht₁.2 ht₂.2 (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hlt))
    (Fin.mk_le_mk.mpr (by omega)))

private lemma ncard_iUnion_fin_le_sum {k m : ℕ} (A : Fin k → Set (Fin m)) :
    (⋃ r, A r).ncard ≤ ∑ r : Fin k, (A r).ncard := by
  classical
  have h1 : (⋃ r, A r).ncard =
      (Finset.univ.biUnion fun r : Fin k ↦ Finset.univ.filter (· ∈ A r)).card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext t; simp
  have h2 : ∀ r : Fin k, (Finset.univ.filter (· ∈ A r)).card = (A r).ncard := fun r ↦ by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext t; simp
  exact (h1.trans_le Finset.card_biUnion_le).trans_eq (Finset.sum_congr rfl fun r _ ↦ h2 r)

private lemma ncard_transitions_le_two_mul {n k : ℕ} {P : Fin k → Set (Fin n)}
    (hP : ∀ r, IsIntervalInFin (P r)) :
    {t : Fin (n - 1) | ((⟨t.val, by omega⟩ : Fin n) ∈ ⋃ r, P r) ↔
      ((⟨t.val + 1, by omega⟩ : Fin n) ∉ ⋃ r, P r)}.ncard ≤ 2 * k := by
  let A : Fin k → Set (Fin (n - 1)) := fun r ↦
    {t : Fin (n - 1) | (⟨t.val, by omega⟩ : Fin n) ∈ P r ∧ (⟨t.val + 1, by omega⟩ : Fin n) ∉ P r}
  let B : Fin k → Set (Fin (n - 1)) := fun r ↦
    {t : Fin (n - 1) | (⟨t.val, by omega⟩ : Fin n) ∉ P r ∧ (⟨t.val + 1, by omega⟩ : Fin n) ∈ P r}
  have hsub : {t : Fin (n - 1) | ((⟨t.val, by omega⟩ : Fin n) ∈ ⋃ r, P r) ↔
      ((⟨t.val + 1, by omega⟩ : Fin n) ∉ ⋃ r, P r)} ⊆ (⋃ r, A r) ∪ (⋃ r, B r) := by
    intro t ht; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_union] at ht ⊢
    by_cases h0 : ∃ r, (⟨t.val, by omega⟩ : Fin n) ∈ P r
    · have h1 := ht.mp h0; push Not at h1
      obtain ⟨r, hr⟩ := h0; exact Or.inl ⟨r, hr, h1 r⟩
    · have h1 : ∃ r, (⟨t.val + 1, by omega⟩ : Fin n) ∈ P r := by
        by_contra hnot; exact h0 (ht.mpr hnot)
      push Not at h0; obtain ⟨r, hr⟩ := h1; exact Or.inr ⟨r, h0 r, hr⟩
  have hA_le : (⋃ r, A r).ncard ≤ k :=
    (ncard_iUnion_fin_le_sum A).trans <|
      (Finset.sum_le_sum fun r _ ↦ ncard_exit_le_one_of_isIntervalInFin (hP r)).trans_eq (by simp)
  have hB_le : (⋃ r, B r).ncard ≤ k :=
    (ncard_iUnion_fin_le_sum B).trans <|
      (Finset.sum_le_sum fun r _ ↦
        ncard_enter_le_one_of_isIntervalInFin (hP r)).trans_eq (by simp)
  calc _ ≤ ((⋃ r, A r) ∪ (⋃ r, B r)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (⋃ r, A r).ncard + (⋃ r, B r).ncard := Set.ncard_union_le _ _
    _ ≤ k + k := Nat.add_le_add hA_le hB_le
    _ = 2 * k := (two_mul k).symm

/-- **Double-counting bound for contiguity.** Every finite simple graph `G` on `Nat.card V ≥ 2`
vertices with `G.HasContiguityLE k` contains two distinct vertices `x ≠ y` satisfying
`G.symmDiffPair x y ≤ 2 * k`. -/
theorem exists_symmDiffPair_le_two_mul_of_hasContiguityLE [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hcard : 2 ≤ Nat.card V) (hG : G.HasContiguityLE k) :
    ∃ x y : V, x ≠ y ∧ G.symmDiffPair x y ≤ 2 * k := by
  classical
  obtain ⟨n, σ, hord⟩ := hG
  have hn_eq : Nat.card V = n := (Nat.card_congr σ.symm).trans (Nat.card_fin n)
  have hn2 : 2 ≤ n := hn_eq ▸ hcard
  by_cases hsmall : n ≤ 2 * k + 1
  · have hxy : σ ⟨0, by omega⟩ ≠ σ ⟨1, by omega⟩ := fun h ↦ by
      simpa using congrArg Fin.val (σ.injective h)
    have hle := G.symmDiffPair_le_natCard_sub_two hxy
    exact ⟨σ ⟨0, by omega⟩, σ ⟨1, by omega⟩, hxy, by omega⟩
  · push Not at hsmall
    let u : Fin (n - 1) → Fin n := fun t ↦ ⟨t.val, by omega⟩
    let v : Fin (n - 1) → Fin n := fun t ↦ ⟨t.val + 1, by omega⟩
    let Tr : Fin n → Fin (n - 1) → Prop := fun j t ↦
      G.Adj (σ j) (σ (u t)) ↔ ¬ G.Adj (σ j) (σ (v t))
    have hterm_le : ∀ t : Fin (n - 1),
        G.symmDiffPair (σ (u t)) (σ (v t)) ≤ {j : Fin n | Tr j t}.ncard := fun t ↦ by
      rw [symmDiffPair_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      refine Nat.card_le_card_of_injective
        (fun z ↦ ⟨σ.symm z.val, ?_⟩) (fun _ _ heq ↦ Subtype.ext <|
          σ.symm.injective (congrArg Subtype.val heq))
      have hz := z.property.2.2
      simp only [Set.mem_ofPred_eq, Tr, σ.apply_symm_apply]
      rwa [G.adj_comm z.val (σ (u t)), G.adj_comm z.val (σ (v t))]
    have hrow_le : ∀ j : Fin n, {t : Fin (n - 1) | Tr j t}.ncard ≤ 2 * k := fun j ↦ by
      obtain ⟨P, hP_int, hP_eq⟩ := hord (σ j)
      have hset : {t : Fin (n - 1) | Tr j t} =
          {t : Fin (n - 1) | (u t ∈ ⋃ r, P r) ↔ (v t ∉ ⋃ r, P r)} := by
        ext t; simp only [Set.mem_ofPred_eq, Tr]
        have hu : G.Adj (σ j) (σ (u t)) ↔ u t ∈ ⋃ r, P r := by
          simpa using Set.ext_iff.mp hP_eq (u t)
        have hv : G.Adj (σ j) (σ (v t)) ↔ v t ∈ ⋃ r, P r := by
          simpa using Set.ext_iff.mp hP_eq (v t)
        rw [hu, hv]
      exact hset ▸ ncard_transitions_le_two_mul hP_int
    have hsum_le : ∑ t : Fin (n - 1), G.symmDiffPair (σ (u t)) (σ (v t)) ≤ 2 * k * n := by
      have h1 : ∑ t : Fin (n - 1), G.symmDiffPair (σ (u t)) (σ (v t)) ≤
          ∑ t : Fin (n - 1), (Finset.univ.filter (fun j : Fin n ↦ Tr j t)).card := by
        refine Finset.sum_le_sum fun t _ ↦ (hterm_le t).trans_eq ?_
        rw [Set.ncard_eq_toFinset_card']; congr 1; ext j; simp
      have h2 : ∑ t : Fin (n - 1), (Finset.univ.filter (fun j : Fin n ↦ Tr j t)).card =
          ∑ j : Fin n, (Finset.univ.filter (fun t : Fin (n - 1) ↦ Tr j t)).card := by
        simp_rw [Finset.card_filter]; exact Finset.sum_comm
      have h3 : ∑ j : Fin n, (Finset.univ.filter (fun t : Fin (n - 1) ↦ Tr j t)).card ≤
          ∑ _j : Fin n, 2 * k := Finset.sum_le_sum fun j _ ↦
        (by rw [Set.ncard_eq_toFinset_card']; congr 1; ext t; simp :
          (Finset.univ.filter (fun t : Fin (n - 1) ↦ Tr j t)).card =
            {t : Fin (n - 1) | Tr j t}.ncard).trans_le (hrow_le j)
      exact (h1.trans_eq h2).trans (h3.trans_eq (by simp [Nat.mul_comm]))
    by_contra hnone; push Not at hnone
    have hsum_ge : (n - 1) * (2 * k + 1) ≤
        ∑ t : Fin (n - 1), G.symmDiffPair (σ (u t)) (σ (v t)) :=
      (by simp : (n - 1) * (2 * k + 1) = ∑ _t : Fin (n - 1), (2 * k + 1)).trans_le <|
        Finset.sum_le_sum fun t _ ↦ Nat.succ_le_of_lt (hnone (σ (u t)) (σ (v t)) fun h ↦ by
          have := congrArg Fin.val (σ.injective h); dsimp [u, v] at this; omega)
    have hgt : 2 * k * n < (n - 1) * (2 * k + 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = 2 * k + 2 + m := ⟨n - (2 * k + 2), by omega⟩
      have hsub1 : 2 * k + 2 + m - 1 = 2 * k + 1 + m := by omega
      rw [hsub1]; nlinarith
    omega

/-- Any graph satisfying `G.HasContiguityLE k` satisfies `G.HasSymmDiffLE (2 * k)`. -/
theorem HasContiguityLE.hasSymmDiffLE_two_mul {G : SimpleGraph V} {k : ℕ}
    (hG : G.HasContiguityLE k) : G.HasSymmDiffLE (2 * k) := by
  rw [hasSymmDiffLE_iff_subtype]
  intro S hS h2
  have : Finite S := hS.to_subtype
  exact exists_symmDiffPair_le_two_mul_of_hasContiguityLE
    ((Nat.card_coe_set_eq S).symm ▸ h2) (hG.induce S)

/-- For every finite simple graph `G`, its hereditary symmetric difference is at most twice its
contiguity: `G.symmDiff ≤ 2 * G.contiguity`. -/
theorem symmDiff_le_two_mul_contiguity [Finite V] (G : SimpleGraph V) :
    G.symmDiff ≤ 2 * G.contiguity :=
  (G.symmDiff_le_iff (2 * G.contiguity)).mpr G.hasContiguityLE_contiguity.hasSymmDiffLE_two_mul

end Contiguity

/-! ### 3. Graph $h$-Index -/

section HIndex

variable {V W : Type*}

/-- A graph `G` has **$h$-index at least `k`** if there exists a finite set `S` of `k` vertices in
`G` each having `(G.neighborSet v).ncard ≥ k` (on finite graphs `(G.neighborSet v).ncard` equals
the vertex degree; on infinite graphs `Set.ncard` evaluates to `0` for infinite sets). -/
def HasHIndexAtLeast (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ S : Set V, S.Finite ∧ S.ncard = k ∧ ∀ v ∈ S, k ≤ (G.neighborSet v).ncard

lemma hasHIndexAtLeast_def (G : SimpleGraph V) (k : ℕ) :
    G.HasHIndexAtLeast k =
      (∃ S : Set V, S.Finite ∧ S.ncard = k ∧ ∀ v ∈ S, k ≤ (G.neighborSet v).ncard) := by rfl

@[grind =] theorem hasHIndexAtLeast_iff (G : SimpleGraph V) (k : ℕ) :
    G.HasHIndexAtLeast k ↔
      ∃ S : Set V, S.Finite ∧ S.ncard = k ∧ ∀ v ∈ S, k ≤ (G.neighborSet v).ncard := Iff.rfl

/-- Every graph has $h$-index at least `0`. -/
@[simp]
theorem hasHIndexAtLeast_zero (G : SimpleGraph V) : G.HasHIndexAtLeast 0 :=
  ⟨∅, Set.finite_empty, Set.ncard_empty V, fun _ hv ↦ False.elim hv⟩

/-- `SimpleGraph.HasHIndexAtLeast` is downward-closed in `k`. -/
theorem HasHIndexAtLeast.mono {G : SimpleGraph V} {k₁ k₂ : ℕ} (h : G.HasHIndexAtLeast k₂)
    (hk : k₁ ≤ k₂) : G.HasHIndexAtLeast k₁ := by
  classical
  obtain ⟨S, hS_fin, hS_card, hS_deg⟩ := h
  have hk_card : k₁ ≤ hS_fin.toFinset.card := by
    rwa [← Set.ncard_eq_toFinset_card S hS_fin, hS_card]
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hk_card
  refine ⟨(t : Set V), t.finite_toSet, by rw [Set.ncard_coe_finset, ht_card], fun v hv ↦ ?_⟩
  exact hk.trans (hS_deg v (hS_fin.mem_toFinset.mp (ht_sub hv)))

/-- On a finite graph, `G.HasHIndexAtLeast k` holds if and only if at least `k` vertices have
neighborhood cardinality at least `k`. -/
theorem hasHIndexAtLeast_iff_ncard_le [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.HasHIndexAtLeast k ↔ k ≤ {v : V | k ≤ (G.neighborSet v).ncard}.ncard := by
  classical
  constructor
  · rintro ⟨S, _, rfl, hS⟩
    exact Set.ncard_le_ncard (fun v hv ↦ hS v hv) (Set.toFinite _)
  · intro hk
    let A : Set V := {v : V | k ≤ (G.neighborSet v).ncard}
    have hA_fin : A.Finite := Set.toFinite A
    have hk_card : k ≤ hA_fin.toFinset.card := by rwa [← Set.ncard_eq_toFinset_card A hA_fin]
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hk_card
    exact ⟨(t : Set V), t.finite_toSet, by rw [Set.ncard_coe_finset, ht_card],
      fun v hv ↦ hA_fin.mem_toFinset.mp (ht_sub hv)⟩

/-- A graph `G` has **$h$-index at most `k`** if every `m` satisfying `G.HasHIndexAtLeast m`
satisfies `m ≤ k`. -/
def HasHIndexLE (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ m : ℕ, G.HasHIndexAtLeast m → m ≤ k

lemma hasHIndexLE_def (G : SimpleGraph V) (k : ℕ) :
    G.HasHIndexLE k = (∀ m : ℕ, G.HasHIndexAtLeast m → m ≤ k) := by rfl

@[grind =] theorem hasHIndexLE_iff (G : SimpleGraph V) (k : ℕ) :
    G.HasHIndexLE k ↔ ∀ m : ℕ, G.HasHIndexAtLeast m → m ≤ k := Iff.rfl

/-- The **$h$-index** of a simple graph `G`: the supremum of all `k : ℕ` for which
`G.HasHIndexAtLeast k` holds. -/
noncomputable def hIndex (G : SimpleGraph V) : ℕ := sSup {k : ℕ | G.HasHIndexAtLeast k}

lemma hIndex_def (G : SimpleGraph V) : G.hIndex = sSup {k : ℕ | G.HasHIndexAtLeast k} := by rfl

private lemma hasHIndexLE_natCard_sub_one [Finite V] (G : SimpleGraph V) :
    G.HasHIndexLE (Nat.card V - 1) := by
  intro m ⟨S, _, hS_card, hS_deg⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.zero_le _
  · obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero (hS_card ▸ hm.ne')
    have hsub : G.neighborSet v ⊆ Set.univ \ ({v} : Set V) := fun _ hw ↦
      ⟨trivial, by simp [(G.ne_of_adj hw).symm]⟩
    calc m ≤ (G.neighborSet v).ncard := hS_deg v hv
      _ ≤ (Set.univ \ ({v} : Set V)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = (Set.univ : Set V).ncard - ({v} : Set V).ncard :=
          Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _)
      _ = Nat.card V - 1 := by rw [Set.ncard_univ, Set.ncard_singleton]

private lemma bddAbove_hasHIndexAtLeast [Finite V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | G.HasHIndexAtLeast k} :=
  ⟨Nat.card V - 1, fun _ hm ↦ hasHIndexLE_natCard_sub_one G _ hm⟩

/-- On a finite vertex set, `G.hIndex ≤ k` holds if and only if `G.HasHIndexLE k`. -/
theorem hIndex_le_iff [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.hIndex ≤ k ↔ G.HasHIndexLE k := by
  rw [hIndex_def, hasHIndexLE_iff]
  exact csSup_le_iff (bddAbove_hasHIndexAtLeast G) ⟨0, hasHIndexAtLeast_zero G⟩

/-- Every finite graph attains `HasHIndexAtLeast` at its $h$-index `G.hIndex`. -/
theorem hasHIndexAtLeast_hIndex [Finite V] (G : SimpleGraph V) :
    G.HasHIndexAtLeast G.hIndex := by
  rw [hIndex_def]
  exact Nat.sSup_mem ⟨0, hasHIndexAtLeast_zero G⟩ (bddAbove_hasHIndexAtLeast G)

/-- On a finite vertex set, `k ≤ G.hIndex` holds if and only if `G.HasHIndexAtLeast k`. -/
theorem le_hIndex_iff [Finite V] (G : SimpleGraph V) (k : ℕ) :
    k ≤ G.hIndex ↔ G.HasHIndexAtLeast k :=
  ⟨fun hk ↦ G.hasHIndexAtLeast_hIndex.mono hk,
    fun hk ↦ le_csSup (bddAbove_hasHIndexAtLeast G) hk⟩

/-- On a finite vertex set, `G.hIndex ≤ Nat.card V - 1`. -/
theorem hIndex_le_natCard_sub_one [Finite V] (G : SimpleGraph V) :
    G.hIndex ≤ Nat.card V - 1 :=
  (G.hIndex_le_iff (Nat.card V - 1)).mpr (hasHIndexLE_natCard_sub_one G)

/-- On a finite vertex set, `G.hIndex ≤ Nat.card V`. -/
theorem hIndex_le_natCard [Finite V] (G : SimpleGraph V) : G.hIndex ≤ Nat.card V :=
  (hIndex_le_natCard_sub_one G).trans (Nat.sub_le _ _)

/-- Graph $h$-index is monotone under induced embeddings into a finite ambient graph. -/
theorem hIndex_le_of_embedding [Finite W] {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) :
    G.hIndex ≤ H.hIndex := by
  have : Finite V := Finite.of_injective f f.injective
  rw [le_hIndex_iff]
  obtain ⟨S, hS_fin, hS_card, hS_deg⟩ := G.hasHIndexAtLeast_hIndex
  refine ⟨f '' S, hS_fin.image f, by rw [Set.ncard_image_of_injective S f.injective, hS_card],
    ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  refine (hS_deg v hv).trans ?_
  rw [← Set.ncard_image_of_injective (G.neighborSet v) f.injective]
  exact Set.ncard_le_ncard (fun _ ⟨w, hw, hw_eq⟩ ↦ hw_eq ▸ f.map_rel_iff.mpr hw) (Set.toFinite _)

/-- Passing to an induced subgraph of a finite graph does not increase the $h$-index. -/
theorem hIndex_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) :
    (G.induce S).hIndex ≤ G.hIndex := hIndex_le_of_embedding (Embedding.induce S)

private lemma Iso.hasHIndexAtLeast_imp {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} (hG : G.HasHIndexAtLeast k) : H.HasHIndexAtLeast k := by
  obtain ⟨S, hS_fin, hS_card, hS_deg⟩ := hG
  refine ⟨e '' S, hS_fin.image e, by rw [Set.ncard_image_of_injective S e.injective, hS_card], ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hcard : (G.neighborSet v).ncard = (H.neighborSet (e v)).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (e.mapNeighborSet v)
  exact (hS_deg v hv).trans_eq hcard

/-- Graph isomorphisms preserve `SimpleGraph.HasHIndexAtLeast`. -/
theorem Iso.hasHIndexAtLeast_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    G.HasHIndexAtLeast k ↔ H.HasHIndexAtLeast k :=
  ⟨e.hasHIndexAtLeast_imp, e.symm.hasHIndexAtLeast_imp⟩

/-- Graph isomorphisms preserve `SimpleGraph.HasHIndexLE`. -/
theorem Iso.hasHIndexLE_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    G.HasHIndexLE k ↔ H.HasHIndexLE k :=
  ⟨fun h m hm ↦ h m (e.hasHIndexAtLeast_iff.mpr hm),
    fun h m hm ↦ h m (e.hasHIndexAtLeast_iff.mp hm)⟩

/-- Isomorphic graphs have equal $h$-index. -/
theorem Iso.hIndex_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.hIndex = H.hIndex := by simp only [hIndex_def, e.hasHIndexAtLeast_iff]

/-- The edgeless graph `⊥` has $h$-index `0`. -/
@[simp, grind =]
theorem hIndex_bot : (⊥ : SimpleGraph V).hIndex = 0 := by
  rw [hIndex_def]
  have hset : {k : ℕ | (⊥ : SimpleGraph V).HasHIndexAtLeast k} = {0} := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨S, _, hS_card, hS_deg⟩ ↦ ?_, fun hk ↦ hk ▸ hasHIndexAtLeast_zero ⊥⟩
    by_contra hk0
    obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero (hS_card ▸ hk0)
    have hle := hS_deg v hv
    have hemp : (⊥ : SimpleGraph V).neighborSet v = ∅ := by ext; simp
    rw [hemp, Set.ncard_empty, Nat.le_zero] at hle
    exact hk0 hle
  rw [hset, csSup_singleton]

end HIndex

/-! ### 4. Factorial Speed from Low-Degree or Low-Symmetric-Difference Elimination -/

section EliminationSpeed

private abbrev ElimStep (n L : ℕ) : Type :=
  Fin n × Bool × Fin n × Bool × (Fin L → Option (Fin n))

private def elimSet {n L : ℕ} (trace : Fin n → Option (ElimStep n L)) : ℕ → Set (Fin n)
  | 0 => Set.univ
  | k + 1 =>
    if hk : k < n then
      match trace ⟨k, hk⟩ with
      | none => elimSet trace k
      | some st => elimSet trace k \ {st.1}
    else elimSet trace k

private noncomputable def setEquivFin {n : ℕ} (S : Set (Fin n)) : S ≃ Fin S.ncard := by
  classical
  exact Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])

private noncomputable def transportInducedGraph {Y : GraphClass} (hY : IsGraphClass Y) {n : ℕ}
    (S : Set (Fin n)) (G : SimpleGraph (Fin n)) (hGY : Y (G.induce S)) :
    labeledGraphsInClass Y S.ncard :=
  ⟨(G.induce S).comap (setEquivFin S).symm,
    hY (Iso.comap (setEquivFin S).symm (G.induce S)).symm hGY⟩

private lemma transportInducedGraph_adj {Y : GraphClass} (hY : IsGraphClass Y) {n : ℕ}
    (S : Set (Fin n)) (G : SimpleGraph (Fin n)) (hGY : Y (G.induce S)) {u v : Fin n}
    (hu : u ∈ S) (hv : v ∈ S) :
    (transportInducedGraph hY S G hGY).val.Adj (setEquivFin S ⟨u, hu⟩) (setEquivFin S ⟨v, hv⟩) ↔
      G.Adj u v := by simp [transportInducedGraph]

private abbrev ElimCode (Y : GraphClass) (n L : ℕ) : Type :=
  Σ trace : (Fin n → Option (ElimStep n L)),
    Option (labeledGraphsInClass Y (elimSet trace n).ncard)

private lemma finite_elimCode (Y : GraphClass) (n L : ℕ) : Finite (ElimCode Y n L) := by
  have : ∀ trace : Fin n → Option (ElimStep n L),
      Finite (Option (labeledGraphsInClass Y (elimSet trace n).ncard)) := fun trace ↦ by
    have : Finite (labeledGraphsInClass Y (elimSet trace n).ncard) :=
      (finite_labeledGraphsInClass Y _).to_subtype
    infer_instance
  infer_instance

private noncomputable def filterFinset {n : ℕ} (A : Set (Fin n)) : Finset (Fin n) := by
  classical exact Finset.univ.filter (· ∈ A)

private lemma mem_filterFinset {n : ℕ} (A : Set (Fin n)) (z : Fin n) :
    z ∈ filterFinset A ↔ z ∈ A := by classical simp [filterFinset]

private lemma card_filterFinset {n : ℕ} (A : Set (Fin n)) :
    (filterFinset A).card = A.ncard := by
  classical rw [Set.ncard_eq_toFinset_card']; congr 1; ext z; simp [filterFinset]

private noncomputable def encodeSmallSubset {n : ℕ} (L : ℕ) (A : Set (Fin n)) :
    Fin L → Option (Fin n) := fun i ↦
  if h : i.val < (filterFinset A).card then some ((filterFinset A).equivFin.symm ⟨i.val, h⟩).val
  else none

private lemma exists_encodeSmallSubset_iff {n L : ℕ} {A : Set (Fin n)} (hA : A.ncard ≤ L)
    (z : Fin n) : (∃ i : Fin L, encodeSmallSubset L A i = some z) ↔ z ∈ A := by
  have hF_card : (filterFinset A).card ≤ L := (card_filterFinset A).trans_le hA
  constructor
  · rintro ⟨i, hi⟩
    dsimp [encodeSmallSubset] at hi; split_ifs at hi with hlt
    have hmem := ((filterFinset A).equivFin.symm ⟨i.val, hlt⟩).property
    rw [Option.some.inj hi] at hmem
    exact (mem_filterFinset A z).mp hmem
  · intro hz
    let idx := (filterFinset A).equivFin ⟨z, (mem_filterFinset A z).mpr hz⟩
    exact ⟨⟨idx.val, lt_of_lt_of_le idx.isLt hF_card⟩, by simp [encodeSmallSubset, idx]⟩

private def decodeStepRel {n L : ℕ} (st : Option (ElimStep n L))
    (Rnext : Fin n → Fin n → Prop) (u v : Fin n) : Prop :=
  match st with
  | none => Rnext u v
  | some (x₀, mode, y₀, adjRef, exc) =>
    let adjToX (z : Fin n) : Prop :=
      if mode = false then ∃ i : Fin L, exc i = some z
      else if z = y₀ then adjRef = true
      else ((∃ i : Fin L, exc i = some z) ↔ ¬ Rnext y₀ z)
    if u = v then False
    else if u = x₀ then adjToX v
    else if v = x₀ then adjToX u
    else Rnext u v

private def decodeRelAt {n L : ℕ} (trace : Fin n → Option (ElimStep n L))
    (Rend : Fin n → Fin n → Prop) (k : ℕ) : Fin n → Fin n → Prop :=
  if hk : k < n then decodeStepRel (trace ⟨k, hk⟩) (decodeRelAt trace Rend (k + 1)) else Rend
termination_by n - k

private noncomputable def decodeTerminalRel {Y : GraphClass} {n L : ℕ}
    (code : ElimCode Y n L) (u v : Fin n) : Prop :=
  match code.2 with
  | none => False
  | some H =>
    ∃ (hu : u ∈ elimSet code.1 n) (hv : v ∈ elimSet code.1 n),
      H.val.Adj (setEquivFin (elimSet code.1 n) ⟨u, hu⟩) (setEquivFin (elimSet code.1 n) ⟨v, hv⟩)

private noncomputable def decodeElimAdj {Y : GraphClass} {n L : ℕ}
    (code : ElimCode Y n L) (u v : Fin n) : Prop :=
  decodeRelAt code.1 (decodeTerminalRel code) 0 u v

private noncomputable def lowDegStep {n : ℕ} (L : ℕ) (G : SimpleGraph (Fin n)) (S : Set (Fin n))
    (x : S) : ElimStep n L :=
  (x.val, false, x.val, false, encodeSmallSubset L {z : Fin n | z ∈ S ∧ z ≠ x.val ∧ G.Adj x.val z})

private lemma decodeStepRel_lowDegStep {n d L : ℕ} (hd : d ≤ L) (G : SimpleGraph (Fin n))
    (S : Set (Fin n)) (x : S) (hx : ((G.induce S).neighborSet x).ncard ≤ d)
    (Rnext : Fin n → Fin n → Prop)
    (hR : ∀ u ∈ S \ {x.val}, ∀ v ∈ S \ {x.val}, Rnext u v ↔ G.Adj u v) :
    ∀ u ∈ S, ∀ v ∈ S, decodeStepRel (some (lowDegStep L G S x)) Rnext u v ↔ G.Adj u v := by
  have hN_le : {z : Fin n | z ∈ S ∧ z ≠ x.val ∧ G.Adj x.val z}.ncard ≤ L := by
    have hN_eq : {z : Fin n | z ∈ S ∧ z ≠ x.val ∧ G.Adj x.val z} =
        Subtype.val '' ((G.induce S).neighborSet x) := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_image, mem_neighborSet, induce_adj]
      exact ⟨fun ⟨hzS, _, hadj⟩ ↦ ⟨⟨z, hzS⟩, hadj, rfl⟩,
        fun ⟨⟨w, hwS⟩, hadj, hwz⟩ ↦ ⟨hwz ▸ hwS, fun h ↦ G.ne_of_adj hadj (hwz ▸ h).symm,
          hwz ▸ hadj⟩⟩
    rw [hN_eq, Set.ncard_image_of_injective _ Subtype.val_injective]
    exact hx.trans hd
  intro u hu v hv
  dsimp [decodeStepRel, lowDegStep]
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ↓reduceIte]
    by_cases hux : u = x.val
    · subst hux; simp only [↓reduceIte, exists_encodeSmallSubset_iff hN_le v]
      exact ⟨fun h ↦ h.2.2, fun hadj ↦ ⟨hv, Ne.symm huv, hadj⟩⟩
    · simp only [hux, ↓reduceIte]
      by_cases hvx : v = x.val
      · subst hvx
        simp only [↓reduceIte, exists_encodeSmallSubset_iff hN_le u, G.adj_comm u x.val]
        exact ⟨fun h ↦ h.2.2, fun hadj ↦ ⟨hu, huv, hadj⟩⟩
      · simp only [hvx, ↓reduceIte]; exact hR u ⟨hu, hux⟩ v ⟨hv, hvx⟩

private noncomputable def lowSymmDiffStep {n : ℕ} (L : ℕ) (G : SimpleGraph (Fin n))
    (S : Set (Fin n)) (x y : S) : ElimStep n L := by
  classical
  exact (x.val, true, y.val, decide (G.Adj x.val y.val), encodeSmallSubset L
    {z : Fin n | z ∈ S ∧ z ≠ x.val ∧ z ≠ y.val ∧ (G.Adj x.val z ↔ ¬ G.Adj y.val z)})

private lemma decodeStepRel_lowSymmDiffStep {n s L : ℕ} (hs : s ≤ L) (G : SimpleGraph (Fin n))
    (S : Set (Fin n)) (x y : S) (hxy : x ≠ y) (hsd : (G.induce S).symmDiffPair x y ≤ s)
    (Rnext : Fin n → Fin n → Prop)
    (hR : ∀ u ∈ S \ {x.val}, ∀ v ∈ S \ {x.val}, Rnext u v ↔ G.Adj u v) :
    ∀ u ∈ S, ∀ v ∈ S, decodeStepRel (some (lowSymmDiffStep L G S x y)) Rnext u v ↔ G.Adj u v := by
  classical
  let D : Set (Fin n) :=
      {z : Fin n | z ∈ S ∧ z ≠ x.val ∧ z ≠ y.val ∧ (G.Adj x.val z ↔ ¬ G.Adj y.val z)}
  have hD_le : D.ncard ≤ L := by
    have hD_eq : D = Subtype.val ''
        {w : S | w ≠ x ∧ w ≠ y ∧ ((G.induce S).Adj x w ↔ ¬ (G.induce S).Adj y w)} := by
      ext z; simp only [D, Set.mem_ofPred_eq, Set.mem_image, induce_adj]
      exact ⟨fun ⟨hzS, hzx, hzy, hadj⟩ ↦ ⟨⟨z, hzS⟩, ⟨fun h ↦ hzx (congrArg Subtype.val h),
        fun h ↦ hzy (congrArg Subtype.val h), hadj⟩, rfl⟩,
        fun ⟨⟨w, hwS⟩, ⟨hwx, hwy, hadj⟩, hwz⟩ ↦ ⟨hwz ▸ hwS, fun h ↦ hwx (Subtype.ext (hwz ▸ h)),
          fun h ↦ hwy (Subtype.ext (hwz ▸ h)), hwz ▸ hadj⟩⟩
    rw [hD_eq, Set.ncard_image_of_injective _ Subtype.val_injective, ← symmDiffPair_def]
    exact hsd.trans hs
  have hy_mem : y.val ∈ S \ {x.val} := ⟨y.property, fun h ↦ hxy (Subtype.ext h.symm)⟩
  have hside : ∀ z ∈ S, z ≠ x.val →
      ((if z = y.val then decide (G.Adj x.val y.val) = true
        else ((∃ i, encodeSmallSubset L D i = some z) ↔ ¬ Rnext y.val z)) ↔ G.Adj x.val z) :=
    fun z hzS hzx ↦ by
      split_ifs with hzy
      · subst hzy; simp
      · rw [exists_encodeSmallSubset_iff hD_le z, hR y.val hy_mem z ⟨hzS, hzx⟩]
        have hD_mem : z ∈ D ↔ (G.Adj x.val z ↔ ¬ G.Adj y.val z) := by simp [D, hzS, hzx, hzy]
        rw [hD_mem]; tauto
  intro u hu v hv
  dsimp only [decodeStepRel, lowSymmDiffStep]
  change (if u = v then False
    else if u = x.val then
      (if v = y.val then decide (G.Adj x.val y.val) = true
        else ((∃ i, encodeSmallSubset L D i = some v) ↔ ¬ Rnext y.val v))
    else if v = x.val then
      (if u = y.val then decide (G.Adj x.val y.val) = true
        else ((∃ i, encodeSmallSubset L D i = some u) ↔ ¬ Rnext y.val u))
    else Rnext u v) ↔ G.Adj u v
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ↓reduceIte]
    by_cases hux : u = x.val
    · subst hux; simp only [↓reduceIte]; exact hside v hv (Ne.symm huv)
    · simp only [hux, ↓reduceIte]
      by_cases hvx : v = x.val
      · subst hvx; simp only [↓reduceIte, G.adj_comm u x.val]; exact hside u hu hux
      · simp only [hvx, ↓reduceIte]; exact hR u ⟨hu, hux⟩ v ⟨hv, hvx⟩

private noncomputable def chooseElimStep {X Y : GraphClass} {d s n : ℕ}
    (helim : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), X G →
      ∀ (S : Set (Fin n)), 2 ≤ S.ncard →
        Y (G.induce S) ∨
          (∃ x : S, ((G.induce S).neighborSet x).ncard ≤ d) ∨
          (∃ x y : S, x ≠ y ∧ (G.induce S).symmDiffPair x y ≤ s))
    (G : SimpleGraph (Fin n)) (hG : X G) (S : Set (Fin n)) : Option (ElimStep n (max d s)) := by
  classical
  by_cases hstop : S.ncard < 2 ∨ Y (G.induce S)
  · exact none
  · by_cases hdeg : ∃ x : S, ((G.induce S).neighborSet x).ncard ≤ d
    · exact some (lowDegStep (max d s) G S (Classical.choose hdeg))
    · push Not at hstop
      have hsd : ∃ x y : S, x ≠ y ∧ (G.induce S).symmDiffPair x y ≤ s :=
        ((helim n G hG S hstop.1).resolve_left hstop.2).resolve_left hdeg
      exact some (lowSymmDiffStep (max d s) G S (Classical.choose hsd)
        (Classical.choose (Classical.choose_spec hsd)))

private lemma chooseElimStep_spec {X Y : GraphClass} {d s n : ℕ}
    (helim : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), X G →
      ∀ (S : Set (Fin n)), 2 ≤ S.ncard →
        Y (G.induce S) ∨
          (∃ x : S, ((G.induce S).neighborSet x).ncard ≤ d) ∨
          (∃ x y : S, x ≠ y ∧ (G.induce S).symmDiffPair x y ≤ s))
    (G : SimpleGraph (Fin n)) (hG : X G) (S : Set (Fin n)) :
    match chooseElimStep helim G hG S with
    | none => S.ncard < 2 ∨ Y (G.induce S)
    | some st =>
      st.1 ∈ S ∧
        ∀ (Rnext : Fin n → Fin n → Prop),
          (∀ u ∈ S \ {st.1}, ∀ v ∈ S \ {st.1}, Rnext u v ↔ G.Adj u v) →
          ∀ u ∈ S, ∀ v ∈ S, decodeStepRel (some st) Rnext u v ↔ G.Adj u v := by
  classical
  dsimp [chooseElimStep]
  split_ifs with hstop hdeg
  · exact hstop
  · exact ⟨(Classical.choose hdeg).property,
      decodeStepRel_lowDegStep (le_max_left d s) G S _ (Classical.choose_spec hdeg)⟩
  · push Not at hstop
    have hsd : ∃ x y : S, x ≠ y ∧ (G.induce S).symmDiffPair x y ≤ s :=
      ((helim n G hG S hstop.1).resolve_left hstop.2).resolve_left hdeg
    obtain ⟨hxy, hxy_sd⟩ := Classical.choose_spec (Classical.choose_spec hsd)
    exact ⟨(Classical.choose hsd).property,
      decodeStepRel_lowSymmDiffStep (le_max_right d s) G S _ _ hxy hxy_sd⟩

private noncomputable def buildElimSet {X Y : GraphClass} {d s n : ℕ}
    (helim : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), X G →
      ∀ (S : Set (Fin n)), 2 ≤ S.ncard →
        Y (G.induce S) ∨
          (∃ x : S, ((G.induce S).neighborSet x).ncard ≤ d) ∨
          (∃ x y : S, x ≠ y ∧ (G.induce S).symmDiffPair x y ≤ s))
    (G : SimpleGraph (Fin n)) (hG : X G) : ℕ → Set (Fin n)
  | 0 => Set.univ
  | k + 1 =>
    if k < n then
      match chooseElimStep helim G hG (buildElimSet helim G hG k) with
      | none => buildElimSet helim G hG k
      | some st => buildElimSet helim G hG k \ {st.1}
    else buildElimSet helim G hG k

private lemma exists_elimCode {X Y : GraphClass} (hY : IsGraphClass Y) {d s n : ℕ}
    (helim : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), X G →
      ∀ (S : Set (Fin n)), 2 ≤ S.ncard →
        Y (G.induce S) ∨
          (∃ x : S, ((G.induce S).neighborSet x).ncard ≤ d) ∨
          (∃ x y : S, x ≠ y ∧ (G.induce S).symmDiffPair x y ≤ s))
    (G : SimpleGraph (Fin n)) (hG : X G) :
    ∃ code : ElimCode Y n (max d s), ∀ u v : Fin n, G.Adj u v ↔ decodeElimAdj code u v := by
  classical
  let trace : Fin n → Option (ElimStep n (max d s)) :=
    fun k ↦ chooseElimStep helim G hG (buildElimSet helim G hG k.val)
  have helim_eq : ∀ k : ℕ, elimSet trace k = buildElimSet helim G hG k := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [elimSet, buildElimSet]
      split_ifs with hk
      · dsimp only [trace]; rw [ih]
        rcases chooseElimStep helim G hG (buildElimSet helim G hG k) with _ | _ <;> rfl
      · exact ih
  have hterm : (buildElimSet helim G hG n).ncard < 2 ∨
      Y (G.induce (buildElimSet helim G hG n)) := by
    by_cases hex : ∃ k < n, chooseElimStep helim G hG (buildElimSet helim G hG k) = none
    · obtain ⟨k₀, hk₀, hnone⟩ := hex
      have hspec := chooseElimStep_spec helim G hG (buildElimSet helim G hG k₀)
      rw [hnone] at hspec
      have hfreeze : ∀ j, k₀ ≤ j → buildElimSet helim G hG j = buildElimSet helim G hG k₀ :=
        fun j hj ↦ by
          induction j, hj using Nat.le_induction with
          | base => rfl
          | succ j _ ih =>
            simp only [buildElimSet]
            split_ifs with hjn
            · rw [ih, hnone]
            · exact ih
      exact hfreeze n (le_of_lt hk₀) ▸ hspec
    · push Not at hex
      have hcard_le : ∀ k ≤ n, (buildElimSet helim G hG k).ncard ≤ n - k := fun k hk ↦ by
        induction k with
        | zero => simp [buildElimSet]
        | succ k ih =>
          have hkn : k < n := Nat.lt_of_succ_le hk
          have ihk := ih (le_of_lt hkn)
          rcases hopt : chooseElimStep helim G hG (buildElimSet helim G hG k) with _ | st
          · exact absurd hopt (hex k hkn)
          · have hmem : st.1 ∈ buildElimSet helim G hG k := by
              have hs := chooseElimStep_spec helim G hG (buildElimSet helim G hG k)
              rw [hopt] at hs; exact hs.1
            have hnext : buildElimSet helim G hG (k + 1) =
                buildElimSet helim G hG k \ {st.1} := by
              simp [buildElimSet, hkn, hopt]
            rw [hnext, Set.ncard_sdiff_singleton_of_mem hmem]
            omega
      exact Or.inl (by have := hcard_le n le_rfl; omega)
  let baseOpt : Option (labeledGraphsInClass Y (elimSet trace n).ncard) :=
    if hY_end : Y (G.induce (elimSet trace n)) then
      some (transportInducedGraph hY (elimSet trace n) G hY_end)
    else none
  let code : ElimCode Y n (max d s) := ⟨trace, baseOpt⟩
  have hterm_rel : ∀ u ∈ elimSet trace n, ∀ v ∈ elimSet trace n,
      decodeTerminalRel code u v ↔ G.Adj u v := fun u hu v hv ↦ by
    dsimp [decodeTerminalRel, code, baseOpt]
    split_ifs with hY_end
    · exact ⟨fun ⟨_, _, hadj⟩ ↦ (transportInducedGraph_adj hY _ G hY_end hu hv).mp hadj,
        fun hadj ↦ ⟨hu, hv, (transportInducedGraph_adj hY _ G hY_end hu hv).mpr hadj⟩⟩
    · have hlt2 : (elimSet trace n).ncard < 2 := by
        rw [helim_eq n] at hY_end ⊢; exact hterm.resolve_right hY_end
      have h_eq : u = v := (Set.ncard_le_one_iff (Set.toFinite _)).mp (by omega) hu hv
      rw [h_eq]; simp
  have hback : ∀ m : ℕ, ∀ k : ℕ, k ≤ n → n - k = m →
      ∀ u ∈ elimSet trace k, ∀ v ∈ elimSet trace k,
        decodeRelAt trace (decodeTerminalRel code) k u v ↔ G.Adj u v := by
    intro m
    induction m with
    | zero =>
      intro k hk hsub u hu v hv
      have hkn : k = n := by omega
      subst hkn
      rw [decodeRelAt]; simp only [lt_irrefl, ↓reduceDIte]
      exact hterm_rel u hu v hv
    | succ m ih =>
      intro k _ hsub u hu v hv
      have hkn : k < n := by omega
      have ih_next := ih (k + 1) (by omega) (by omega)
      rw [decodeRelAt]; simp only [hkn, ↓reduceDIte]
      have hspec := chooseElimStep_spec helim G hG (buildElimSet helim G hG k)
      have htr : trace ⟨k, hkn⟩ = chooseElimStep helim G hG (buildElimSet helim G hG k) := rfl
      rcases hopt : chooseElimStep helim G hG (buildElimSet helim G hG k) with _ | st
      · have hnext : elimSet trace (k + 1) = elimSet trace k := by
          simp [elimSet, hkn, htr, hopt]
        rw [htr, hopt]; dsimp [decodeStepRel]
        exact ih_next u (hnext ▸ hu) v (hnext ▸ hv)
      · rw [hopt] at hspec
        have hnext : elimSet trace (k + 1) = buildElimSet helim G hG k \ {st.1} := by
          simp [elimSet, hkn, htr, hopt, helim_eq k]
        rw [htr, hopt]
        exact hspec.2 _ (fun a ha b hb ↦ ih_next a (hnext ▸ ha) b (hnext ▸ hb))
          u (helim_eq k ▸ hu) v (helim_eq k ▸ hv)
  refine ⟨code, fun u v ↦ ?_⟩
  exact (hback n 0 (Nat.zero_le n) (Nat.sub_zero n)
    u (by simp [elimSet]) v (by simp [elimSet])).symm

private lemma classSpeed_zero_le_one (Y : GraphClass) : classSpeed Y 0 ≤ 1 := by
  have : Subsingleton (SimpleGraph (Fin 0)) := ⟨fun G H ↦ by ext u; exact u.elim0⟩
  exact (classSpeed_le_of_injective (fun _ : labeledGraphsInClass Y 0 ↦ ())
    fun _ _ _ ↦ Subtype.ext (Subsingleton.elim _ _)).trans_eq Nat.card_unique

private lemma natCard_elimCode_le {Y : GraphClass} {C L n : ℕ} (hC : 1 ≤ C) (hn : 1 ≤ n)
    (hY_bound : ∀ m : ℕ, 1 ≤ m → classSpeed Y m ≤ (C * m) ^ (C * m)) :
    Nat.card (ElimCode Y n L) ≤ (max 4 (2 * C) * n) ^ ((L + 2 + C) * n) := by
  classical
  have : ∀ trace : Fin n → Option (ElimStep n L),
      Fintype (labeledGraphsInClass Y (elimSet trace n).ncard) := fun trace ↦
    have : Finite (labeledGraphsInClass Y (elimSet trace n).ncard) :=
      (finite_labeledGraphsInClass Y _).to_subtype
    Fintype.ofFinite _
  have hCn_pos : 1 ≤ C * n := Nat.mul_pos hC hn
  have hfiber : ∀ trace : Fin n → Option (ElimStep n L),
      Fintype.card (Option (labeledGraphsInClass Y (elimSet trace n).ncard)) ≤
        (2 * C * n) ^ (C * n) := fun trace ↦ by
    let m := (elimSet trace n).ncard
    have hm_le : m ≤ n :=
      (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq
        (by rw [Set.ncard_univ, Nat.card_fin])
    have hcs : classSpeed Y m ≤ (C * n) ^ (C * n) := by
      rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
      · rw [hm0]; exact (classSpeed_zero_le_one Y).trans (Nat.one_le_pow _ _ hCn_pos)
      · exact (hY_bound m hm_pos).trans <|
          (Nat.pow_le_pow_left (Nat.mul_le_mul_left C hm_le) _).trans
            (Nat.pow_le_pow_right hCn_pos (Nat.mul_le_mul_left C hm_le))
    have hcard_opt : Fintype.card (Option (labeledGraphsInClass Y m)) = classSpeed Y m + 1 := by
      rw [Fintype.card_option, ← Nat.card_eq_fintype_card, classSpeed_eq_natCard]
    have h1_le : 1 ≤ (C * n) ^ (C * n) := Nat.one_le_pow _ _ hCn_pos
    have h2_pow : 2 ≤ 2 ^ (C * n) :=
      (Nat.pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by omega) hCn_pos)
    calc Fintype.card (Option (labeledGraphsInClass Y m))
        = classSpeed Y m + 1 := hcard_opt
      _ ≤ (C * n) ^ (C * n) + (C * n) ^ (C * n) := Nat.add_le_add hcs h1_le
      _ = 2 * (C * n) ^ (C * n) := (two_mul _).symm
      _ ≤ 2 ^ (C * n) * (C * n) ^ (C * n) := Nat.mul_le_mul_right _ h2_pow
      _ = (2 * C * n) ^ (C * n) := by rw [← Nat.mul_pow, Nat.mul_assoc]
  have hstep_card : Fintype.card (Option (ElimStep n L)) ≤ (4 * n) ^ (L + 2) := by
    have hcard_es : Fintype.card (ElimStep n L) = (2 * n) ^ 2 * (n + 1) ^ L := by
      simp only [ElimStep, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
        Fintype.card_fun, Fintype.card_option]
      ring
    have hes_le : Fintype.card (ElimStep n L) ≤ (2 * n) ^ (L + 2) := by
      rw [hcard_es]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : n + 1 ≤ 2 * n) L)).trans_eq
        (by rw [← Nat.pow_add, Nat.add_comm])
    have h1_le : 1 ≤ (2 * n) ^ (L + 2) := Nat.one_le_pow _ _ (by omega)
    have h2_pow : 2 ≤ 2 ^ (L + 2) :=
      (Nat.pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    calc Fintype.card (Option (ElimStep n L))
        = Fintype.card (ElimStep n L) + 1 := Fintype.card_option
      _ ≤ (2 * n) ^ (L + 2) + (2 * n) ^ (L + 2) := Nat.add_le_add hes_le h1_le
      _ = 2 * (2 * n) ^ (L + 2) := (two_mul _).symm
      _ ≤ 2 ^ (L + 2) * (2 * n) ^ (L + 2) := Nat.mul_le_mul_right _ h2_pow
      _ = (4 * n) ^ (L + 2) := by rw [← Nat.mul_pow]; congr 1; ring
  have htrace_card : Fintype.card (Fin n → Option (ElimStep n L)) ≤ (4 * n) ^ ((L + 2) * n) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact (Nat.pow_le_pow_left hstep_card n).trans_eq (Nat.pow_mul (4 * n) (L + 2) n).symm
  let A := max 4 (2 * C)
  have h4A : 4 * n ≤ A * n := Nat.mul_le_mul_right n (le_max_left 4 (2 * C))
  have h2CA : 2 * C * n ≤ A * n := Nat.mul_le_mul_right n (le_max_right 4 (2 * C))
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  calc ∑ trace : Fin n → Option (ElimStep n L),
          Fintype.card (Option (labeledGraphsInClass Y (elimSet trace n).ncard))
      ≤ ∑ _trace : Fin n → Option (ElimStep n L), (2 * C * n) ^ (C * n) :=
        Finset.sum_le_sum fun trace _ ↦ hfiber trace
    _ = Fintype.card (Fin n → Option (ElimStep n L)) * (2 * C * n) ^ (C * n) := by simp
    _ ≤ (4 * n) ^ ((L + 2) * n) * (2 * C * n) ^ (C * n) := Nat.mul_le_mul_right _ htrace_card
    _ ≤ (A * n) ^ ((L + 2) * n) * (A * n) ^ (C * n) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left h4A _) (Nat.pow_le_pow_left h2CA _)
    _ = (A * n) ^ ((L + 2 + C) * n) := by rw [← Nat.pow_add]; congr 1; ring

/-- **At-most-factorial speed from low-degree or low-symmetric-difference elimination.** Suppose
`Y` is an isomorphism-closed graph class of at most factorial speed, and `d, s : ℕ` are constants
such that for every `G : SimpleGraph (Fin n)` in `X` and every subset `S : Set (Fin n)` with
`2 ≤ S.ncard`, the induced subgraph `H = G.induce S` either belongs to `Y`, contains a vertex of
degree at most `d`, or contains two distinct vertices with `H.symmDiffPair x y ≤ s`. Then `X` has
at most factorial speed. -/
theorem hasAtMostFactorialSpeed_of_degree_or_symmDiff_elimination {X Y : GraphClass}
    (hY : IsGraphClass Y) (hY_fact : HasAtMostFactorialSpeed Y) (d s : ℕ)
    (helim : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), X G →
      ∀ (S : Set (Fin n)), 2 ≤ S.ncard →
        Y (G.induce S) ∨
          (∃ x : S, ((G.induce S).neighborSet x).ncard ≤ d) ∨
          (∃ x y : S, x ≠ y ∧ (G.induce S).symmDiffPair x y ≤ s)) :
    HasAtMostFactorialSpeed X := by
  obtain ⟨C, hC, hY_bound⟩ := (hasAtMostFactorialSpeed_iff_exists_nat_pow_bound Y).mp hY_fact
  refine hasAtMostFactorialSpeed_of_injective_encoding (max 4 (2 * C)) (max d s + 2 + C)
    fun n hn ↦ ?_
  have hfin : Finite (ElimCode Y n (max d s)) := finite_elimCode Y n (max d s)
  have hex : ∀ G : labeledGraphsInClass X n,
      ∃ code : ElimCode Y n (max d s), ∀ u v : Fin n, G.val.Adj u v ↔ decodeElimAdj code u v :=
    fun ⟨G, hG⟩ ↦ exists_elimCode hY helim G hG
  let enc : labeledGraphsInClass X n → ElimCode Y n (max d s) := fun G ↦ Classical.choose (hex G)
  have henc_inj : Function.Injective enc := fun G₁ G₂ heq ↦ by
    apply Subtype.ext; ext u v
    rw [Classical.choose_spec (hex G₁) u v, Classical.choose_spec (hex G₂) u v]
    change decodeElimAdj (enc G₁) u v ↔ decodeElimAdj (enc G₂) u v
    rw [heq]
  exact ⟨ElimCode Y n (max d s), hfin, enc, henc_inj, natCard_elimCode_le hC hn hY_bound⟩

/-- For every `s : ℕ`, the hereditary class of graphs satisfying `HasSymmDiffLE s` has at most
factorial speed. -/
theorem hasAtMostFactorialSpeed_of_hasSymmDiffLE (s : ℕ) :
    HasAtMostFactorialSpeed (fun ⦃_⦄ G ↦ G.HasSymmDiffLE s) :=
  hasAtMostFactorialSpeed_of_degree_or_symmDiff_elimination
    isHereditaryGraphClass_cliqueOrIndepClass.isGraphClass
    hasAtMostFactorialSpeed_cliqueOrIndepClass 0 s fun _ G hG S h2 ↦
      Or.inr (Or.inr ((hasSymmDiffLE_iff_subtype G s).mp hG S (Set.toFinite S) h2))

/-- For every `k : ℕ`, the class of graphs satisfying `HasContiguityLE k` has at most factorial
speed. -/
theorem hasAtMostFactorialSpeed_of_hasContiguityLE (k : ℕ) :
    HasAtMostFactorialSpeed (fun ⦃_⦄ G ↦ G.HasContiguityLE k) :=
  (hasAtMostFactorialSpeed_of_hasSymmDiffLE (2 * k)).mono fun _ _ hG ↦ hG.hasSymmDiffLE_two_mul

end EliminationSpeed

/-! ### 5. Open Conjecture on $P_7$-Free Bipartite Graphs -/

section Conjecture

/-- **Symmetric-difference conjecture for $P_7$-free bipartite graphs.** There exists a universal
constant `C : ℕ` such that every finite bipartite simple graph that contains no induced copy of
`pathGraph 7` has hereditary symmetric difference at most `C`. -/
def SymmetricDiffP7BipartiteConjecture : Prop :=
  ∃ C : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
    G.IsBipartite → G.IsInducedSubgraphFree (pathGraph 7) → G.symmDiff ≤ C

lemma symmetricDiffP7BipartiteConjecture_def :
    SymmetricDiffP7BipartiteConjecture =
      (∃ C : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
        G.IsBipartite → G.IsInducedSubgraphFree (pathGraph 7) → G.symmDiff ≤ C) := by rfl

@[simp, grind =] theorem symmetricDiffP7BipartiteConjecture_iff :
    SymmetricDiffP7BipartiteConjecture ↔
      ∃ C : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
        G.IsBipartite → G.IsInducedSubgraphFree (pathGraph 7) → G.symmDiff ≤ C := Iff.rfl

/-- Equivalent `Fin n` formulation of `SimpleGraph.SymmetricDiffP7BipartiteConjecture`. -/
theorem symmetricDiffP7BipartiteConjecture_iff_fin :
    SymmetricDiffP7BipartiteConjecture ↔
      ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.IsBipartite → G.IsInducedSubgraphFree (pathGraph 7) → G.symmDiff ≤ C := by
  rw [symmetricDiffP7BipartiteConjecture_iff]
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun _ G hbip hfree ↦ hC G hbip hfree⟩, fun ⟨C, hC⟩ ↦ ⟨C, ?_⟩⟩
  intro V _ G hbip hfree
  let σ : Fin (Nat.card V) ≃ V := (Finite.equivFin V).symm
  let e : G.comap σ ≃g G := Iso.comap σ G
  have hbip' : (G.comap σ).IsBipartite := let ⟨c⟩ := hbip; ⟨c.comp e.toHom⟩
  have hfree' : (G.comap σ).IsInducedSubgraphFree (pathGraph 7) :=
    (e.isInducedSubgraphFree_iff_left (pathGraph 7)).mpr hfree
  rw [← e.symmDiff_eq]
  exact hC (Nat.card V) (G.comap σ) hbip' hfree'

end Conjecture

/-! ### 6. Concrete Evaluations and Sharpness Witnesses -/

section Witnesses

private lemma pathGraph_hasContiguityLE_one_three : (pathGraph 3).HasContiguityLE 1 := by
  refine ⟨3, Equiv.swap 1 2, fun v ↦ ?_⟩
  fin_cases v
  · refine ⟨fun _ ↦ {2}, fun _ ↦ isIntervalInFin_singleton 2, ?_⟩
    ext i; fin_cases i <;> simp [pathGraph_adj, Equiv.swap_apply_def]
  · refine ⟨fun _ ↦ Set.Icc 0 1, fun _ ↦ isIntervalInFin_Icc 0 1, ?_⟩
    ext i; fin_cases i <;> simp [pathGraph_adj, Equiv.swap_apply_def]
  · refine ⟨fun _ ↦ {2}, fun _ ↦ isIntervalInFin_singleton 2, ?_⟩
    ext i; fin_cases i <;> simp [pathGraph_adj, Equiv.swap_apply_def]

/-- The $3$-vertex path `pathGraph 3` has contiguity `1`. -/
theorem contiguity_pathGraph_three : (pathGraph 3).contiguity = 1 := by
  apply le_antisymm
  · exact ((pathGraph 3).contiguity_le_iff 1).mpr pathGraph_hasContiguityLE_one_three
  · by_contra hlt
    have hbot : pathGraph 3 = ⊥ := (hasContiguityLE_zero_iff (pathGraph 3)).mp
      (((pathGraph 3).contiguity_le_iff 0).mp (by omega))
    have hadj : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
    rw [hbot] at hadj; exact hadj

private lemma pathGraph_hasContiguityLE_one_four : (pathGraph 4).HasContiguityLE 1 := by
  refine ⟨4, Equiv.swap 1 2, fun v ↦ ?_⟩
  fin_cases v
  · refine ⟨fun _ ↦ {2}, fun _ ↦ isIntervalInFin_singleton 2, ?_⟩
    ext i; fin_cases i <;> simp [pathGraph_adj, Equiv.swap_apply_def]
  · refine ⟨fun _ ↦ Set.Icc 0 1, fun _ ↦ isIntervalInFin_Icc 0 1, ?_⟩
    ext i; fin_cases i <;> simp [pathGraph_adj, Equiv.swap_apply_def]
  · refine ⟨fun _ ↦ Set.Icc 2 3, fun _ ↦ isIntervalInFin_Icc 2 3, ?_⟩
    ext i; fin_cases i <;> simp [pathGraph_adj, Equiv.swap_apply_def]
  · refine ⟨fun _ ↦ {1}, fun _ ↦ isIntervalInFin_singleton 1, ?_⟩
    ext i; fin_cases i <;> simp [pathGraph_adj, Equiv.swap_apply_def]

/-- The $4$-vertex path `pathGraph 4` has contiguity `1`. -/
theorem contiguity_pathGraph_four : (pathGraph 4).contiguity = 1 := by
  apply le_antisymm
  · exact ((pathGraph 4).contiguity_le_iff 1).mpr pathGraph_hasContiguityLE_one_four
  · by_contra hlt
    have hbot : pathGraph 4 = ⊥ := (hasContiguityLE_zero_iff (pathGraph 4)).mp
      (((pathGraph 4).contiguity_le_iff 0).mp (by omega))
    have hadj : (pathGraph 4).Adj 0 1 := by simp [pathGraph_adj]
    rw [hbot] at hadj; exact hadj

/-- The $4$-vertex path `pathGraph 4` has hereditary symmetric difference at most `2` (directly
witnessing `symmDiff_le_two_mul_contiguity`). -/
theorem symmDiff_pathGraph_four_le_two : (pathGraph 4).symmDiff ≤ 2 := by
  calc (pathGraph 4).symmDiff ≤ 2 * (pathGraph 4).contiguity :=
        symmDiff_le_two_mul_contiguity (pathGraph 4)
    _ = 2 := by rw [contiguity_pathGraph_four, mul_one]

private lemma exists_distinguishing_pathGraph_four {x y : Fin 4} (hxy : x ≠ y) :
    ∃ z : Fin 4, z ≠ x ∧ z ≠ y ∧ ((pathGraph 4).Adj x z ↔ ¬ (pathGraph 4).Adj y z) := by
  fin_cases x <;> fin_cases y
  all_goals try exact absurd rfl hxy
  all_goals first
    | (refine ⟨2, ?_⟩; simp [pathGraph_adj]; done)
    | (refine ⟨3, ?_⟩; simp [pathGraph_adj]; done)
    | (refine ⟨1, ?_⟩; simp [pathGraph_adj]; done)
    | (refine ⟨0, ?_⟩; simp [pathGraph_adj])

/-- Exact evaluation: the $4$-vertex path `pathGraph 4` has symmetric difference `1`. -/
theorem symmDiff_pathGraph_four : (pathGraph 4).symmDiff = 1 := by
  apply le_antisymm
  · rw [symmDiff_le_iff, hasSymmDiffLE_iff_subtype]
    intro S _ h2
    have hle4 : S.ncard ≤ 4 :=
      (Set.ncard_le_ncard (Set.subset_univ S) (Set.toFinite _)).trans_eq
        (by rw [Set.ncard_univ, Nat.card_fin])
    by_cases h4 : S.ncard = 4
    · have hS_univ : S = Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ S)
        (by rw [Set.ncard_univ, Nat.card_fin, h4]) (Set.toFinite _)
      subst hS_univ
      refine ⟨⟨0, trivial⟩, ⟨1, trivial⟩, by decide, ?_⟩
      rw [symmDiffPair_def]
      have hset : {z : (Set.univ : Set (Fin 4)) | z ≠ ⟨0, trivial⟩ ∧ z ≠ ⟨1, trivial⟩ ∧
          (((pathGraph 4).induce Set.univ).Adj ⟨0, trivial⟩ z ↔
            ¬ ((pathGraph 4).induce Set.univ).Adj ⟨1, trivial⟩ z)} = {⟨2, trivial⟩} := by
        ext ⟨z, _⟩; fin_cases z <;> simp [pathGraph_adj, Subtype.ext_iff]
      rw [hset, Set.ncard_singleton]
    · obtain ⟨x, y, hx, hy, hxy⟩ := (Set.one_lt_ncard_iff (Set.toFinite S)).mp (by omega)
      have hxy' : (⟨x, hx⟩ : S) ≠ ⟨y, hy⟩ := fun h ↦ hxy (congrArg Subtype.val h)
      have hbound := ((pathGraph 4).induce S).symmDiffPair_le_natCard_sub_two hxy'
      rw [Nat.card_coe_set_eq] at hbound
      exact ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy', by omega⟩
  · by_contra hlt
    obtain ⟨x, _, y, _, hxy, hsd0⟩ := (((pathGraph 4).symmDiff_le_iff 0).mp (by omega))
      Set.univ (Set.toFinite _) (by rw [Set.ncard_univ, Nat.card_fin]; omega)
    let e : (pathGraph 4).induce Set.univ ≃g pathGraph 4 :=
      { toEquiv := Equiv.Set.univ (Fin 4), map_rel_iff' := fun {a b} ↦ Iff.rfl }
    have hpos : 0 < ((pathGraph 4).induce Set.univ).symmDiffPair ⟨x, trivial⟩ ⟨y, trivial⟩ := by
      rw [← e.symmDiffPair_eq]
      exact (Set.ncard_pos (Set.toFinite _)).mpr (exists_distinguishing_pathGraph_four hxy)
    omega

/-- Sharpness witness for contiguity: `completeGraph (Fin 3)` has contiguity `2` (whereas its
hereditary symmetric difference is `0`). -/
theorem contiguity_completeGraph_fin_three : (completeGraph (Fin 3)).contiguity = 2 := by
  apply le_antisymm
  · rw [contiguity_le_iff]
    refine ⟨3, Equiv.refl (Fin 3), fun v ↦ ?_⟩
    fin_cases v
    · refine ⟨fun r ↦ if r = 0 then Set.Icc 1 2 else ∅, fun r ↦ ?_, ?_⟩
      · fin_cases r <;> [exact isIntervalInFin_Icc 1 2; exact isIntervalInFin_empty 3]
      · ext i; fin_cases i <;> simp [completeGraph]
    · refine ⟨fun r ↦ if r = 0 then {0} else {2}, fun r ↦ ?_, ?_⟩
      · fin_cases r <;> [exact isIntervalInFin_singleton 0; exact isIntervalInFin_singleton 2]
      · ext i; fin_cases i <;> simp [completeGraph]
    · refine ⟨fun r ↦ if r = 0 then Set.Icc 0 1 else ∅, fun r ↦ ?_, ?_⟩
      · fin_cases r <;> [exact isIntervalInFin_Icc 0 1; exact isIntervalInFin_empty 3]
      · ext i; fin_cases i <;> simp [completeGraph]
  · by_contra hlt
    obtain ⟨n, σ, hord⟩ := ((completeGraph (Fin 3)).contiguity_le_iff 1).mp (by omega)
    have hn : n = 3 := by simpa using Nat.card_congr σ
    subst hn
    obtain ⟨P, hP_int, hP_eq⟩ := hord (σ 1)
    have hmem : ∀ i : Fin 3, i ≠ 1 → i ∈ P 0 := fun i hi ↦ by
      have h : i ∈ {j : Fin 3 | (completeGraph (Fin 3)).Adj (σ 1) (σ j)} := by
        simp [completeGraph, σ.injective.ne_iff, hi.symm]
      rw [hP_eq] at h; obtain ⟨r, hr⟩ := Set.mem_iUnion.mp h; fin_cases r; exact hr
    have h1_mem : (1 : Fin 3) ∈ P 0 :=
      hP_int 0 (hmem 0 (by decide)) (hmem 2 (by decide)) (by decide) (by decide)
    have h1_adj : (1 : Fin 3) ∈ {j : Fin 3 | (completeGraph (Fin 3)).Adj (σ 1) (σ j)} := by
      rw [hP_eq]; exact Set.mem_iUnion.mpr ⟨0, h1_mem⟩
    exact (completeGraph (Fin 3)).loopless.irrefl (σ 1) h1_adj

/-- Concrete evaluation: the complete graph `completeGraph (Fin 4)` has $h$-index `3`. -/
theorem hIndex_completeGraph_fin_four : (completeGraph (Fin 4)).hIndex = 3 := by
  apply le_antisymm
  · simpa using hIndex_le_natCard_sub_one (completeGraph (Fin 4))
  · rw [le_hIndex_iff, hasHIndexAtLeast_iff_ncard_le]
    have hdeg : ∀ v : Fin 4, 3 ≤ ((completeGraph (Fin 4)).neighborSet v).ncard := fun v ↦ by
      have hset : (completeGraph (Fin 4)).neighborSet v = Set.univ \ {v} := by
        ext w; simp [completeGraph, eq_comm]
      rw [hset, Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), Set.ncard_univ,
        Nat.card_fin, Set.ncard_singleton]
    have huniv : {v : Fin 4 | 3 ≤ ((completeGraph (Fin 4)).neighborSet v).ncard} = Set.univ :=
      Set.eq_univ_of_forall hdeg
    rw [huniv, Set.ncard_univ, Nat.card_fin]; omega

end Witnesses

end SimpleGraph
