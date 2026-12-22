module

public import PaperLib.Combinatorics.LatinSquare.CompletionGraph
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

/-!
# Multipartite Clique Decomposition Definitions and Threshold Bounds

Canonical balanced `r`-partite partitions, cross-degrees, `K_r`-divisibility, integral and
fractional `K_r`-decompositions, isomorphism transport, the complete equipartite and
parity-twisted blow-up families, and the fractional `K_r`-decomposition threshold `δ*_{K_r}`
together with the elementary bounds `1 / 2 ≤ δ*_{K_r} ≤ 1`.

## Main declarations

* `SimpleGraph.multipartitePart`, `SimpleGraph.IsMultipartiteWith`,
  `SimpleGraph.multipartiteCrossDegreeSet`, `SimpleGraph.multipartiteMinDegree`,
  `SimpleGraph.IsCliqueDivisibleMultipartite`, `SimpleGraph.IsCliqueDecomposition`,
  `SimpleGraph.HasCliqueDecomposition`, `SimpleGraph.IsFractionalCliqueDecomposition`,
  `SimpleGraph.HasFractionalCliqueDecomposition`
* `SimpleGraph.parityTwistedBlowup`, `SimpleGraph.IsAsymptoticFractionalCliqueDecompBound`,
  `SimpleGraph.fractionalCliqueDecompThreshold`,
  `SimpleGraph.half_le_fractionalCliqueDecompThreshold`,
  `SimpleGraph.fractionalCliqueDecompThreshold_le_one`
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### Section 1: Multipartite Partitions, Cross-Degrees, Divisibility, and Decompositions -/

section CanonicalParts

/-- The `i`-th canonical vertex class `{i} × Fin n` of `Fin r × Fin n`. -/
def multipartitePart (r n : ℕ) (i : Fin r) : Finset (Fin r × Fin n) :=
  Finset.univ.image (fun u : Fin n ↦ (i, u))

/-- Definitional equality unfolding `multipartitePart r n i`. -/
lemma multipartitePart_def (r n : ℕ) (i : Fin r) :
    multipartitePart r n i = Finset.univ.image (fun u : Fin n ↦ (i, u)) := rfl

/-- Membership characterization for `multipartitePart r n i`: `v.1 = i`. -/
@[simp, grind =] lemma mem_multipartitePart_iff {r n : ℕ} {i : Fin r} {v : Fin r × Fin n} :
    v ∈ multipartitePart r n i ↔ v.1 = i :=
  ⟨fun h ↦ let ⟨_, _, hv⟩ := Finset.mem_image.mp h; (Prod.mk.inj hv).1.symm,
    fun h ↦ Finset.mem_image.mpr ⟨v.2, Finset.mem_univ _, Prod.ext h.symm rfl⟩⟩

/-- Each canonical part `multipartitePart r n i` has cardinality `n`. -/
@[simp, grind =] lemma card_multipartitePart (r n : ℕ) (i : Fin r) :
    (multipartitePart r n i).card = n := by
  rw [multipartitePart_def, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
    Finset.card_univ, Fintype.card_fin]

/-- Distinct canonical parts `multipartitePart r n i` and `multipartitePart r n j` are disjoint. -/
lemma disjoint_multipartitePart {r n : ℕ} {i j : Fin r} (hij : i ≠ j) :
    Disjoint (multipartitePart r n i) (multipartitePart r n j) :=
  Finset.disjoint_left.mpr fun _ hi hj ↦
    hij ((mem_multipartitePart_iff.mp hi).symm.trans (mem_multipartitePart_iff.mp hj))

/-- The canonical parts `multipartitePart r n i` cover `Finset.univ : Finset (Fin r × Fin n)`. -/
lemma biUnion_multipartitePart (r n : ℕ) :
    Finset.univ.biUnion (multipartitePart r n) = Finset.univ := by
  ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, mem_multipartitePart_iff, true_and,
    iff_true]; exact ⟨v.1, rfl⟩

end CanonicalParts

section MultipartitePartitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `P : Fin r → Finset V` partitions `Finset.univ` into `r` pairwise disjoint independent sets
of `G`. -/
def IsMultipartiteWith {r : ℕ} (G : SimpleGraph V) (P : Fin r → Finset V) : Prop :=
  Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧ Finset.univ.biUnion P = Finset.univ ∧
    ∀ i : Fin r, ∀ u ∈ P i, ∀ v ∈ P i, ¬ G.Adj u v

/-- Equivalence characterization of `G.IsMultipartiteWith P`. -/
@[simp, grind =] lemma isMultipartiteWith_iff {r : ℕ} {G : SimpleGraph V} {P : Fin r → Finset V} :
    G.IsMultipartiteWith P ↔
      Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧ Finset.univ.biUnion P = Finset.univ ∧
        ∀ i : Fin r, ∀ u ∈ P i, ∀ v ∈ P i, ¬ G.Adj u v := Iff.rfl

/-- Every vertex `v : V` belongs to some part `P i` of a multipartite partition `P`. -/
lemma IsMultipartiteWith.mem_parts {r : ℕ} {G : SimpleGraph V} {P : Fin r → Finset V}
    (hG : G.IsMultipartiteWith P) (v : V) : ∃ i : Fin r, v ∈ P i := by
  simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and] using
    (hG.2.1.symm ▸ Finset.mem_univ v : v ∈ Finset.univ.biUnion P)

/-- At `r = 3`, `SimpleGraph.IsMultipartiteWith` agrees with `SimpleGraph.IsTripartiteWith`. -/
theorem isMultipartiteWith_three_iff {G : SimpleGraph V} {P : Fin 3 → Finset V} :
    G.IsMultipartiteWith P ↔ G.IsTripartiteWith (P 0) (P 1) (P 2) := by
  have huniv_eq : Finset.univ.biUnion P = P 0 ∪ P 1 ∪ P 2 := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
      Fin.exists_fin_succ, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      IsEmpty.exists_iff, or_false]; tauto
  rw [isMultipartiteWith_iff, isTripartiteWith_iff, huniv_eq]
  refine ⟨fun ⟨hdisj, huniv, hind⟩ ↦
      ⟨hdisj (by decide), hdisj (by decide), hdisj (by decide), huniv, hind 0, hind 1, hind 2⟩,
    fun ⟨hd01, hd02, hd12, huniv, hi0, hi1, hi2⟩ ↦ ⟨fun i j hij ↦ ?_, huniv, fun i ↦ ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> simp_all [Disjoint.symm]
  · fin_cases i <;> assumption

/-- Every `r`-clique in an `r`-partite graph `(G, P)` meets each part `P i` in a unique vertex. -/
lemma IsMultipartiteWith.card_inter_part_eq_one {r : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Fin r → Finset V} (hG : G.IsMultipartiteWith P) {K : Finset V} (hK : K ∈ G.cliqueFinset r)
    (i : Fin r) : (K ∩ P i).card = 1 := by
  have hcl := mem_cliqueFinset_iff.mp hK
  have hle : ∀ j : Fin r, (K ∩ P j).card ≤ 1 := fun j ↦ Finset.card_le_one.mpr fun u hu v hv ↦
    by_contra fun hne ↦ hG.2.2 j u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2
      (hcl.isClique (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hv).1 hne)
  have hbiU : Finset.univ.biUnion (fun j ↦ K ∩ P j) = K := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, true_and]
    exact ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ let ⟨j, hj⟩ := hG.mem_parts v; ⟨j, hv, hj⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin r)) : Set (Fin r))
      (fun j ↦ K ∩ P j) := fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    Finset.disjoint_left.mp (hG.1 hne) (Finset.mem_inter.mp hx₁).2 (Finset.mem_inter.mp hx₂).2
  have hsum : ∑ j : Fin r, (K ∩ P j).card = r := by
      rw [← Finset.card_biUnion hdisj, hbiU, hcl.card_eq]
  exact ((Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hle j)).mp (by simp [hsum])) i (Finset.mem_univ i)

/-- Every balanced `r`-partite graph `(G, P)` with parts of size `n` admits a bijection
`Fin r × Fin n ≃ V` sending `multipartitePart r n i` onto `P i` for every `i`. -/
theorem IsMultipartiteWith.exists_equiv_multipartitePart {r n : ℕ} {G : SimpleGraph V}
    {P : Fin r → Finset V} (hG : G.IsMultipartiteWith P) (hcard : ∀ i : Fin r, (P i).card = n) :
    ∃ e : Fin r × Fin n ≃ V, ∀ i : Fin r, (multipartitePart r n i).map e.toEmbedding = P i := by
  let ePart (i : Fin r) : Fin n ≃ {v : V // v ∈ P i} :=
    (Fintype.equivFinOfCardEq (by simp [hcard i])).symm
  let g : Fin r × Fin n → V := fun p ↦ (ePart p.1 p.2).val
  have hginj : Function.Injective g := by
    rintro ⟨i₁, u₁⟩ ⟨i₂, u₂⟩ heq; dsimp [g] at heq
    by_cases hij : i₁ = i₂
    · subst hij; exact Prod.ext rfl ((ePart i₁).injective (Subtype.ext heq))
    · exact False.elim (Finset.disjoint_left.mp (hG.1 hij) (ePart i₁ u₁).property (heq ▸
        (ePart i₂ u₂).property))
  have hcardV : Fintype.card (Fin r × Fin n) = Fintype.card V := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← Finset.card_univ, ← hG.2.1,
      Finset.card_biUnion (fun _ _ _ _ hne ↦ hG.1 hne)]; simp [hcard]
  refine ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, hcardV⟩),
    fun i ↦ Finset.ext fun v ↦ ?_⟩
  simp only [Finset.mem_map, mem_multipartitePart_iff, Equiv.toEmbedding_apply]
  exact ⟨fun ⟨⟨j, u⟩, hj, hv⟩ ↦ by subst hj; exact hv ▸ (ePart j u).property,
    fun hv ↦ ⟨(i, (ePart i).symm ⟨v, hv⟩), rfl,
      congrArg Subtype.val ((ePart i).apply_symm_apply ⟨v, hv⟩)⟩⟩

end MultipartitePartitions

/-- A graph on `Fin r × Fin n` with no edges inside any fiber `{i} × Fin n` is multipartite with
the canonical parts `multipartitePart r n`. -/
lemma isMultipartiteWith_of_not_adj_fst_eq {r n : ℕ} {G : SimpleGraph (Fin r × Fin n)}
    (h : ∀ u v : Fin r × Fin n, u.1 = v.1 → ¬ G.Adj u v) :
    G.IsMultipartiteWith (multipartitePart r n) :=
  ⟨fun _ _ hij ↦ disjoint_multipartitePart hij, biUnion_multipartitePart r n,
    fun _ u hu v hv ↦ h u v ((mem_multipartitePart_iff.mp hu).trans
      (mem_multipartitePart_iff.mp hv).symm)⟩

section MultipartiteMinDegree

variable {V : Type*}

/-- Finset of all cross-degrees `G.crossDegree (P j) v` over ordered pairs `i ≠ j` and `v ∈ P i`. -/
def multipartiteCrossDegreeSet {r : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Fin r → Finset V) : Finset ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin r × Fin r ↦ p.1 ≠ p.2)).biUnion
    (fun p ↦ (P p.1).image (G.crossDegree (P p.2)))

/-- Definitional equality unfolding `G.multipartiteCrossDegreeSet P`. -/
lemma multipartiteCrossDegreeSet_def {r : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Fin r → Finset V) :
    G.multipartiteCrossDegreeSet P =
      ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin r × Fin r ↦ p.1 ≠ p.2)).biUnion
        (fun p ↦ (P p.1).image (G.crossDegree (P p.2))) := rfl

/-- Membership characterization for `G.multipartiteCrossDegreeSet P`. -/
@[simp, grind =] lemma mem_multipartiteCrossDegreeSet_iff {r : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : Fin r → Finset V) (d : ℕ) :
    d ∈ G.multipartiteCrossDegreeSet P ↔
      ∃ i j : Fin r, i ≠ j ∧ ∃ v ∈ P i, G.crossDegree (P j) v = d := by
  simp only [multipartiteCrossDegreeSet_def, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_image, Prod.exists]

/-- At `r = 3`, `G.multipartiteCrossDegreeSet P` agrees with
`G.crossDegreeSet (P 0) (P 1) (P 2)`. -/
lemma multipartiteCrossDegreeSet_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Fin 3 → Finset V) :
    G.multipartiteCrossDegreeSet P = G.crossDegreeSet (P 0) (P 1) (P 2) := by
  ext d; rw [mem_multipartiteCrossDegreeSet_iff, mem_crossDegreeSet_iff]
  refine ⟨fun ⟨i, j, hij, h⟩ ↦ by fin_cases i <;> fin_cases j <;> simp_all, ?_⟩
  rintro (h | h | h | h | h | h)
  exacts [⟨0, 1, by decide, h⟩, ⟨0, 2, by decide, h⟩, ⟨1, 0, by decide, h⟩,
    ⟨1, 2, by decide, h⟩, ⟨2, 0, by decide, h⟩, ⟨2, 1, by decide, h⟩]

/-- Partite minimum degree `δ̂_P(G)` across all ordered pairs of distinct parts in `P` (defaulting
to `0` when the cross-degree set is empty). -/
def multipartiteMinDegree {r : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Fin r → Finset V) : ℕ :=
  if h : (G.multipartiteCrossDegreeSet P).Nonempty then (G.multipartiteCrossDegreeSet P).min' h
  else 0

/-- Definitional equality unfolding `G.multipartiteMinDegree P`. -/
lemma multipartiteMinDegree_def {r : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Fin r → Finset V) :
    G.multipartiteMinDegree P =
      if h : (G.multipartiteCrossDegreeSet P).Nonempty then (G.multipartiteCrossDegreeSet P).min' h
      else 0 := rfl

/-- At `r = 3`, `SimpleGraph.multipartiteMinDegree` agrees with `SimpleGraph.partiteMinDegree`. -/
@[simp] theorem multipartiteMinDegree_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Fin 3 → Finset V) : G.multipartiteMinDegree P = G.partiteMinDegree (P 0) (P 1) (P 2) :=
  congrArg (fun s : Finset ℕ ↦ if h : s.Nonempty then s.min' h else 0)
    (G.multipartiteCrossDegreeSet_three P)

/-- When every part `P i` has cardinality `n`, `G.multipartiteMinDegree P ≤ n`. -/
lemma multipartiteMinDegree_le_of_card_eq {r n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : Fin r → Finset V} (hcard : ∀ i : Fin r, (P i).card = n) :
    G.multipartiteMinDegree P ≤ n := by
  by_cases hcs : (G.multipartiteCrossDegreeSet P).Nonempty
  · simp only [multipartiteMinDegree_def, hcs, dite_true]
    rcases (G.mem_multipartiteCrossDegreeSet_iff P _).mp (Finset.min'_mem _ hcs) with
      ⟨_, j, _, v, _, hd⟩
    exact hd ▸ hcard j ▸ G.crossDegree_le_card (P j) v
  · simp [multipartiteMinDegree_def, hcs]

/-- For `2 ≤ r` and balanced parts of size `n` with `k ≤ n`, `k ≤ G.multipartiteMinDegree P` iff
every vertex in every part `P i` has at least `k` neighbors in every other part `P j`. -/
lemma le_multipartiteMinDegree_iff_of_card_eq {r n k : ℕ} (hr : 2 ≤ r) (G : SimpleGraph V)
    [DecidableRel G.Adj] {P : Fin r → Finset V} (hcard : ∀ i : Fin r, (P i).card = n)
    (hk : k ≤ n) :
    k ≤ G.multipartiteMinDegree P ↔
      ∀ i j : Fin r, i ≠ j → ∀ v ∈ P i, k ≤ G.crossDegree (P j) v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; simp
  · obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp ((hcard ⟨0, by omega⟩).symm ▸ hn)
    have hcs : (G.multipartiteCrossDegreeSet P).Nonempty :=
      ⟨_, (G.mem_multipartiteCrossDegreeSet_iff P _).mpr
        ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], v₀, hv₀, rfl⟩⟩
    simp only [multipartiteMinDegree_def, hcs, dite_true, Finset.le_min'_iff,
      mem_multipartiteCrossDegreeSet_iff]
    exact ⟨fun h i j hij v hv ↦ h _ ⟨i, j, hij, v, hv, rfl⟩,
      fun h _ ⟨i, j, hij, v, hv, hd⟩ ↦ hd ▸ h i j hij v hv⟩

end MultipartiteMinDegree

section CliqueDivisibilityAndDecompositions

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (G) in
/-- `K_r`-divisibility of an `r`-partite graph `(G, P)`: `P` partitions `V` into `r` independent
sets and every vertex `v ∈ P i` has equal cross-degrees into all parts `j, k ≠ i`. -/
def IsCliqueDivisibleMultipartite {r : ℕ} (P : Fin r → Finset V) : Prop :=
  G.IsMultipartiteWith P ∧
    ∀ i j k : Fin r, i ≠ j → i ≠ k → ∀ v ∈ P i, G.crossDegree (P j) v = G.crossDegree (P k) v

/-- Equivalence characterization of `G.IsCliqueDivisibleMultipartite P`. -/
@[simp, grind =] lemma isCliqueDivisibleMultipartite_iff {r : ℕ} {P : Fin r → Finset V} :
    G.IsCliqueDivisibleMultipartite P ↔
      G.IsMultipartiteWith P ∧
        ∀ i j k : Fin r, i ≠ j → i ≠ k →
          ∀ v ∈ P i, G.crossDegree (P j) v = G.crossDegree (P k) v := Iff.rfl

/-- At `r = 3`, `IsCliqueDivisibleMultipartite` agrees with `IsTriangleDivisible`. -/
theorem isCliqueDivisibleMultipartite_three_iff {P : Fin 3 → Finset V} :
    G.IsCliqueDivisibleMultipartite P ↔ G.IsTriangleDivisible (P 0) (P 1) (P 2) := by
  rw [isCliqueDivisibleMultipartite_iff, isTriangleDivisible_iff, isMultipartiteWith_three_iff]
  refine ⟨fun ⟨htri, hdeg⟩ ↦ ⟨htri, hdeg 0 1 2 (by decide) (by decide),
      hdeg 1 0 2 (by decide) (by decide), hdeg 2 0 1 (by decide) (by decide)⟩,
    fun ⟨htri, hx, hy, hz⟩ ↦ ⟨htri, fun i j k hij hik v hv ↦ ?_⟩⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

variable (G) in
/-- A family `𝒯` of `r`-cliques of `G` forms an integral `K_r`-decomposition when every edge of
`G` lies in a unique `K ∈ 𝒯`. -/
def IsCliqueDecomposition (r : ℕ) (𝒯 : Finset (Finset V)) : Prop :=
  (∀ K ∈ 𝒯, K ∈ G.cliqueFinset r) ∧ ∀ e ∈ G.edgeFinset, ∃! K, K ∈ 𝒯 ∧ ∀ v ∈ e, v ∈ K

/-- Equivalence characterization of `G.IsCliqueDecomposition r 𝒯`. -/
@[simp, grind =] lemma isCliqueDecomposition_iff {r : ℕ} {𝒯 : Finset (Finset V)} :
    G.IsCliqueDecomposition r 𝒯 ↔
      (∀ K ∈ 𝒯, K ∈ G.cliqueFinset r) ∧
        ∀ e ∈ G.edgeFinset, ∃! K, K ∈ 𝒯 ∧ ∀ v ∈ e, v ∈ K := Iff.rfl

/-- At `r = 3`, `IsCliqueDecomposition` agrees with `IsTriangleDecomposition`. -/
theorem isCliqueDecomposition_three_iff {𝒯 : Finset (Finset V)} :
    G.IsCliqueDecomposition 3 𝒯 ↔ G.IsTriangleDecomposition 𝒯 := Iff.rfl

variable (G) in
/-- Predicate that `G` admits an integral `K_r`-decomposition. -/
def HasCliqueDecomposition (r : ℕ) : Prop := ∃ 𝒯 : Finset (Finset V), G.IsCliqueDecomposition r 𝒯

/-- Equivalence characterization of `G.HasCliqueDecomposition r`. -/
@[simp, grind =] lemma hasCliqueDecomposition_iff {r : ℕ} :
    G.HasCliqueDecomposition r ↔ ∃ 𝒯 : Finset (Finset V), G.IsCliqueDecomposition r 𝒯 := Iff.rfl

/-- At `r = 3`, `HasCliqueDecomposition` agrees with `HasTriangleDecomposition`. -/
theorem hasCliqueDecomposition_three_iff :
    G.HasCliqueDecomposition 3 ↔ G.HasTriangleDecomposition := Iff.rfl

variable (G) in
/-- Nonnegative weighting `w : Finset V → ℝ` vanishing outside `G.cliqueFinset r` and summing to
`1` over all `r`-cliques containing each edge of `G`. -/
def IsFractionalCliqueDecomposition (r : ℕ) (w : Finset V → ℝ) : Prop :=
  (∀ K, 0 ≤ w K) ∧ (∀ K, K ∉ G.cliqueFinset r → w K = 0) ∧
    ∀ e ∈ G.edgeFinset, ∑ K ∈ (G.cliqueFinset r).filter (fun K ↦ ∀ v ∈ e, v ∈ K), w K = 1

/-- Equivalence characterization of `G.IsFractionalCliqueDecomposition r w`. -/
@[simp, grind =] lemma isFractionalCliqueDecomposition_iff {r : ℕ} {w : Finset V → ℝ} :
    G.IsFractionalCliqueDecomposition r w ↔
      (∀ K, 0 ≤ w K) ∧ (∀ K, K ∉ G.cliqueFinset r → w K = 0) ∧
        ∀ e ∈ G.edgeFinset,
          ∑ K ∈ (G.cliqueFinset r).filter (fun K ↦ ∀ v ∈ e, v ∈ K), w K = 1 := Iff.rfl

/-- At `r = 3`, `IsFractionalCliqueDecomposition` agrees with
`IsFractionalTriangleDecomposition`. -/
theorem isFractionalCliqueDecomposition_three_iff {w : Finset V → ℝ} :
    G.IsFractionalCliqueDecomposition 3 w ↔ G.IsFractionalTriangleDecomposition w := Iff.rfl

variable (G) in
/-- Predicate that `G` admits a fractional `K_r`-decomposition. -/
def HasFractionalCliqueDecomposition (r : ℕ) : Prop :=
  ∃ w : Finset V → ℝ, G.IsFractionalCliqueDecomposition r w

/-- Equivalence characterization of `G.HasFractionalCliqueDecomposition r`. -/
@[simp, grind =] lemma hasFractionalCliqueDecomposition_iff {r : ℕ} :
    G.HasFractionalCliqueDecomposition r ↔
      ∃ w : Finset V → ℝ, G.IsFractionalCliqueDecomposition r w := Iff.rfl

/-- At `r = 3`, `HasFractionalCliqueDecomposition` agrees with
`HasFractionalTriangleDecomposition`. -/
theorem hasFractionalCliqueDecomposition_three_iff :
    G.HasFractionalCliqueDecomposition 3 ↔ G.HasFractionalTriangleDecomposition := Iff.rfl

/-- `{0, 1}` indicator weighting converts an integral `K_r`-decomposition into a fractional one. -/
theorem IsCliqueDecomposition.isFractionalCliqueDecomposition {r : ℕ} {𝒯 : Finset (Finset V)}
    (h𝒯 : G.IsCliqueDecomposition r 𝒯) :
    G.IsFractionalCliqueDecomposition r (fun K ↦ if K ∈ 𝒯 then (1 : ℝ) else 0) := by
  refine ⟨fun _ ↦ by dsimp; split_ifs <;> positivity,
    fun K hnot ↦ ite_eq_right_iff.mpr fun hK ↦ (hnot (h𝒯.1 K hK)).elim, fun e he ↦ ?_⟩
  rcases h𝒯.2 e he with ⟨K₀, ⟨hK₀mem, hK₀e⟩, huniq⟩
  rw [Finset.sum_eq_single K₀]
  · simp [hK₀mem]
  · intro K hKcl hne
    have hnot : K ∉ 𝒯 := fun hKm ↦ hne (huniq K ⟨hKm, (Finset.mem_filter.mp hKcl).2⟩)
    simp [hnot]
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨h𝒯.1 K₀ hK₀mem, hK₀e⟩))

/-- Every graph admitting an integral `K_r`-decomposition also admits a fractional
`K_r`-decomposition. -/
theorem HasCliqueDecomposition.hasFractionalCliqueDecomposition {r : ℕ}
    (h : G.HasCliqueDecomposition r) : G.HasFractionalCliqueDecomposition r :=
  let ⟨_, h𝒯⟩ := h; ⟨_, h𝒯.isFractionalCliqueDecomposition⟩

/-- Under a fractional `K_r`-decomposition `w` of an `r`-partite graph `(G, P)`, every cross-degree
`G.crossDegree (P j) v` (`i ≠ j`, `v ∈ P i`) equals the total weight of `r`-cliques containing
`v`. -/
lemma IsFractionalCliqueDecomposition.crossDegree_eq_sum {r : ℕ} {P : Fin r → Finset V}
    (hG : G.IsMultipartiteWith P) {w : Finset V → ℝ} (hw : G.IsFractionalCliqueDecomposition r w)
    {i j : Fin r} (hij : i ≠ j) {v : V} (hv : v ∈ P i) :
    (G.crossDegree (P j) v : ℝ) = ∑ K ∈ (G.cliqueFinset r).filter (v ∈ ·), w K := by
  let F : V → Finset (Finset V) :=
    fun u ↦ (G.cliqueFinset r).filter (fun K ↦ ∀ z ∈ s(v, u), z ∈ K)
  have h1 : (G.crossDegree (P j) v : ℝ) = ∑ u ∈ G.crossNeighbors (P j) v, ∑ K ∈ F u, w K := by
    rw [crossDegree_def, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Nat.cast_one]
    exact (hw.2.2 s(v, u) (mem_edgeFinset.mpr ((G.mem_crossNeighbors_iff (P j) v u).mp hu).2)).symm
  have hdisj : Set.PairwiseDisjoint (G.crossNeighbors (P j) v : Set V) F := fun u₁ hu₁ u₂ hu₂ hne ↦
    Finset.disjoint_left.mpr fun K hK₁ hK₂ ↦ hG.2.2 j u₁
      ((G.mem_crossNeighbors_iff (P j) v u₁).mp hu₁).1 u₂
      ((G.mem_crossNeighbors_iff (P j) v u₂).mp hu₂).1
      ((mem_cliqueFinset_iff.mp (Finset.mem_filter.mp hK₁).1).isClique
        ((Finset.mem_filter.mp hK₁).2 u₁ (Sym2.mem_mk_right _ _))
        ((Finset.mem_filter.mp hK₂).2 u₂ (Sym2.mem_mk_right _ _)) hne)
  have hbiU : (G.crossNeighbors (P j) v).biUnion F = (G.cliqueFinset r).filter (v ∈ ·) := by
    ext K; simp only [Finset.mem_biUnion, mem_crossNeighbors_iff, Finset.mem_filter, and_assoc, F]
    refine ⟨fun ⟨_, _, _, hcl, he⟩ ↦ ⟨hcl, he v (Sym2.mem_mk_left _ _)⟩, fun ⟨hcl, hvK⟩ ↦ ?_⟩
    rcases Finset.card_eq_one.mp (hG.card_inter_part_eq_one hcl j) with ⟨u, hu⟩
    have hu' := Finset.mem_inter.mp (hu ▸ Finset.mem_singleton_self u)
    have hne : v ≠ u := fun heq ↦ Finset.disjoint_left.mp (hG.1 hij) hv (heq ▸ hu'.2)
    exact ⟨u, hu'.2, (mem_cliqueFinset_iff.mp hcl).isClique hvK hu'.1 hne, hcl,
      fun z hz ↦ (Sym2.mem_iff.mp hz).elim (· ▸ hvK) (· ▸ hu'.1)⟩
  rw [h1, ← Finset.sum_biUnion hdisj, hbiU]

/-- Every `r`-partite graph admitting a fractional `K_r`-decomposition is `K_r`-divisible. -/
theorem HasFractionalCliqueDecomposition.isCliqueDivisibleMultipartite {r : ℕ}
    {P : Fin r → Finset V} (hfrac : G.HasFractionalCliqueDecomposition r)
    (hG : G.IsMultipartiteWith P) : G.IsCliqueDivisibleMultipartite P := by
  rcases hfrac with ⟨w, hw⟩
  refine ⟨hG, fun i j k hij hik v hv ↦ Nat.cast_injective (R := ℝ) ?_⟩
  rw [hw.crossDegree_eq_sum hG hij hv, hw.crossDegree_eq_sum hG hik hv]

/-- Every `r`-partite graph admitting an integral `K_r`-decomposition is `K_r`-divisible. -/
theorem HasCliqueDecomposition.isCliqueDivisibleMultipartite {r : ℕ} {P : Fin r → Finset V}
    (hint : G.HasCliqueDecomposition r) (hG : G.IsMultipartiteWith P) :
    G.IsCliqueDivisibleMultipartite P :=
  hint.hasFractionalCliqueDecomposition.isCliqueDivisibleMultipartite hG

end CliqueDivisibilityAndDecompositions

namespace Iso

section MinDegreeMap
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma map_symm_map (φ : G ≃g H) (s : Finset V) :
    (s.map φ.toEquiv.toEmbedding).map φ.symm.toEquiv.toEmbedding = s := by
  ext x; simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
  exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, heq⟩ ↦ (φ.symm_apply_apply a ▸ heq : a = x) ▸ ha,
    fun hx ↦ ⟨φ x, ⟨x, hx, rfl⟩, φ.symm_apply_apply x⟩⟩

/-- Graph isomorphisms preserve `SimpleGraph.multipartiteMinDegree`. -/
theorem multipartiteMinDegree_map [DecidableRel G.Adj] [DecidableRel H.Adj] {r : ℕ}
    (φ : G ≃g H) (P : Fin r → Finset V) :
    H.multipartiteMinDegree (fun i ↦ (P i).map φ.toEquiv.toEmbedding) =
      G.multipartiteMinDegree P := by
  have hset : H.multipartiteCrossDegreeSet (fun i ↦ (P i).map φ.toEquiv.toEmbedding) =
      G.multipartiteCrossDegreeSet P := by
    ext d; simp only [mem_multipartiteCrossDegreeSet_iff, Finset.mem_map, Equiv.toEmbedding_apply,
      RelIso.coe_fn_toEquiv]
    exact ⟨fun ⟨i, j, hij, _, ⟨v, hv, rfl⟩, hd⟩ ↦
        ⟨i, j, hij, v, hv, (φ.crossDegree_map (P j) v).symm.trans hd⟩,
      fun ⟨i, j, hij, v, hv, hd⟩ ↦
        ⟨i, j, hij, φ v, ⟨v, hv, rfl⟩, (φ.crossDegree_map (P j) v).trans hd⟩⟩
  simp only [multipartiteMinDegree_def, hset]

end MinDegreeMap

section FiniteIso
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {G : SimpleGraph V} {H : SimpleGraph W}

private lemma isMultipartiteWith_of_iso {r : ℕ} (φ : G ≃g H) {P : Fin r → Finset V}
    (hG : G.IsMultipartiteWith P) :
    H.IsMultipartiteWith (fun i ↦ (P i).map φ.toEquiv.toEmbedding) := by
  refine ⟨fun _ _ hij ↦ Finset.disjoint_map _ |>.mpr (hG.1 hij), Finset.eq_univ_iff_forall.mpr
      fun w ↦ ?_, fun i _ hu' _ hv' hadj ↦ ?_⟩
  · rcases Finset.mem_biUnion.mp (hG.2.1.symm ▸ Finset.mem_univ (φ.symm w)) with ⟨i, _, hm⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_map.mpr ⟨φ.symm w, hm, φ.apply_symm_apply w⟩⟩
  · rcases Finset.mem_map.mp hu' with ⟨u, hu₀, rfl⟩
    rcases Finset.mem_map.mp hv' with ⟨v, hv₀, rfl⟩
    exact hG.2.2 i u hu₀ v hv₀ (φ.map_adj_iff.mp hadj)

/-- Graph isomorphisms transport `SimpleGraph.IsMultipartiteWith`. -/
theorem isMultipartiteWith_map {r : ℕ} (φ : G ≃g H) (P : Fin r → Finset V) :
    H.IsMultipartiteWith (fun i ↦ (P i).map φ.toEquiv.toEmbedding) ↔ G.IsMultipartiteWith P :=
  ⟨fun hH ↦ (funext fun i ↦ φ.map_symm_map (P i)) ▸ φ.symm.isMultipartiteWith_of_iso hH,
    φ.isMultipartiteWith_of_iso⟩

variable [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Graph isomorphisms transport `SimpleGraph.IsCliqueDivisibleMultipartite`. -/
theorem isCliqueDivisibleMultipartite_map {r : ℕ} (φ : G ≃g H) (P : Fin r → Finset V) :
    H.IsCliqueDivisibleMultipartite (fun i ↦ (P i).map φ.toEquiv.toEmbedding) ↔
      G.IsCliqueDivisibleMultipartite P := by
  rw [isCliqueDivisibleMultipartite_iff, isCliqueDivisibleMultipartite_iff,
    φ.isMultipartiteWith_map]
  refine and_congr_right fun _ ↦
    ⟨fun h i j k hij hik v hv ↦ by
      have heq := h i j k hij hik (φ v) (Finset.mem_map_of_mem _ hv)
      rwa [φ.crossDegree_map (P j) v, φ.crossDegree_map (P k) v] at heq,
    fun h i j k hij hik w hw ↦ by
      rcases Finset.mem_map.mp hw with ⟨v, hv, rfl⟩
      dsimp only [Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
      rw [φ.crossDegree_map (P j) v, φ.crossDegree_map (P k) v]; exact h i j k hij hik v hv⟩

private lemma hasCliqueDecomposition_of_iso (φ : G ≃g H) {r : ℕ}
    (hG : G.HasCliqueDecomposition r) : H.HasCliqueDecomposition r := by
  rcases hG with ⟨𝒯, h𝒯⟩
  let f : Finset V ↪ Finset W := ⟨Finset.map φ.toEquiv.toEmbedding, Finset.map_injective _⟩
  refine ⟨𝒯.map f, fun K' hK' ↦ ?_, fun e' he' ↦ ?_⟩
  · rcases Finset.mem_map.mp hK' with ⟨K, hK, rfl⟩; exact φ.mem_cliqueFinset_map_iff.mpr (h𝒯.1 K hK)
  · induction e' with | _ u' v' =>
    rcases h𝒯.2 s(φ.symm u', φ.symm v')
      (mem_edgeFinset.mpr (φ.symm.map_adj_iff.mpr (mem_edgeFinset.mp he'))) with
      ⟨K₀, ⟨hK₀, he₀⟩, huniq⟩
    refine ⟨f K₀, ⟨Finset.mem_map_of_mem f hK₀, fun w hw ↦ Finset.mem_map.mpr
        ⟨φ.symm w, he₀ _ (by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp),
          φ.apply_symm_apply w⟩⟩, fun K' ⟨hK', he'₀⟩ ↦ ?_⟩
    rcases Finset.mem_map.mp hK' with ⟨K, hK, rfl⟩; congr 1
    refine huniq K ⟨hK, fun x hx ↦ ?_⟩
    rcases Finset.mem_map.mp (he'₀ (φ x) (by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp))
      with ⟨a, ha, heq⟩
    exact (φ.injective (by simpa using heq) : a = x) ▸ ha

/-- Graph isomorphisms preserve `SimpleGraph.HasCliqueDecomposition`. -/
theorem hasCliqueDecomposition_iff_of_iso (φ : G ≃g H) (r : ℕ) :
    G.HasCliqueDecomposition r ↔ H.HasCliqueDecomposition r :=
  ⟨φ.hasCliqueDecomposition_of_iso, φ.symm.hasCliqueDecomposition_of_iso⟩

private lemma hasFractionalCliqueDecomposition_of_iso (φ : G ≃g H) {r : ℕ}
    (hG : G.HasFractionalCliqueDecomposition r) : H.HasFractionalCliqueDecomposition r := by
  rcases hG with ⟨w, hw⟩
  refine ⟨fun K' ↦ w (K'.map φ.symm.toEquiv.toEmbedding), fun _ ↦ hw.1 _,
    fun K' hnot ↦ hw.2.1 _ (φ.symm.mem_cliqueFinset_map_iff.not.mpr hnot), fun e' he' ↦ ?_⟩
  induction e' with | _ u' v' =>
  rw [← hw.2.2 s(φ.symm u', φ.symm v')
    (mem_edgeFinset.mpr (φ.symm.map_adj_iff.mpr (mem_edgeFinset.mp he')))]
  refine Finset.sum_bij (fun K' _ ↦ K'.map φ.symm.toEquiv.toEmbedding) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro K' hK'; rw [Finset.mem_filter] at hK' ⊢
    exact ⟨φ.symm.mem_cliqueFinset_map_iff.mpr hK'.1, fun x hx ↦ Finset.mem_map.mpr
      ⟨φ x, hK'.2 (φ x) (by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp),
        φ.symm_apply_apply x⟩⟩
  · exact fun _ _ _ _ heq ↦ Finset.map_injective φ.symm.toEquiv.toEmbedding heq
  · intro K hK; rw [Finset.mem_filter] at hK
    exact ⟨K.map φ.toEquiv.toEmbedding, Finset.mem_filter.mpr
      ⟨φ.mem_cliqueFinset_map_iff.mpr hK.1, fun w' hw' ↦ Finset.mem_map.mpr
        ⟨φ.symm w', hK.2 _ (by rcases Sym2.mem_iff.mp hw' with rfl | rfl <;> simp),
          φ.apply_symm_apply w'⟩⟩, φ.map_symm_map K⟩

/-- Graph isomorphisms preserve `SimpleGraph.HasFractionalCliqueDecomposition`. -/
theorem hasFractionalCliqueDecomposition_iff_of_iso (φ : G ≃g H) (r : ℕ) :
    G.HasFractionalCliqueDecomposition r ↔ H.HasFractionalCliqueDecomposition r :=
  ⟨φ.hasFractionalCliqueDecomposition_of_iso, φ.symm.hasFractionalCliqueDecomposition_of_iso⟩

end FiniteIso

end Iso

/-! ### Section 2: Complete Equipartite Graphs, Parity-Twisted Blow-Up, and Threshold `δ*_{K_r}` -/

section EquipartiteAndThreshold

/-- `completeEquipartiteGraph r n` is multipartite with the canonical parts
`multipartitePart r n`. -/
lemma isMultipartiteWith_completeEquipartiteGraph (r n : ℕ) :
    (completeEquipartiteGraph r n).IsMultipartiteWith (multipartitePart r n) :=
  isMultipartiteWith_of_not_adj_fst_eq fun _ _ heq hadj ↦ (completeEquipartiteGraph_adj.mp hadj) heq

/-- Every vertex in part `i` of `completeEquipartiteGraph r n` has cross-degree `n` into every
other part `j ≠ i`. -/
lemma crossDegree_completeEquipartiteGraph {r n : ℕ} {i j : Fin r} (hij : i ≠ j) (u : Fin n) :
    (completeEquipartiteGraph r n).crossDegree (multipartitePart r n j) (i, u) = n := by
  have heq : (completeEquipartiteGraph r n).crossNeighbors (multipartitePart r n j) (i, u) =
      multipartitePart r n j := by
    ext ⟨k, w⟩; simp only [mem_crossNeighbors_iff, mem_multipartitePart_iff,
      completeEquipartiteGraph_adj, ne_eq, and_iff_left_iff_imp]; exact fun hk ↦ hk ▸ hij
  exact (congrArg Finset.card heq).trans (card_multipartitePart r n j)

/-- `completeEquipartiteGraph r n` is `K_r`-divisible with respect to `multipartitePart r n`. -/
lemma isCliqueDivisibleMultipartite_completeEquipartiteGraph (r n : ℕ) :
    (completeEquipartiteGraph r n).IsCliqueDivisibleMultipartite (multipartitePart r n) := by
  refine ⟨isMultipartiteWith_completeEquipartiteGraph r n, fun i j k hij hik ⟨i', u⟩ hv ↦ ?_⟩
  obtain rfl : i' = i := mem_multipartitePart_iff.mp hv
  rw [crossDegree_completeEquipartiteGraph hij, crossDegree_completeEquipartiteGraph hik]

/-- A balanced `r`-partite graph on `Fin r × Fin n` (`2 ≤ r`) with partite minimum degree at least
`n` must equal `completeEquipartiteGraph r n`. -/
lemma eq_completeEquipartiteGraph_of_le_multipartiteMinDegree {r n : ℕ} (hr : 2 ≤ r)
    {G : SimpleGraph (Fin r × Fin n)} [DecidableRel G.Adj]
    (hG : G.IsMultipartiteWith (multipartitePart r n))
    (hmin : n ≤ G.multipartiteMinDegree (multipartitePart r n)) :
    G = completeEquipartiteGraph r n := by
  have hall := (le_multipartiteMinDegree_iff_of_card_eq hr G (card_multipartitePart r n) le_rfl).mp
    hmin
  ext u v; simp only [completeEquipartiteGraph_adj]
  refine ⟨fun hadj heq ↦ hG.2.2 u.1 u (mem_multipartitePart_iff.mpr rfl) v
      (mem_multipartitePart_iff.mpr heq.symm) hadj, fun hne ↦ ?_⟩
  have heq := Finset.eq_of_subset_of_card_le
    (Finset.filter_subset (G.Adj u) (multipartitePart r n v.1))
    (by rw [card_multipartitePart]; exact hall u.1 v.1 hne u (mem_multipartitePart_iff.mpr rfl))
  exact (G.mem_crossNeighbors_iff _ u v |>.mp (heq.symm ▸ mem_multipartitePart_iff.mpr rfl)).2

/-- For every `2 ≤ r` and `n : ℕ`, `completeEquipartiteGraph r n` admits a uniform fractional
`K_r`-decomposition assigning weight `n ^ (-(r - 2))` to every `r`-clique. -/
theorem hasFractionalCliqueDecomposition_completeEquipartiteGraph {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    (completeEquipartiteGraph r n).HasFractionalCliqueDecomposition r := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ ↦ 0, fun _ ↦ le_rfl, fun _ _ ↦ rfl, fun e _ ↦ by
      induction e with | _ p _ => exact Fin.elim0 p.2⟩
  · let G := completeEquipartiteGraph r n
    let tc : (Fin r → Fin n) → Finset (Fin r × Fin n) :=
      fun f ↦ Finset.univ.image (fun k ↦ (k, f k))
    have hmem_tc : ∀ (f : Fin r → Fin n) (x : Fin r × Fin n), x ∈ tc f ↔ f x.1 = x.2 :=
      fun f ⟨k, u⟩ ↦ by simp [tc]
    have htc_cl : ∀ f : Fin r → Fin n, tc f ∈ G.cliqueFinset r := fun f ↦ mem_cliqueFinset_iff.mpr
      ⟨fun x hx y hy hne ↦ completeEquipartiteGraph_adj.mpr fun hfst ↦ hne (Prod.ext hfst
          (((hmem_tc f x).mp hx).symm.trans ((congrArg f hfst).trans ((hmem_tc f y).mp hy)))),
        by rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
          Finset.card_univ, Fintype.card_fin]⟩
    have hGmp := isMultipartiteWith_completeEquipartiteGraph r n
    refine ⟨fun K ↦ if K ∈ G.cliqueFinset r then ((n : ℝ) ^ (r - 2))⁻¹ else 0,
      fun _ ↦ by dsimp; split_ifs <;> positivity,
      fun K hnot ↦ ite_eq_right_iff.mpr fun hK ↦ (hnot hK).elim, fun e he ↦ ?_⟩
    induction e with | _ p q =>
    have hpq : p.1 ≠ q.1 := completeEquipartiteGraph_adj.mp (mem_edgeFinset.mp he)
    let A : Finset (Fin r → Fin n) := Finset.univ.filter (fun f ↦ f p.1 = p.2 ∧ f q.1 = q.2)
    have hcard_cl : ((G.cliqueFinset r).filter (fun K ↦ ∀ v ∈ s(p, q), v ∈ K)).card = A.card := by
      refine (Finset.card_bij (fun f _ ↦ tc f) (fun f hf ↦ Finset.mem_filter.mpr
          ⟨htc_cl f, fun v hv ↦ (Sym2.mem_iff.mp hv).elim (fun h ↦ h ▸
            (hmem_tc f p).mpr (Finset.mem_filter.mp hf).2.1)
            (fun h ↦ h ▸ (hmem_tc f q).mpr (Finset.mem_filter.mp hf).2.2)⟩)
        (fun f₁ _ f₂ _ h ↦ funext fun k ↦
          ((hmem_tc f₂ (k, f₁ k)).mp (h ▸ (hmem_tc f₁ (k, f₁ k)).mpr rfl)).symm)
        (fun K hK ↦ ?_)).symm
      rcases Finset.mem_filter.mp hK with ⟨hcl, hpqK⟩
      have hex : ∀ k : Fin r, ∃ u : Fin n, (k, u) ∈ K := fun k ↦ by
        rcases Finset.card_eq_one.mp (hGmp.card_inter_part_eq_one hcl k) with ⟨w, hw⟩
        have hw' := Finset.mem_inter.mp (hw ▸ Finset.mem_singleton_self w)
        exact ⟨w.2, (Prod.ext (mem_multipartitePart_iff.mp hw'.2) rfl : w = (k, w.2)) ▸ hw'.1⟩
      let f : Fin r → Fin n := fun k ↦ (hex k).choose
      have hfu : ∀ (k : Fin r) (u : Fin n), (k, u) ∈ K → f k = u := fun k u hu ↦ by_contra fun hne ↦
        (completeEquipartiteGraph_adj.mp ((mem_cliqueFinset_iff.mp hcl).isClique
            (hex k).choose_spec hu
          (fun h ↦ hne (Prod.mk.inj h).2))) rfl
      refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f,
        hfu p.1 p.2 (hpqK p (Sym2.mem_mk_left _ _)),
        hfu q.1 q.2 (hpqK q (Sym2.mem_mk_right _ _))⟩,
        Finset.ext fun ⟨k, u⟩ ↦ by
          rw [hmem_tc]; dsimp only; exact ⟨fun h ↦ h ▸ (hex k).choose_spec, hfu k u⟩⟩
    let S : Finset (Fin r) := (Finset.univ.erase p.1).erase q.1
    have hAcard : A.card = n ^ (r - 2) := by
      have hScard : S.card = r - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q.1⟩),
          Finset.card_erase_of_mem (Finset.mem_univ p.1), Finset.card_univ, Fintype.card_fin]; omega
      have hbij : A.card = Fintype.card (S → Fin n) := by
        rw [← Finset.card_univ]
        refine (Finset.card_bij
          (fun (g : S → Fin n) _ (k : Fin r) ↦ if hk1 : k = p.1 then p.2 else if hk2 : k = q.1 then
            q.2 else g ⟨k, Finset.mem_erase.mpr ⟨hk2, Finset.mem_erase.mpr ⟨hk1, mem_univ k⟩⟩⟩)
          (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by simp [hpq.symm]⟩)
          (fun _ _ _ _ h ↦ funext fun ⟨k, hk⟩ ↦ by
            have hk2 : k ≠ q.1 := (Finset.mem_erase.mp hk).1
            have hk1 : k ≠ p.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simpa [hk1, hk2] using congrFun h k)
          (fun f hf ↦ ⟨fun k ↦ f k.val, Finset.mem_univ _, funext fun k ↦ by
            rcases (Finset.mem_filter.mp hf).2 with ⟨hp, hq⟩; split_ifs <;> simp_all⟩)).symm
      rw [hbij, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hScard]
    rw [Finset.sum_congr rfl fun K hK ↦
        ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_filter.mp hK).1).elim,
      Finset.sum_const, nsmul_eq_mul, hcard_cl, hAcard, Nat.cast_pow]
    exact mul_inv_cancel₀ (pow_pos (by exact_mod_cast hn : (0 : ℝ) < n) (r - 2)).ne'

/-- The balanced `r`-partite parity-twisted blow-up on `Fin r × Fin (2 * m)`, joining half-parts
in parallel across all part pairs except the crossed pair `{0, 1}`. -/
def parityTwistedBlowup (r m : ℕ) : SimpleGraph (Fin r × Fin (2 * m)) where
  Adj u v := u.1 ≠ v.1 ∧
    if (u.1.val = 0 ∧ v.1.val = 1) ∨ (u.1.val = 1 ∧ v.1.val = 0) then (u.2.val < m ↔ m ≤ v.2.val)
    else (u.2.val < m ↔ v.2.val < m)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    split_ifs at h ⊢ <;> [omega; tauto; tauto; exact h.symm]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional equality unfolding `parityTwistedBlowup r m`. -/
lemma parityTwistedBlowup_def (r m : ℕ) :
    parityTwistedBlowup r m =
      { Adj := fun u v ↦ u.1 ≠ v.1 ∧
          if (u.1.val = 0 ∧ v.1.val = 1) ∨ (u.1.val = 1 ∧ v.1.val = 0) then (u.2.val < m ↔
              m ≤ v.2.val)
          else (u.2.val < m ↔ v.2.val < m)
        symm := (parityTwistedBlowup r m).symm, loopless := (parityTwistedBlowup r m).loopless } :=
  rfl

/-- Adjacency characterization for `parityTwistedBlowup r m`. -/
@[simp, grind =] lemma parityTwistedBlowup_adj {r m : ℕ} {u v : Fin r × Fin (2 * m)} :
    (parityTwistedBlowup r m).Adj u v ↔
      u.1 ≠ v.1 ∧
        if (u.1.val = 0 ∧ v.1.val = 1) ∨ (u.1.val = 1 ∧ v.1.val = 0) then (u.2.val < m ↔
            m ≤ v.2.val)
        else (u.2.val < m ↔ v.2.val < m) := Iff.rfl

/-- Decidable adjacency on `SimpleGraph.parityTwistedBlowup`. -/
instance instDecidableRelParityTwistedBlowupAdj (r m : ℕ) :
    DecidableRel (parityTwistedBlowup r m).Adj :=
  fun _ _ ↦ decidable_of_iff' _ parityTwistedBlowup_adj

/-- Every vertex in part `i` of `parityTwistedBlowup r m` has cross-degree `m` into every other
part `j ≠ i`. -/
lemma crossDegree_parityTwistedBlowup {r m : ℕ} {i j : Fin r} (hij : i ≠ j) (u : Fin (2 * m)) :
    (parityTwistedBlowup r m).crossDegree (multipartitePart r (2 * m) j) (i, u) = m := by
  have hlow : (Finset.univ.filter (fun w : Fin (2 * m) ↦ w.val < m)).card = m :=
    (Finset.card_bij (fun (w : Fin (2 * m)) hw ↦ (⟨w.val, (Finset.mem_filter.mp hw).2⟩ : Fin m))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
      fun (k : Fin m) _ ↦ ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩,
          rfl⟩
    ).trans (Finset.card_fin m)
  have hhigh : (Finset.univ.filter (fun w : Fin (2 * m) ↦ m ≤ w.val)).card = m := by
    have hc : Finset.univ.filter (fun w : Fin (2 * m) ↦ m ≤ w.val) =
        (Finset.univ.filter (fun w : Fin (2 * m) ↦ w.val < m))ᶜ := by ext; simp
    rw [hc, Finset.card_compl, hlow, Fintype.card_fin]; omega
  let c : Prop := (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0)
  have hfilt : (parityTwistedBlowup r m).crossNeighbors (multipartitePart r (2 * m) j) (i, u) =
      (multipartitePart r (2 * m) j).filter (fun v ↦
        if c then (u.val < m ↔ m ≤ v.2.val) else (u.val < m ↔ v.2.val < m)) := by
    ext ⟨k, w⟩; simp only [mem_crossNeighbors_iff, Finset.mem_filter, mem_multipartitePart_iff]
    exact ⟨fun ⟨hk, ha⟩ ↦ ⟨hk, by subst hk; exact ha.2⟩,
      fun ⟨hk, hp⟩ ↦ ⟨hk, by subst hk; exact ⟨hij, hp⟩⟩⟩
  refine (congrArg Finset.card hfilt).trans ?_
  rw [multipartitePart_def, Finset.filter_image,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
  by_cases hc : c <;> by_cases hum : u.val < m <;> simp [hc, hum, not_le, not_lt, hlow, hhigh]

/-- For all `r, m : ℕ`, `parityTwistedBlowup r m` is `K_r`-divisible on `multipartitePart`. -/
theorem isCliqueDivisibleMultipartite_parityTwistedBlowup (r m : ℕ) :
    (parityTwistedBlowup r m).IsCliqueDivisibleMultipartite (multipartitePart r (2 * m)) := by
  refine ⟨isMultipartiteWith_of_not_adj_fst_eq fun _ _ heq hadj ↦ hadj.1 heq,
    fun i j k hij hik ⟨i', u⟩ hv ↦ ?_⟩
  obtain rfl : i' = i := mem_multipartitePart_iff.mp hv
  rw [crossDegree_parityTwistedBlowup hij, crossDegree_parityTwistedBlowup hik]

/-- For `2 ≤ r`, `parityTwistedBlowup r m` has partite minimum degree `m`. -/
theorem multipartiteMinDegree_parityTwistedBlowup {r : ℕ} (hr : 2 ≤ r) (m : ℕ) :
    (parityTwistedBlowup r m).multipartiteMinDegree (multipartitePart r (2 * m)) = m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.eq_zero_of_le_zero (multipartiteMinDegree_le_of_card_eq _ (card_multipartitePart r 0))
  · apply le_antisymm
    · have hij : (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      have hd : m ∈ (parityTwistedBlowup r m).multipartiteCrossDegreeSet
          (multipartitePart r (2 * m)) := (mem_multipartiteCrossDegreeSet_iff _ _ m).mpr
        ⟨⟨0, by omega⟩, ⟨1, by omega⟩, hij, (⟨0, by omega⟩, ⟨0, by omega⟩),
          mem_multipartitePart_iff.mpr rfl, crossDegree_parityTwistedBlowup hij ⟨0, by omega⟩⟩
      have hcs : ((parityTwistedBlowup r m).multipartiteCrossDegreeSet
          (multipartitePart r (2 * m))).Nonempty := ⟨m, hd⟩
      simp only [multipartiteMinDegree_def, hcs, dite_true]; exact Finset.min'_le _ m hd
    · rw [le_multipartiteMinDegree_iff_of_card_eq hr _ (card_multipartitePart r (2 * m)) (by omega)]
      intro i j hij ⟨i', u⟩ hv; obtain rfl : i' = i := mem_multipartitePart_iff.mp hv
      rw [crossDegree_parityTwistedBlowup hij]

/-- For `3 ≤ r`, `parityTwistedBlowup r m` is `K_r`-free. -/
theorem cliqueFree_parityTwistedBlowup {r : ℕ} (hr : 3 ≤ r) (m : ℕ) :
    (parityTwistedBlowup r m).CliqueFree r := by
  intro K hK
  have pick : ∀ (k : ℕ) (hk : k < r), ∃ x ∈ K, x.1.val = k := fun k hk ↦ by
    rcases Finset.card_eq_one.mp ((isCliqueDivisibleMultipartite_parityTwistedBlowup r m).1
      |>.card_inter_part_eq_one (mem_cliqueFinset_iff.mpr hK) ⟨k, hk⟩) with ⟨x, hx⟩
    have hx' := Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)
    exact ⟨x, hx'.1, congrArg Fin.val (mem_multipartitePart_iff.mp hx'.2)⟩
  obtain ⟨x₀, hx₀, hf₀⟩ := pick 0 (by omega); obtain ⟨x₁, hx₁, hf₁⟩ := pick 1 (by omega)
  obtain ⟨x₂, hx₂, hf₂⟩ := pick 2 (by omega)
  have adj {u v : Fin r × Fin (2 * m)} (hu : u ∈ K) (hv : v ∈ K) (h : u.1.val ≠ v.1.val) :=
    (hK.isClique hu hv fun e ↦ h (congrArg (·.1.val) e)).2
  have ha01 := adj hx₀ hx₁ (by omega); have ha02 := adj hx₀ hx₂ (by omega)
  have ha12 := adj hx₁ hx₂ (by omega)
  simp only [hf₀, hf₁, hf₂] at ha01 ha02 ha12; norm_num at ha01 ha02 ha12; omega

/-- For `3 ≤ r` and `1 ≤ m`, `parityTwistedBlowup r m` admits no fractional `K_r`-decomposition. -/
theorem not_hasFractionalCliqueDecomposition_parityTwistedBlowup {r m : ℕ} (hr : 3 ≤ r)
    (hm : 1 ≤ m) : ¬ (parityTwistedBlowup r m).HasFractionalCliqueDecomposition r := by
  rintro ⟨w, hw⟩
  have he : s((⟨0, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨m, by omega⟩)) ∈
      (parityTwistedBlowup r m).edgeFinset := by
    rw [mem_edgeFinset, mem_edgeSet]
    refine ⟨by simp [Fin.ext_iff], ?_⟩
    simp only [and_self, true_or, ↓reduceIte, le_refl, iff_true]; omega
  have hsum := hw.2.2 _ he; rw [(cliqueFree_parityTwistedBlowup hr m).cliqueFinset] at hsum
  simp at hsum

/-- Lower-bound comparison `c * (2 * m) ≤ multipartiteMinDegree (parityTwistedBlowup r m)` for
`c ≤ 1 / 2`. -/
lemma mul_le_multipartiteMinDegree_parityTwistedBlowup {r : ℕ} (hr : 2 ≤ r) {c : ℝ}
    (hc : c ≤ 1 / 2) (m : ℕ) :
    c * ((2 * m : ℕ) : ℝ) ≤
      ((parityTwistedBlowup r m).multipartiteMinDegree (multipartitePart r (2 * m)) : ℝ) := by
  rw [multipartiteMinDegree_parityTwistedBlowup hr]; push_cast
  have hcm := mul_le_mul_of_nonneg_right hc
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg m))
  linarith

/-- Predicate that `c ≥ 0` is an asymptotic fractional balanced `r`-partite `K_r`-decomposition
bound on `Fin r × Fin n`. -/
def IsAsymptoticFractionalCliqueDecompBound (r : ℕ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ∀ (G : SimpleGraph (Fin r × Fin n)) [DecidableRel G.Adj],
      G.IsCliqueDivisibleMultipartite (multipartitePart r n) →
      c * (n : ℝ) ≤ (G.multipartiteMinDegree (multipartitePart r n) : ℝ) →
      G.HasFractionalCliqueDecomposition r

/-- Equivalence characterization of `IsAsymptoticFractionalCliqueDecompBound r c`. -/
@[simp, grind =] lemma isAsymptoticFractionalCliqueDecompBound_iff {r : ℕ} {c : ℝ} :
    IsAsymptoticFractionalCliqueDecompBound r c ↔
      0 ≤ c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ∀ (G : SimpleGraph (Fin r × Fin n)) [DecidableRel G.Adj],
          G.IsCliqueDivisibleMultipartite (multipartitePart r n) →
          c * (n : ℝ) ≤ (G.multipartiteMinDegree (multipartitePart r n) : ℝ) →
          G.HasFractionalCliqueDecomposition r := Iff.rfl

/-- For every `2 ≤ r`, `c = 1` is an asymptotic fractional `K_r`-decomposition bound. -/
theorem isAsymptoticFractionalCliqueDecompBound_one {r : ℕ} (hr : 2 ≤ r) :
    IsAsymptoticFractionalCliqueDecompBound r 1 := by
  refine ⟨by norm_num, 0, fun n _ G _ hdiv hmin ↦ ?_⟩
  have hGeq := eq_completeEquipartiteGraph_of_le_multipartiteMinDegree hr hdiv.1
    (by rw [one_mul] at hmin; exact Nat.cast_le.mp hmin)
  let φ : G ≃g completeEquipartiteGraph r n := { Equiv.refl _ with map_rel_iff' := by simp [hGeq] }
  exact (φ.hasFractionalCliqueDecomposition_iff_of_iso r).mpr
    (hasFractionalCliqueDecomposition_completeEquipartiteGraph hr n)

/-- For `3 ≤ r`, every asymptotic fractional `K_r`-decomposition bound satisfies `1 / 2 < c`. -/
theorem half_lt_of_isAsymptoticFractionalCliqueDecompBound {r : ℕ} (hr : 3 ≤ r) {c : ℝ}
    (hc : IsAsymptoticFractionalCliqueDecompBound r c) : (1 / 2 : ℝ) < c := by
  rcases hc with ⟨_, N₀, hN₀⟩; by_contra hle; push Not at hle
  exact not_hasFractionalCliqueDecomposition_parityTwistedBlowup hr (le_max_right N₀ 1)
    (hN₀ (2 * max N₀ 1) (le_trans (le_max_left N₀ 1) (by omega)) (parityTwistedBlowup r (max N₀ 1))
      (isCliqueDivisibleMultipartite_parityTwistedBlowup r (max N₀ 1))
      (mul_le_multipartiteMinDegree_parityTwistedBlowup (by omega) hle (max N₀ 1)))

/-- Asymptotic fractional balanced `r`-partite `K_r`-decomposition threshold `δ*_{K_r}`. -/
noncomputable def fractionalCliqueDecompThreshold (r : ℕ) : ℝ :=
  sInf {c : ℝ | IsAsymptoticFractionalCliqueDecompBound r c}

/-- Definitional equality unfolding `fractionalCliqueDecompThreshold r`. -/
lemma fractionalCliqueDecompThreshold_def (r : ℕ) :
    fractionalCliqueDecompThreshold r =
      sInf {c : ℝ | IsAsymptoticFractionalCliqueDecompBound r c} := rfl

/-- Any asymptotic fractional `K_r`-decomposition bound `c` is an upper bound for
`fractionalCliqueDecompThreshold r`. -/
lemma fractionalCliqueDecompThreshold_le_of_bound {r : ℕ} {c : ℝ}
    (hc : IsAsymptoticFractionalCliqueDecompBound r c) : fractionalCliqueDecompThreshold r ≤ c :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ hc

/-- Lower bound `1 / 2 ≤ δ*_{K_r}` for all `3 ≤ r`. -/
theorem half_le_fractionalCliqueDecompThreshold {r : ℕ} (hr : 3 ≤ r) :
    (1 / 2 : ℝ) ≤ fractionalCliqueDecompThreshold r :=
  le_csInf ⟨1, isAsymptoticFractionalCliqueDecompBound_one (by omega)⟩
    fun _ hc ↦ (half_lt_of_isAsymptoticFractionalCliqueDecompBound hr hc).le

/-- Upper bound `δ*_{K_r} ≤ 1` for all `2 ≤ r`. -/
theorem fractionalCliqueDecompThreshold_le_one {r : ℕ} (hr : 2 ≤ r) :
    fractionalCliqueDecompThreshold r ≤ 1 :=
  fractionalCliqueDecompThreshold_le_of_bound (isAsymptoticFractionalCliqueDecompBound_one hr)

end EquipartiteAndThreshold

end SimpleGraph
