module

public import PaperLib.Combinatorics.LatinSquare.TriangleDecomposition
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Graph Collections, Pattern Embeddings, and Pattern Paths

This module develops infrastructure for indexed collections of simple graphs
`G : ι → SimpleGraph V` on a common vertex set `V` and edge-colored patterns embedded into `G`.
It builds on `SimpleGraph.crossNeighbors` and `SimpleGraph.crossDegree` from
`PaperLib.Combinatorics.LatinSquare.TriangleDecomposition` together with Mathlib's
`SimpleGraph.minDegree` and `SimpleGraph.Walk`.

## Main declarations

- `SimpleGraph.collectionMinDegree`: minimum of `(G i).minDegree` over all colors `i : ι` (`0` if
  `ι` is empty), with `collectionMinDegree_def`, `le_collectionMinDegree_iff`,
  `le_collectionMinDegree_real_iff`, `collectionMinDegree_le_degree`,
  `degree_eq_crossDegree_add_crossDegree_compl`, and
  `collectionMinDegree_le_crossDegree_add_card_compl`.
- `SimpleGraph.IsPatternEmbedding`: injective embedding of a pattern graph `J` with edge-coloring
  `χ : J.edgeSet → ι` into a graph collection `G : ι → SimpleGraph V`, with
  `isPatternEmbedding_def`, `isPatternEmbedding_iff`, `IsPatternEmbedding.adj`,
  `IsPatternEmbedding.mono`, and `IsPatternEmbedding.comp`.
- `SimpleGraph.IsPatternPath`: injective path of length `s` following prescribed colors
  `χ : Fin s → ι`, with `isPatternPath_def`, `isPatternPath_iff`, vertex set
  `SimpleGraph.patternPathVerts`, internal vertices `SimpleGraph.patternPathInternals`, reversal
  `SimpleGraph.patternPathReverse` (`patternPathReverse_def`, `patternPathReverse_apply`,
  `IsPatternPath.reverse`), concatenation `SimpleGraph.patternPathAppend` (`patternPathAppend_def`,
  `patternPathAppend_apply`, `IsPatternPath.append`), cherry builder
  `SimpleGraph.IsPatternPath.cherry`, and walk bridge `SimpleGraph.IsPatternPath.toWalk` on
  `⨆ i, G i`.
- Concrete examples on `Fin 3`: `SimpleGraph.completeFinThreeCollection`,
  `SimpleGraph.emptyFinThreeCollection`, `SimpleGraph.isPatternEmbedding_top_fin_three`,
  `SimpleGraph.not_isPatternEmbedding_bot_fin_three`, `SimpleGraph.isPatternPath_top_fin_three`,
  and `SimpleGraph.not_isPatternPath_repeated_fin_three`.

## References

* Candida Bowtell, Patrick Morris, Yanitsa Pehova, Katherine Staden, *Universality for
  transversal Hamilton cycles*, arXiv:2310.04138 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### Collection Minimum Degree -/

section CollectionMinDegree

variable {ι V : Type*} [Fintype ι] [Fintype V]

/-- The minimum degree of a finite collection of simple graphs `G : ι → SimpleGraph V`,
defined as the minimum of `(G i).minDegree` over `i : ι` (and `0` when `ι` is empty). -/
def collectionMinDegree (G : ι → SimpleGraph V) [∀ i, DecidableRel (G i).Adj] : ℕ :=
  if h : (Finset.univ : Finset ι).Nonempty then
    Finset.univ.inf' h (fun i ↦ (G i).minDegree)
  else 0

/-- Definitional unfolding of `SimpleGraph.collectionMinDegree`. -/
lemma collectionMinDegree_def (G : ι → SimpleGraph V) [∀ i, DecidableRel (G i).Adj] :
    collectionMinDegree G =
      if h : (Finset.univ : Finset ι).Nonempty then
        Finset.univ.inf' h (fun i ↦ (G i).minDegree)
      else 0 := by rfl

/-- For a nonempty index type `ι`, `k ≤ collectionMinDegree G` holds if and only if
`k ≤ (G i).minDegree` for every color `i : ι`. -/
lemma le_collectionMinDegree_iff [Nonempty ι] (G : ι → SimpleGraph V)
    [∀ i, DecidableRel (G i).Adj] {k : ℕ} :
    k ≤ collectionMinDegree G ↔ ∀ i : ι, k ≤ (G i).minDegree := by
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  simp only [collectionMinDegree_def, hne, dite_true, Finset.le_inf'_iff, Finset.mem_univ,
    forall_const]

/-- For a nonempty index type `ι` and a real threshold `c : ℝ`, `c ≤ collectionMinDegree G` holds
if and only if `c ≤ (G i).minDegree` for every color `i : ι`. -/
lemma le_collectionMinDegree_real_iff [Nonempty ι] (G : ι → SimpleGraph V)
    [∀ i, DecidableRel (G i).Adj] {c : ℝ} :
    c ≤ (collectionMinDegree G : ℝ) ↔ ∀ i : ι, c ≤ ((G i).minDegree : ℝ) := by
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  constructor
  · intro hc i
    have hi : collectionMinDegree G ≤ (G i).minDegree :=
      (le_collectionMinDegree_iff G).mp le_rfl i
    exact hc.trans (Nat.cast_le.mpr hi)
  · intro h
    rcases Finset.exists_mem_eq_inf' hne (fun j ↦ (G j).minDegree) with ⟨i, -, hi⟩
    simp only [collectionMinDegree_def, hne, dite_true, hi]
    exact h i

/-- For every color `i : ι` and vertex `v : V`, `collectionMinDegree G ≤ (G i).degree v`. -/
lemma collectionMinDegree_le_degree (G : ι → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (i : ι) (v : V) :
    collectionMinDegree G ≤ (G i).degree v := by
  have : Nonempty ι := ⟨i⟩
  exact ((le_collectionMinDegree_iff G).mp le_rfl i).trans ((G i).minDegree_le_degree v)

/-- In any finite simple graph `H`, the degree of `v` decomposes across a vertex subset `W` and
its complement `Wᶜ` via `SimpleGraph.crossDegree`. -/
lemma degree_eq_crossDegree_add_crossDegree_compl [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (W : Finset V) (v : V) :
    H.degree v = H.crossDegree W v + H.crossDegree Wᶜ v := by
  have hpart : H.neighborFinset v = H.crossNeighbors W v ∪ H.crossNeighbors Wᶜ v := by
    ext u
    simp only [mem_neighborFinset, mem_crossNeighbors_iff, Finset.mem_union, Finset.mem_compl]
    tauto
  have hdisj : Disjoint (H.crossNeighbors W v) (H.crossNeighbors Wᶜ v) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact (Finset.mem_compl.mp ((H.mem_crossNeighbors_iff Wᶜ v u).mp hu2).1)
      ((H.mem_crossNeighbors_iff W v u).mp hu1).1
  rw [← card_neighborFinset_eq_degree, hpart, Finset.card_union_of_disjoint hdisj,
    ← crossDegree_def, ← crossDegree_def]

/-- Lower bound on relative degree `SimpleGraph.crossDegree` into `W` from `collectionMinDegree`:
`collectionMinDegree G ≤ (G i).crossDegree W v + Wᶜ.card`. -/
lemma collectionMinDegree_le_crossDegree_add_card_compl [DecidableEq V]
    (G : ι → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (W : Finset V) (i : ι) (v : V) :
    collectionMinDegree G ≤ (G i).crossDegree W v + Wᶜ.card := by
  calc
    collectionMinDegree G ≤ (G i).degree v := collectionMinDegree_le_degree G i v
    _ = (G i).crossDegree W v + (G i).crossDegree Wᶜ v :=
      degree_eq_crossDegree_add_crossDegree_compl (G i) W v
    _ ≤ (G i).crossDegree W v + Wᶜ.card :=
      Nat.add_le_add_left ((G i).crossDegree_le_card Wᶜ v) _

end CollectionMinDegree

/-! ### Pattern Embeddings -/

section PatternEmbedding

variable {V W U ι : Type*}

/-- An injective map `f : W ↪ V` is a pattern embedding of the edge-colored graph `(J, χ)` into
the graph collection `G : ι → SimpleGraph V` if every edge `u ~ v` of `J` maps to an edge in
`G (χ ⟨s(u, v), h⟩)`. -/
def IsPatternEmbedding (G : ι → SimpleGraph V) (J : SimpleGraph W) (χ : J.edgeSet → ι)
    (f : W ↪ V) : Prop :=
  ∀ ⦃u v : W⦄ (h : J.Adj u v), (G (χ ⟨s(u, v), h⟩)).Adj (f u) (f v)

/-- Definitional unfolding of `SimpleGraph.IsPatternEmbedding`. -/
lemma isPatternEmbedding_def (G : ι → SimpleGraph V) (J : SimpleGraph W) (χ : J.edgeSet → ι)
    (f : W ↪ V) :
    IsPatternEmbedding G J χ f ↔
      ∀ ⦃u v : W⦄ (h : J.Adj u v), (G (χ ⟨s(u, v), h⟩)).Adj (f u) (f v) := Iff.rfl

/-- Characterization of `SimpleGraph.IsPatternEmbedding`. -/
lemma isPatternEmbedding_iff (G : ι → SimpleGraph V) (J : SimpleGraph W) (χ : J.edgeSet → ι)
    (f : W ↪ V) :
    IsPatternEmbedding G J χ f ↔
      ∀ ⦃u v : W⦄ (h : J.Adj u v), (G (χ ⟨s(u, v), h⟩)).Adj (f u) (f v) := Iff.rfl

/-- Extract the colored adjacency witness along a pattern embedding. -/
lemma IsPatternEmbedding.adj {G : ι → SimpleGraph V} {J : SimpleGraph W} {χ : J.edgeSet → ι}
    {f : W ↪ V} (hf : IsPatternEmbedding G J χ f) {u v : W} (h : J.Adj u v) :
    (G (χ ⟨s(u, v), h⟩)).Adj (f u) (f v) :=
  hf h

/-- Pattern embeddings are monotone under pointwise inclusion of graph collections. -/
lemma IsPatternEmbedding.mono {G H : ι → SimpleGraph V} {J : SimpleGraph W} {χ : J.edgeSet → ι}
    {f : W ↪ V} (hf : IsPatternEmbedding G J χ f) (hle : ∀ i, G i ≤ H i) :
    IsPatternEmbedding H J χ f :=
  fun _ _ h ↦ hle _ (hf h)

/-- Composing a pattern embedding with a homomorphism-embedding of a smaller pattern graph produces
a pattern embedding of the smaller pattern. -/
lemma IsPatternEmbedding.comp {G : ι → SimpleGraph V} {J : SimpleGraph W} {K : SimpleGraph U}
    {χ : J.edgeSet → ι} {f : W ↪ V} {g : U ↪ W}
    (hf : IsPatternEmbedding G J χ f)
    (hg : ∀ ⦃u v : U⦄, K.Adj u v → J.Adj (g u) (g v)) :
    IsPatternEmbedding G K (fun e ↦ χ ⟨Sym2.map g e.val, by
      rcases e with ⟨⟨u, v⟩, h⟩
      exact hg h⟩) (g.trans f) := by
  intro u v h
  exact hf (hg h)

end PatternEmbedding

/-! ### Pattern Paths -/

section PatternPath

variable {V ι : Type*}

/-- A sequence of `s + 1` vertices `p : Fin (s + 1) → V` is a pattern path in `G` with edge-color
sequence `χ : Fin s → ι` if `p` is injective and each step `(p i, p (i + 1))` lies in `G (χ i)`. -/
def IsPatternPath {s : ℕ} (G : ι → SimpleGraph V) (χ : Fin s → ι) (p : Fin (s + 1) → V) : Prop :=
  Function.Injective p ∧ ∀ i : Fin s, (G (χ i)).Adj (p i.castSucc) (p i.succ)

/-- Definitional unfolding of `SimpleGraph.IsPatternPath`. -/
lemma isPatternPath_def {s : ℕ} (G : ι → SimpleGraph V) (χ : Fin s → ι) (p : Fin (s + 1) → V) :
    IsPatternPath G χ p ↔
      Function.Injective p ∧ ∀ i : Fin s, (G (χ i)).Adj (p i.castSucc) (p i.succ) := Iff.rfl

/-- Characterization of `SimpleGraph.IsPatternPath`. -/
lemma isPatternPath_iff {s : ℕ} (G : ι → SimpleGraph V) (χ : Fin s → ι) (p : Fin (s + 1) → V) :
    IsPatternPath G χ p ↔
      Function.Injective p ∧ ∀ i : Fin s, (G (χ i)).Adj (p i.castSucc) (p i.succ) := Iff.rfl

/-- A pattern path is injective on vertices. -/
lemma IsPatternPath.injective {s : ℕ} {G : ι → SimpleGraph V} {χ : Fin s → ι}
    {p : Fin (s + 1) → V} (hp : IsPatternPath G χ p) :
    Function.Injective p :=
  hp.1

/-- Each consecutive pair of vertices in a pattern path is adjacent in the prescribed color. -/
lemma IsPatternPath.adj {s : ℕ} {G : ι → SimpleGraph V} {χ : Fin s → ι}
    {p : Fin (s + 1) → V} (hp : IsPatternPath G χ p) (i : Fin s) :
    (G (χ i)).Adj (p i.castSucc) (p i.succ) :=
  hp.2 i

/-- Tail of a nonempty pattern path, dropping its initial vertex and first edge color. -/
lemma IsPatternPath.tail {s : ℕ} {G : ι → SimpleGraph V} {χ : Fin (s + 1) → ι}
    {p : Fin (s + 2) → V} (hp : IsPatternPath G χ p) :
    IsPatternPath G (fun i ↦ χ i.succ) (fun i ↦ p i.succ) :=
  ⟨fun _ _ h ↦ Fin.succ_injective _ (hp.1 h), fun i ↦ hp.2 i.succ⟩

/-- The finite set of vertices visited by `p : Fin (s + 1) → V`. -/
def patternPathVerts [DecidableEq V] {s : ℕ} (p : Fin (s + 1) → V) : Finset V :=
  Finset.univ.image p

/-- Definitional unfolding of `SimpleGraph.patternPathVerts`. -/
lemma patternPathVerts_def [DecidableEq V] {s : ℕ} (p : Fin (s + 1) → V) :
    patternPathVerts p = Finset.univ.image p := by rfl

/-- Membership in `patternPathVerts p` holds iff the vertex is in the range of `p`. -/
lemma mem_patternPathVerts_iff [DecidableEq V] {s : ℕ} (p : Fin (s + 1) → V) (v : V) :
    v ∈ patternPathVerts p ↔ ∃ i : Fin (s + 1), p i = v := by
  simp only [patternPathVerts_def, Finset.mem_image, Finset.mem_univ, true_and]

/-- An injective vertex sequence `p : Fin (s + 1) → V` has `s + 1` vertices. -/
lemma card_patternPathVerts_of_injective [DecidableEq V] {s : ℕ} {p : Fin (s + 1) → V}
    (hp : Function.Injective p) :
    (patternPathVerts p).card = s + 1 := by
  rw [patternPathVerts_def, Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]

/-- The finite set of internal vertices of `p : Fin (s + 1) → V`, i.e., images of indices
`i` with `0 < i.val < s`. -/
def patternPathInternals [DecidableEq V] {s : ℕ} (p : Fin (s + 1) → V) : Finset V :=
  (Finset.univ.filter (fun i : Fin (s + 1) ↦ 0 < i.val ∧ i.val < s)).image p

/-- Definitional unfolding of `SimpleGraph.patternPathInternals`. -/
lemma patternPathInternals_def [DecidableEq V] {s : ℕ} (p : Fin (s + 1) → V) :
    patternPathInternals p =
      (Finset.univ.filter (fun i : Fin (s + 1) ↦ 0 < i.val ∧ i.val < s)).image p := by rfl

/-- Internal vertices form a subset of all path vertices. -/
lemma patternPathInternals_subset [DecidableEq V] {s : ℕ} (p : Fin (s + 1) → V) :
    patternPathInternals p ⊆ patternPathVerts p := by
  rw [patternPathInternals_def, patternPathVerts_def]
  exact Finset.image_subset_image (Finset.filter_subset _ _)

/-- Membership in `patternPathInternals p` holds iff `v = p i` for some `0 < i.val < s`. -/
lemma mem_patternPathInternals_iff [DecidableEq V] {s : ℕ} (p : Fin (s + 1) → V) (v : V) :
    v ∈ patternPathInternals p ↔ ∃ i : Fin (s + 1), (0 < i.val ∧ i.val < s) ∧ p i = v := by
  simp only [patternPathInternals_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]

/-- For an injective `p`, its initial vertex `p 0` is not an internal vertex. -/
lemma start_notMem_patternPathInternals_of_injective [DecidableEq V] {s : ℕ} {p : Fin (s + 1) → V}
    (hp : Function.Injective p) :
    p 0 ∉ patternPathInternals p := by
  rw [mem_patternPathInternals_iff]
  rintro ⟨i, ⟨hi0, -⟩, hpi⟩
  have h0 : i = 0 := hp hpi
  subst h0
  exact Nat.lt_irrefl 0 hi0

/-- For an injective `p`, its terminal vertex `p (Fin.last s)` is not an internal vertex. -/
lemma last_notMem_patternPathInternals_of_injective [DecidableEq V] {s : ℕ} {p : Fin (s + 1) → V}
    (hp : Function.Injective p) :
    p (Fin.last s) ∉ patternPathInternals p := by
  rw [mem_patternPathInternals_iff]
  rintro ⟨i, ⟨-, his⟩, hpi⟩
  have hlast : i = Fin.last s := hp hpi
  subst hlast
  exact Nat.lt_irrefl s his

/-- For an injective `p : Fin (s + 1) → V`, `patternPathInternals p` has cardinality `s - 1`
(which is `0` when `s = 0` or `s = 1`). -/
lemma card_patternPathInternals_of_injective [DecidableEq V] {s : ℕ} {p : Fin (s + 1) → V}
    (hp : Function.Injective p) :
    (patternPathInternals p).card = s - 1 := by
  rw [patternPathInternals_def, Finset.card_image_of_injective _ hp]
  cases s with
  | zero =>
    simp only [Nat.zero_sub, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    omega
  | succ k =>
    let S : Finset (Fin (k + 2)) :=
      Finset.univ.filter (fun i : Fin (k + 2) ↦ 0 < i.val ∧ i.val < k + 1)
    have hcard : S.card = (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij
        (fun (i : Fin (k + 2)) (hi : i ∈ S) ↦
          (⟨i.val - 1, by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            omega⟩ : Fin k))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i hi j hj hij ↦ ?_)
        (fun m _ ↦ ?_)
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        have hval : i.val - 1 = j.val - 1 := congrArg Fin.val hij
        exact Fin.ext (by omega)
      · refine ⟨⟨m.val + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    simpa only [S, Finset.card_univ, Fintype.card_fin, Nat.succ_sub_one] using hcard

/-- Reverse of a vertex sequence `p : Fin (s + 1) → V`. -/
def patternPathReverse {s : ℕ} (p : Fin (s + 1) → V) : Fin (s + 1) → V :=
  fun i ↦ p i.rev

/-- Definitional unfolding of `SimpleGraph.patternPathReverse`. -/
lemma patternPathReverse_def {s : ℕ} (p : Fin (s + 1) → V) :
    patternPathReverse p = fun i ↦ p i.rev := by rfl

/-- Evaluation of `patternPathReverse p` at `i`. -/
@[simp, grind =]
lemma patternPathReverse_apply {s : ℕ} (p : Fin (s + 1) → V) (i : Fin (s + 1)) :
    patternPathReverse p i = p i.rev := by rfl

/-- Reversing a pattern path yields a pattern path for the reversed edge-color sequence. -/
lemma IsPatternPath.reverse {s : ℕ} {G : ι → SimpleGraph V} {χ : Fin s → ι}
    {p : Fin (s + 1) → V} (hp : IsPatternPath G χ p) :
    IsPatternPath G (fun i ↦ χ i.rev) (patternPathReverse p) := by
  refine ⟨hp.injective.comp Fin.rev_injective, fun i ↦ ?_⟩
  have h1 : i.castSucc.rev = i.rev.succ := by
    ext
    simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
    omega
  have h2 : i.succ.rev = i.rev.castSucc := by
    ext
    simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
    omega
  rw [patternPathReverse_apply, patternPathReverse_apply, h1, h2]
  exact (hp.adj i.rev).symm

/-- Concatenation of two vertex sequences `p₁ : Fin (s₁ + 1) → V` and `p₂ : Fin (s₂ + 1) → V`,
taking `p₁` on indices `0 .. s₁` and `p₂` on indices `s₁ + 1 .. s₁ + s₂` (and agreeing with `p₂ 0`
at `s₁` whenever `p₁ (Fin.last s₁) = p₂ 0`). -/
def patternPathAppend {s₁ s₂ : ℕ} (p₁ : Fin (s₁ + 1) → V) (p₂ : Fin (s₂ + 1) → V) :
    Fin (s₁ + s₂ + 1) → V :=
  fun i ↦
    if h : i.val ≤ s₁ then
      p₁ ⟨i.val, Nat.lt_succ_of_le h⟩
    else
      p₂ ⟨i.val - s₁, by omega⟩

/-- Definitional unfolding of `SimpleGraph.patternPathAppend`. -/
lemma patternPathAppend_def {s₁ s₂ : ℕ} (p₁ : Fin (s₁ + 1) → V) (p₂ : Fin (s₂ + 1) → V) :
    patternPathAppend p₁ p₂ =
      fun i ↦
        if h : i.val ≤ s₁ then
          p₁ ⟨i.val, Nat.lt_succ_of_le h⟩
        else
          p₂ ⟨i.val - s₁, by omega⟩ := by rfl

/-- Evaluation of `patternPathAppend p₁ p₂` at index `i`. -/
@[simp, grind =]
lemma patternPathAppend_apply {s₁ s₂ : ℕ} (p₁ : Fin (s₁ + 1) → V) (p₂ : Fin (s₂ + 1) → V)
    (i : Fin (s₁ + s₂ + 1)) :
    patternPathAppend p₁ p₂ i =
      if h : i.val ≤ s₁ then
        p₁ ⟨i.val, Nat.lt_succ_of_le h⟩
      else
        p₂ ⟨i.val - s₁, by omega⟩ := by rfl

/-- Evaluation of `patternPathAppend p₁ p₂` on the left segment `i.val ≤ s₁`. -/
lemma patternPathAppend_of_le {s₁ s₂ : ℕ} (p₁ : Fin (s₁ + 1) → V) (p₂ : Fin (s₂ + 1) → V)
    {i : Fin (s₁ + s₂ + 1)} (hi : i.val ≤ s₁) :
    patternPathAppend p₁ p₂ i = p₁ ⟨i.val, Nat.lt_succ_of_le hi⟩ := by
  simp only [patternPathAppend_apply, hi, dite_true]

/-- Evaluation of `patternPathAppend p₁ p₂` on the right segment `s₁ ≤ i.val` when the gluing
condition `p₁ (Fin.last s₁) = p₂ 0` holds. -/
lemma patternPathAppend_of_ge {s₁ s₂ : ℕ} (p₁ : Fin (s₁ + 1) → V) (p₂ : Fin (s₂ + 1) → V)
    (hglue : p₁ (Fin.last s₁) = p₂ 0) {i : Fin (s₁ + s₂ + 1)} (hi : s₁ ≤ i.val) :
    patternPathAppend p₁ p₂ i = p₂ ⟨i.val - s₁, by omega⟩ := by
  by_cases hle : i.val ≤ s₁
  · have heq : i.val = s₁ := le_antisymm hle hi
    rw [patternPathAppend_of_le p₁ p₂ hle]
    have hidx1 : (⟨i.val, Nat.lt_succ_of_le hle⟩ : Fin (s₁ + 1)) = Fin.last s₁ := Fin.ext heq
    have hidx2 : (⟨i.val - s₁, by omega⟩ : Fin (s₂ + 1)) = 0 := by
      ext
      simp [heq]
    rw [hidx1, hidx2, hglue]
  · simp only [patternPathAppend_apply, hle, dite_false]

/-- The initial vertex of `patternPathAppend p₁ p₂` is `p₁ 0`. -/
lemma patternPathAppend_zero {s₁ s₂ : ℕ} (p₁ : Fin (s₁ + 1) → V) (p₂ : Fin (s₂ + 1) → V) :
    patternPathAppend p₁ p₂ 0 = p₁ 0 := by
  rw [patternPathAppend_of_le p₁ p₂ (Nat.zero_le s₁)]
  rfl

/-- The terminal vertex of `patternPathAppend p₁ p₂` is `p₂ (Fin.last s₂)` whenever
`p₁ (Fin.last s₁) = p₂ 0`. -/
lemma patternPathAppend_last {s₁ s₂ : ℕ} (p₁ : Fin (s₁ + 1) → V) (p₂ : Fin (s₂ + 1) → V)
    (hglue : p₁ (Fin.last s₁) = p₂ 0) :
    patternPathAppend p₁ p₂ (Fin.last (s₁ + s₂)) = p₂ (Fin.last s₂) := by
  rw [patternPathAppend_of_ge p₁ p₂ hglue (by simp only [Fin.val_last]; omega)]
  congr 1
  ext
  simp only [Fin.val_last]
  omega

/-- The vertices of `patternPathAppend p₁ p₂` are the union of the vertices of `p₁` and `p₂`
when `p₁ (Fin.last s₁) = p₂ 0`. -/
lemma patternPathVerts_patternPathAppend [DecidableEq V] {s₁ s₂ : ℕ}
    (p₁ : Fin (s₁ + 1) → V) (p₂ : Fin (s₂ + 1) → V) (hglue : p₁ (Fin.last s₁) = p₂ 0) :
    patternPathVerts (patternPathAppend p₁ p₂) = patternPathVerts p₁ ∪ patternPathVerts p₂ := by
  ext v
  simp only [mem_patternPathVerts_iff, Finset.mem_union]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i.val ≤ s₁
    · exact Or.inl ⟨⟨i.val, Nat.lt_succ_of_le hi⟩, (patternPathAppend_of_le p₁ p₂ hi).symm⟩
    · exact Or.inr ⟨⟨i.val - s₁, by omega⟩,
        (patternPathAppend_of_ge p₁ p₂ hglue (by omega)).symm⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · refine ⟨⟨i.val, by omega⟩, ?_⟩
      exact patternPathAppend_of_le p₁ p₂ (Nat.lt_succ_iff.mp i.isLt)
    · let idx : Fin (s₁ + s₂ + 1) := ⟨s₁ + j.val, by omega⟩
      have hge : s₁ ≤ idx.val := Nat.le_add_right s₁ j.val
      refine ⟨idx, ?_⟩
      rw [patternPathAppend_of_ge p₁ p₂ hglue hge]
      congr 1
      ext
      simp [idx]

/-- The internal vertices of `patternPathAppend p₁ p₂` (when `1 ≤ s₁`, `1 ≤ s₂`, and
`p₁ (Fin.last s₁) = p₂ 0`) are the internal vertices of `p₁`, the internal vertices of `p₂`,
and the gluing vertex `p₁ (Fin.last s₁)`. -/
lemma patternPathInternals_patternPathAppend [DecidableEq V] {s₁ s₂ : ℕ}
    (p₁ : Fin (s₁ + 1) → V) (p₂ : Fin (s₂ + 1) → V)
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hglue : p₁ (Fin.last s₁) = p₂ 0) :
    patternPathInternals (patternPathAppend p₁ p₂) =
      patternPathInternals p₁ ∪ patternPathInternals p₂ ∪ {p₁ (Fin.last s₁)} := by
  ext v
  simp only [mem_patternPathInternals_iff, Finset.mem_union, Finset.mem_singleton]
  constructor
  · rintro ⟨i, ⟨hi0, his⟩, rfl⟩
    by_cases hlt : i.val < s₁
    · exact Or.inl (Or.inl ⟨⟨i.val, by omega⟩, ⟨hi0, hlt⟩,
        (patternPathAppend_of_le p₁ p₂ (le_of_lt hlt)).symm⟩)
    · by_cases heq : i.val = s₁
      · refine Or.inr ?_
        rw [patternPathAppend_of_le p₁ p₂ (le_of_eq heq)]
        congr 1
        exact Fin.ext heq
      · let j : Fin (s₂ + 1) := ⟨i.val - s₁, by omega⟩
        have hj : 0 < j.val ∧ j.val < s₂ := by simp only [j]; omega
        refine Or.inl (Or.inr ⟨j, hj, ?_⟩)
        exact (patternPathAppend_of_ge p₁ p₂ hglue (by omega)).symm
  · rintro ((⟨i, ⟨hi0, his⟩, rfl⟩ | ⟨j, ⟨hj0, hjs⟩, rfl⟩) | rfl)
    · let idx : Fin (s₁ + s₂ + 1) := ⟨i.val, by omega⟩
      have hidx : 0 < idx.val ∧ idx.val < s₁ + s₂ := by simp only [idx]; omega
      refine ⟨idx, hidx, ?_⟩
      exact patternPathAppend_of_le p₁ p₂ (le_of_lt his)
    · let idx : Fin (s₁ + s₂ + 1) := ⟨s₁ + j.val, by omega⟩
      have hidx : 0 < idx.val ∧ idx.val < s₁ + s₂ := by simp only [idx]; omega
      have hge : s₁ ≤ idx.val := Nat.le_add_right s₁ j.val
      refine ⟨idx, hidx, ?_⟩
      rw [patternPathAppend_of_ge p₁ p₂ hglue hge]
      congr 1
      ext
      simp [idx]
    · let idx : Fin (s₁ + s₂ + 1) := ⟨s₁, by omega⟩
      have hidx : 0 < idx.val ∧ idx.val < s₁ + s₂ := by simp only [idx]; omega
      refine ⟨idx, hidx, ?_⟩
      rw [patternPathAppend_of_le p₁ p₂ le_rfl]
      rfl

/-- Concatenating two pattern paths that share only their gluing endpoint produces a pattern path
for the concatenated edge-color sequence `Fin.append χ₁ χ₂`. -/
lemma IsPatternPath.append {s₁ s₂ : ℕ} {G : ι → SimpleGraph V}
    {χ₁ : Fin s₁ → ι} {χ₂ : Fin s₂ → ι}
    {p₁ : Fin (s₁ + 1) → V} {p₂ : Fin (s₂ + 1) → V}
    (h₁ : IsPatternPath G χ₁ p₁) (h₂ : IsPatternPath G χ₂ p₂)
    (hglue : p₁ (Fin.last s₁) = p₂ 0)
    (hdisj : ∀ i j, p₁ i = p₂ j → i = Fin.last s₁ ∧ j = 0) :
    IsPatternPath G (Fin.append χ₁ χ₂) (patternPathAppend p₁ p₂) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    by_cases hi : i.val ≤ s₁ <;> by_cases hj : j.val ≤ s₁
    · rw [patternPathAppend_of_le p₁ p₂ hi, patternPathAppend_of_le p₁ p₂ hj] at hij
      have hidx : (⟨i.val, Nat.lt_succ_of_le hi⟩ : Fin (s₁ + 1)) =
          ⟨j.val, Nat.lt_succ_of_le hj⟩ := h₁.injective hij
      exact Fin.ext (congrArg (Fin.val : Fin (s₁ + 1) → ℕ) hidx)
    · rw [patternPathAppend_of_le p₁ p₂ hi,
        patternPathAppend_of_ge p₁ p₂ hglue (by omega)] at hij
      have ⟨_, hj0⟩ := hdisj _ _ hij
      have hval : j.val - s₁ = 0 := congrArg Fin.val hj0
      omega
    · rw [patternPathAppend_of_ge p₁ p₂ hglue (by omega),
        patternPathAppend_of_le p₁ p₂ hj] at hij
      have ⟨_, hi0⟩ := hdisj _ _ hij.symm
      have hval : i.val - s₁ = 0 := congrArg Fin.val hi0
      omega
    · rw [patternPathAppend_of_ge p₁ p₂ hglue (by omega),
        patternPathAppend_of_ge p₁ p₂ hglue (by omega)] at hij
      have hidx := h₂.injective hij
      have hval : i.val - s₁ = j.val - s₁ := congrArg Fin.val hidx
      exact Fin.ext (by omega)
  · intro i
    by_cases hi : i.val < s₁
    · have hi' : i = Fin.castAdd s₂ ⟨i.val, hi⟩ := Fin.ext rfl
      rw [hi', Fin.append_left]
      rw [patternPathAppend_of_le p₁ p₂ (by simp only [Fin.val_castSucc, Fin.val_castAdd]; omega),
        patternPathAppend_of_le p₁ p₂ (by simp only [Fin.val_succ, Fin.val_castAdd]; omega)]
      exact h₁.adj ⟨i.val, hi⟩
    · have hjlt : i.val - s₁ < s₂ := by omega
      have hi' : i = Fin.natAdd s₁ ⟨i.val - s₁, hjlt⟩ := Fin.ext (by simp; omega)
      rw [hi', Fin.append_right]
      rw [patternPathAppend_of_ge p₁ p₂ hglue
          (by simp only [Fin.val_castSucc, Fin.val_natAdd]; omega),
        patternPathAppend_of_ge p₁ p₂ hglue
          (by simp only [Fin.val_succ, Fin.val_natAdd]; omega)]
      have hleft :
          (⟨(Fin.natAdd s₁ ⟨i.val - s₁, hjlt⟩).castSucc.val - s₁, by omega⟩ : Fin (s₂ + 1)) =
            (⟨i.val - s₁, hjlt⟩ : Fin s₂).castSucc := by
        ext
        simp only [Fin.val_castSucc, Fin.val_natAdd]
        omega
      have hright :
          (⟨(Fin.natAdd s₁ ⟨i.val - s₁, hjlt⟩).succ.val - s₁, by omega⟩ : Fin (s₂ + 1)) =
            (⟨i.val - s₁, hjlt⟩ : Fin s₂).succ := by
        ext
        simp only [Fin.val_succ, Fin.val_natAdd]
        omega
      rw [hleft, hright]
      exact h₂.adj ⟨i.val - s₁, hjlt⟩

/-- Build a length-`2` pattern path `![x, z, y]` (a cherry) from two distinct endpoints `x ≠ y`
and a common neighbor `z` with `(G c₁).Adj x z` and `(G c₂).Adj z y`. -/
lemma IsPatternPath.cherry {G : ι → SimpleGraph V} {c₁ c₂ : ι} {x z y : V}
    (hxy : x ≠ y) (hxz : (G c₁).Adj x z) (hzy : (G c₂).Adj z y) :
    IsPatternPath G (![c₁, c₂] : Fin 2 → ι) (![x, z, y] : Fin 3 → V) := by
  have hne1 : x ≠ z := hxz.ne
  have hne2 : z ≠ y := hzy.ne
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hne1 hij).elim
    · exact (hxy hij).elim
    · exact (hne1 hij.symm).elim
    · rfl
    · exact (hne2 hij).elim
    · exact (hxy hij.symm).elim
    · exact (hne2 hij.symm).elim
    · rfl
  · intro i
    fin_cases i
    · exact hxz
    · exact hzy

/-- Convert a pattern path `p` into a Mathlib `SimpleGraph.Walk` in the union graph `⨆ i, G i`. -/
def IsPatternPath.toWalk {G : ι → SimpleGraph V} :
    ∀ {s : ℕ} {χ : Fin s → ι} {p : Fin (s + 1) → V},
      IsPatternPath G χ p → (⨆ i, G i).Walk (p 0) (p (Fin.last s))
  | 0, _, _, _ => Walk.nil
  | _ + 1, χ, _, hp =>
    Walk.cons (SimpleGraph.iSup_adj.mpr ⟨χ 0, hp.2 0⟩) hp.tail.toWalk

/-- The length of `hp.toWalk` equals `s`. -/
@[simp]
lemma IsPatternPath.length_toWalk {G : ι → SimpleGraph V} :
    ∀ {s : ℕ} {χ : Fin s → ι} {p : Fin (s + 1) → V} (hp : IsPatternPath G χ p),
      hp.toWalk.length = s
  | 0, _, _, _ => rfl
  | _ + 1, _, _, hp => by
    simp only [toWalk, Walk.length_cons, hp.tail.length_toWalk]

/-- The support of `hp.toWalk` is `List.ofFn p`. -/
@[simp]
lemma IsPatternPath.support_toWalk {G : ι → SimpleGraph V} :
    ∀ {s : ℕ} {χ : Fin s → ι} {p : Fin (s + 1) → V} (hp : IsPatternPath G χ p),
      hp.toWalk.support = List.ofFn p
  | 0, _, _, _ => by simp [toWalk, List.ofFn_succ]
  | _ + 1, _, p, hp => by
    rw [toWalk, Walk.support_cons, hp.tail.support_toWalk, List.ofFn_succ (f := p)]

/-- The walk `hp.toWalk` is a simple path in `⨆ i, G i`. -/
lemma IsPatternPath.isPath_toWalk {s : ℕ} {G : ι → SimpleGraph V} {χ : Fin s → ι}
    {p : Fin (s + 1) → V} (hp : IsPatternPath G χ p) :
    hp.toWalk.IsPath := by
  rw [Walk.isPath_def, hp.support_toWalk, List.nodup_ofFn]
  exact hp.injective

/-- The `k`-th vertex of `hp.toWalk` equals `p k` for every `k : Fin (s + 1)`. -/
@[simp]
lemma IsPatternPath.getVert_toWalk {G : ι → SimpleGraph V} :
    ∀ {s : ℕ} {χ : Fin s → ι} {p : Fin (s + 1) → V} (hp : IsPatternPath G χ p)
      (k : Fin (s + 1)), hp.toWalk.getVert k.val = p k
  | 0, _, _, _, k => by
    have hkeq : k = 0 := Fin.ext (by omega)
    subst hkeq
    rfl
  | _ + 1, _, _, hp, k => by
    cases k using Fin.cases with
    | zero => rfl
    | succ j =>
      simpa only [toWalk, Fin.val_succ, Walk.getVert_cons_succ] using hp.tail.getVert_toWalk j

/-- Every step `i : Fin s` of `hp.toWalk` lies in `G (χ i)`. -/
lemma IsPatternPath.adj_getVert_toWalk {s : ℕ} {G : ι → SimpleGraph V} {χ : Fin s → ι}
    {p : Fin (s + 1) → V} (hp : IsPatternPath G χ p) (i : Fin s) :
    (G (χ i)).Adj (hp.toWalk.getVert i.val) (hp.toWalk.getVert (i.val + 1)) := by
  have h1 : hp.toWalk.getVert i.val = p i.castSucc := hp.getVert_toWalk i.castSucc
  have h2 : hp.toWalk.getVert (i.val + 1) = p i.succ := hp.getVert_toWalk i.succ
  rw [h1, h2]
  exact hp.adj i

end PatternPath

/-! ### Concrete Examples on Three Vertices -/

section Witnesses

/-- Complete graph collection on `Fin 3` (every color equals `⊤`). -/
def completeFinThreeCollection : Fin 3 → SimpleGraph (Fin 3) :=
  fun _ ↦ ⊤

/-- Definitional unfolding of `SimpleGraph.completeFinThreeCollection`. -/
lemma completeFinThreeCollection_def :
    completeFinThreeCollection = fun _ : Fin 3 ↦ (⊤ : SimpleGraph (Fin 3)) := by rfl

/-- Every color slice of `completeFinThreeCollection` is `⊤`. -/
@[simp, grind =]
lemma completeFinThreeCollection_apply (i : Fin 3) :
    completeFinThreeCollection i = (⊤ : SimpleGraph (Fin 3)) := by rfl

/-- Empty graph collection on `Fin 3` (every color equals `⊥`). -/
def emptyFinThreeCollection : Fin 3 → SimpleGraph (Fin 3) :=
  fun _ ↦ ⊥

/-- Definitional unfolding of `SimpleGraph.emptyFinThreeCollection`. -/
lemma emptyFinThreeCollection_def :
    emptyFinThreeCollection = fun _ : Fin 3 ↦ (⊥ : SimpleGraph (Fin 3)) := by rfl

/-- Every color slice of `emptyFinThreeCollection` is `⊥`. -/
@[simp, grind =]
lemma emptyFinThreeCollection_apply (i : Fin 3) :
    emptyFinThreeCollection i = (⊥ : SimpleGraph (Fin 3)) := by rfl

/-- The identity embeds the complete graph `⊤` on `Fin 3` into the complete graph collection
`completeFinThreeCollection`. -/
theorem isPatternEmbedding_top_fin_three :
    IsPatternEmbedding completeFinThreeCollection (⊤ : SimpleGraph (Fin 3))
      (fun _ ↦ (0 : Fin 3)) (Function.Embedding.refl (Fin 3)) := by
  intro u v h
  exact h

/-- No pattern embedding of the complete graph `⊤` on `Fin 3` exists into the empty graph
collection on `Fin 3`. -/
theorem not_isPatternEmbedding_bot_fin_three (χ : (⊤ : SimpleGraph (Fin 3)).edgeSet → Fin 3)
    (f : Fin 3 ↪ Fin 3) :
    ¬ IsPatternEmbedding emptyFinThreeCollection (⊤ : SimpleGraph (Fin 3)) χ f := by
  intro hf
  have h01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  exact hf h01

/-- `![0, 1, 2]` is a pattern path of length `2` in the complete graph collection on `Fin 3`. -/
theorem isPatternPath_top_fin_three :
    IsPatternPath completeFinThreeCollection ![0, 1] ![0, 1, 2] := by
  exact IsPatternPath.cherry (by decide)
    ((top_adj (0 : Fin 3) 1).mpr (by decide))
    ((top_adj (1 : Fin 3) 2).mpr (by decide))

/-- `![0, 1, 0]` is not a pattern path in the complete graph collection on `Fin 3` (it fails
injectivity). -/
theorem not_isPatternPath_repeated_fin_three :
    ¬ IsPatternPath completeFinThreeCollection ![0, 1] ![0, 1, 0] := by
  intro hp
  have h02 : (0 : Fin 3) = (2 : Fin 3) := hp.injective rfl
  exact (by decide : (0 : Fin 3) ≠ 2) h02

end Witnesses

end SimpleGraph
