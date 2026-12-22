module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Mathlib.Data.ZMod.Defs

import PaperLib.Combinatorics.DistanceRegular.EdgeRegular

/-!
# Quasi-Strongly Regular Graphs

Foundational combinatorial theory of quasi-strongly regular graphs (QSR graphs), proper QSR graphs,
and strictly quasi-strongly regular graphs (SQSR graphs) of arbitrary finite grade `p`, built on
`Mathlib.Combinatorics.SimpleGraph.StronglyRegular` and
`PaperLib.Combinatorics.DistanceRegular.EdgeRegular`.

## Main declarations

* **Predicates & Grade API**:
  - `SimpleGraph.IsQSRWith`, `SimpleGraph.isQSRWith_def`, `SimpleGraph.isQSRWith_iff`,
    `SimpleGraph.IsProperQSRWith`, `SimpleGraph.isProperQSRWith_def`,
    `SimpleGraph.isProperQSRWith_iff`, `SimpleGraph.IsSQSRWith`, `SimpleGraph.isSQSRWith_def`,
    `SimpleGraph.isSQSRWith_iff`.
  - `SimpleGraph.qsrGrade`, `SimpleGraph.IsProperQSRWith.qsrGrade_eq`,
    `SimpleGraph.IsQSRWith.nonempty`, `SimpleGraph.IsQSRWith.k_lt_n`,
    `SimpleGraph.IsProperQSRWith.ne_top_of_pos`, `SimpleGraph.IsQSRWith.ediam_le_two`,
    `SimpleGraph.IsQSRWith.ediam_eq_two`, `SimpleGraph.IsQSRWith.connected`,
    `SimpleGraph.IsProperQSRWith.ediam_eq_two`, `SimpleGraph.IsProperQSRWith.connected`.
* **Isomorphism Invariance & Grade-1 Strongly Regular Bridge**:
  - `SimpleGraph.Iso.isQSRWith_iff`, `SimpleGraph.Iso.qsrGrade_eq`,
    `SimpleGraph.Iso.isProperQSRWith_iff`, `SimpleGraph.Iso.isSQSRWith_iff`.
  - `SimpleGraph.isQSRWith_finOne_iff_isSRGWith`,
    `SimpleGraph.IsSRGWith.isQSRWith_finOne`, `SimpleGraph.IsQSRWith.isSRGWith_of_finOne`.
* **Goldberg Double-Counting Identities & Quadratic Order Bound**:
  - `SimpleGraph.nonNeighborFinset`, `SimpleGraph.nonNeighborCommonClass`,
    `SimpleGraph.nonNeighborCommonCount`, with `_def`, membership, cardinality, and `Iso` lemmas.
  - `SimpleGraph.IsQSRWith.sum_nonNeighborCommonCount`,
    `SimpleGraph.IsQSRWith.sum_mul_nonNeighborCommonCount`,
    `SimpleGraph.IsQSRWith.sum_mul_nonNeighborCommonCount_zero`,
    `SimpleGraph.IsQSRWith.card_le_sq_add_one`.
* **Concrete Witnesses Across Regimes**:
  - `SimpleGraph.isSQSRWith_cycleGraph_four`, `SimpleGraph.isSQSRWith_cycleGraph_five`,
    `SimpleGraph.isQSRWith_cycleGraph_five_one_two`,
    `SimpleGraph.not_isProperQSRWith_cycleGraph_five_one_two`,
    `SimpleGraph.isProperQSRWith_cycleGraph_six`, `SimpleGraph.not_isSQSRWith_cycleGraph_six`,
    `SimpleGraph.isQSRWith_top_finFour`, `SimpleGraph.not_isProperQSRWith_top_finFour`.
  - `SimpleGraph.circulant8OneFour`: the `(8, 3, 0; 2, 1)` circulant graph on `ZMod 8`,
    with `SimpleGraph.isSQSRWith_circulant8OneFour`.
  - `SimpleGraph.circulant11OneThree`: the `(11, 4, 0; 3, 2, 1)` circulant graph on `ZMod 11`,
    with `SimpleGraph.isSQSRWith_circulant11OneThree`.

## References

* Songpon Sriwongsa, Pawaton Kaemawichanurat, *Quasi-strongly regular graphs of grade three with
  diameter two*, arXiv:2105.11787 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

private lemma exists_nonadj_of_ne_top {V : Type*} {G : SimpleGraph V} (hntop : G ≠ ⊤) :
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
  by_contra h; push Not at h
  exact hntop (by ext u v; exact ⟨fun hadj ↦ hadj.ne, h u v⟩)

/-! ### 1. Quasi-Strongly Regular Predicates and Grade API -/

section QSRDefs

variable {V : Type*} [Fintype V]

/-- A finite simple graph `G` is quasi-strongly regular with parameters `(n, k, a; c)` for
`c : Fin p → ℕ`, written `G.IsQSRWith n k a c`, if `Fintype.card V = n`, `G` is `k`-regular,
every pair of adjacent vertices shares `a` common neighbors, and every pair of distinct
non-adjacent vertices shares `c i` common neighbors for some `i : Fin p`. -/
def IsQSRWith (G : SimpleGraph V) [DecidableRel G.Adj]
    (n k a : ℕ) {p : ℕ} (c : Fin p → ℕ) : Prop :=
  Fintype.card V = n ∧ G.IsRegularOfDegree k ∧
    (∀ u v : V, G.Adj u v → Fintype.card (G.commonNeighbors u v) = a) ∧
    (∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ i : Fin p, Fintype.card (G.commonNeighbors u v) = c i)

/-- Definitional unfolding of `SimpleGraph.IsQSRWith`. -/
theorem isQSRWith_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (n k a : ℕ) {p : ℕ} (c : Fin p → ℕ) :
    G.IsQSRWith n k a c =
      (Fintype.card V = n ∧ G.IsRegularOfDegree k ∧
        (∀ u v : V, G.Adj u v → Fintype.card (G.commonNeighbors u v) = a) ∧
        (∀ u v : V, u ≠ v → ¬ G.Adj u v →
          ∃ i : Fin p, Fintype.card (G.commonNeighbors u v) = c i)) :=
  rfl

/-- Logical equivalence unfolding `SimpleGraph.IsQSRWith`. -/
@[simp, grind =]
theorem isQSRWith_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k a p : ℕ} {c : Fin p → ℕ} :
    G.IsQSRWith n k a c ↔
      Fintype.card V = n ∧ G.IsRegularOfDegree k ∧
        (∀ u v : V, G.Adj u v → Fintype.card (G.commonNeighbors u v) = a) ∧
        (∀ u v : V, u ≠ v → ¬ G.Adj u v →
          ∃ i : Fin p, Fintype.card (G.commonNeighbors u v) = c i) :=
  Iff.rfl

/-- The number of indices `i : Fin p` realized as the number of common neighbors of some pair of
distinct non-adjacent vertices in `G`. -/
noncomputable def qsrGrade (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : ℕ} (c : Fin p → ℕ) : ℕ :=
  Set.ncard {i : Fin p |
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ Fintype.card (G.commonNeighbors u v) = c i}

/-- Definitional unfolding of `SimpleGraph.qsrGrade`. -/
theorem qsrGrade_def (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℕ} (c : Fin p → ℕ) :
    G.qsrGrade c = Set.ncard {i : Fin p |
      ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ Fintype.card (G.commonNeighbors u v) = c i} :=
  rfl

/-- A finite simple graph `G` is proper quasi-strongly regular with parameters `(n, k, a; c)` if
`G.IsQSRWith n k a c` holds and every index `i : Fin p` is realized by at least one pair of
distinct non-adjacent vertices. -/
def IsProperQSRWith (G : SimpleGraph V) [DecidableRel G.Adj]
    (n k a : ℕ) {p : ℕ} (c : Fin p → ℕ) : Prop :=
  G.IsQSRWith n k a c ∧
    ∀ i : Fin p, ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ Fintype.card (G.commonNeighbors u v) = c i

/-- Definitional unfolding of `SimpleGraph.IsProperQSRWith`. -/
theorem isProperQSRWith_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (n k a : ℕ) {p : ℕ} (c : Fin p → ℕ) :
    G.IsProperQSRWith n k a c =
      (G.IsQSRWith n k a c ∧
        ∀ i : Fin p, ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧
          Fintype.card (G.commonNeighbors u v) = c i) :=
  rfl

/-- Logical equivalence unfolding `SimpleGraph.IsProperQSRWith`. -/
@[simp, grind =]
theorem isProperQSRWith_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k a p : ℕ} {c : Fin p → ℕ} :
    G.IsProperQSRWith n k a c ↔
      G.IsQSRWith n k a c ∧
        ∀ i : Fin p, ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧
          Fintype.card (G.commonNeighbors u v) = c i :=
  Iff.rfl

/-- A finite simple graph `G` is strictly quasi-strongly regular with parameters `(n, k, a; c)`
if it is proper `QSR(n, k, a; c)`, the entries `c i` are pairwise distinct (`Function.Injective c`),
and `c i ≠ a` for every `i : Fin p`. -/
def IsSQSRWith (G : SimpleGraph V) [DecidableRel G.Adj]
    (n k a : ℕ) {p : ℕ} (c : Fin p → ℕ) : Prop :=
  G.IsProperQSRWith n k a c ∧ Function.Injective c ∧ ∀ i : Fin p, c i ≠ a

/-- Definitional unfolding of `SimpleGraph.IsSQSRWith`. -/
theorem isSQSRWith_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (n k a : ℕ) {p : ℕ} (c : Fin p → ℕ) :
    G.IsSQSRWith n k a c =
      (G.IsProperQSRWith n k a c ∧ Function.Injective c ∧ ∀ i : Fin p, c i ≠ a) :=
  rfl

/-- Logical equivalence unfolding `SimpleGraph.IsSQSRWith`. -/
@[simp, grind =]
theorem isSQSRWith_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k a p : ℕ} {c : Fin p → ℕ} :
    G.IsSQSRWith n k a c ↔
      G.IsProperQSRWith n k a c ∧ Function.Injective c ∧ ∀ i : Fin p, c i ≠ a :=
  Iff.rfl

end QSRDefs

section QSRProjections

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k a p : ℕ} {c : Fin p → ℕ}

/-- Vertex count of a QSR graph. -/
theorem IsQSRWith.card_eq (h : G.IsQSRWith n k a c) : Fintype.card V = n := h.1

/-- Regularity projection from `IsQSRWith`. -/
theorem IsQSRWith.regular (h : G.IsQSRWith n k a c) : G.IsRegularOfDegree k := h.2.1

/-- Every vertex of a `QSR(n, k, a; c)` graph has degree `k`. -/
theorem IsQSRWith.degree_eq (h : G.IsQSRWith n k a c) (u : V) : G.degree u = k := h.regular u

/-- Every vertex of a `QSR(n, k, a; c)` graph has neighbor finset cardinality `k`. -/
theorem IsQSRWith.card_neighborFinset_eq (h : G.IsQSRWith n k a c) (u : V) :
    (G.neighborFinset u).card = k := by
  rw [card_neighborFinset_eq_degree, h.degree_eq u]

/-- Adjacent common-neighbor count in a QSR graph. -/
theorem IsQSRWith.of_adj (h : G.IsQSRWith n k a c) {u v : V} (huv : G.Adj u v) :
    Fintype.card (G.commonNeighbors u v) = a :=
  h.2.2.1 u v huv

/-- Non-adjacent common-neighbor parameter membership in a QSR graph. -/
theorem IsQSRWith.of_not_adj (h : G.IsQSRWith n k a c) {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    ∃ i : Fin p, Fintype.card (G.commonNeighbors u v) = c i :=
  h.2.2.2 u v hne hnadj

/-- A nonempty QSR graph satisfies `k < n`. -/
theorem IsQSRWith.k_lt_n [Nonempty V] (h : G.IsQSRWith n k a c) : k < n := by
  obtain ⟨u⟩ := ‹Nonempty V›
  have hlt := G.degree_lt_card_verts u
  rwa [h.degree_eq u, h.card_eq] at hlt

/-- When `0 < n`, the vertex type of a `QSR(n, k, a; c)` graph is nonempty. -/
theorem IsQSRWith.nonempty (h : G.IsQSRWith n k a c) (hn : 0 < n) : Nonempty V :=
  Fintype.card_pos_iff.mp (h.card_eq ▸ hn)

/-- Forgetful projection from `IsProperQSRWith` to `IsQSRWith`. -/
theorem IsProperQSRWith.isQSRWith (h : G.IsProperQSRWith n k a c) : G.IsQSRWith n k a c := h.1

/-- Realization projection from `IsProperQSRWith`. -/
theorem IsProperQSRWith.exists_not_adj (h : G.IsProperQSRWith n k a c) (i : Fin p) :
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ Fintype.card (G.commonNeighbors u v) = c i :=
  h.2 i

/-- A proper QSR graph realizes all `p` parameter entries, so `G.qsrGrade c = p`. -/
theorem IsProperQSRWith.qsrGrade_eq (h : G.IsProperQSRWith n k a c) : G.qsrGrade c = p := by
  rw [qsrGrade_def]
  have hset : ({i : Fin p | ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧
      Fintype.card (G.commonNeighbors u v) = c i} : Set (Fin p)) = Set.univ := by
    ext i
    simpa using h.exists_not_adj i
  rw [hset, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- A proper QSR graph of positive grade `0 < p` is not complete. -/
theorem IsProperQSRWith.ne_top_of_pos (h : G.IsProperQSRWith n k a c) (hp : 0 < p) : G ≠ ⊤ := by
  intro htop
  obtain ⟨u, v, hne, hnadj, _⟩ := h.exists_not_adj ⟨0, hp⟩
  exact hnadj (htop ▸ (top_adj u v).mpr hne)

/-- Forgetful projection from `IsSQSRWith` to `IsProperQSRWith`. -/
theorem IsSQSRWith.isProperQSRWith (h : G.IsSQSRWith n k a c) : G.IsProperQSRWith n k a c := h.1

/-- Forgetful projection from `IsSQSRWith` to `IsQSRWith`. -/
theorem IsSQSRWith.isQSRWith (h : G.IsSQSRWith n k a c) : G.IsQSRWith n k a c := h.1.1

/-- Pairwise distinctness of the non-adjacent common-neighbor parameters in an SQSR graph. -/
theorem IsSQSRWith.injective (h : G.IsSQSRWith n k a c) : Function.Injective c := h.2.1

/-- Distinctness of every non-adjacent common-neighbor parameter from `a` in an SQSR graph. -/
theorem IsSQSRWith.ne_adj (h : G.IsSQSRWith n k a c) (i : Fin p) : c i ≠ a := h.2.2 i

/-- Every QSR graph with all `c i > 0` has extended diameter at most `2`. -/
theorem IsQSRWith.ediam_le_two (h : G.IsQSRWith n k a c) (hc : ∀ i : Fin p, 0 < c i) :
    G.ediam ≤ 2 := by
  rw [ediam_le_iff]
  intro u v
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hadj : G.Adj u v
    · exact (G.edist_eq_one_iff_adj.mpr hadj).le.trans (by decide)
    · obtain ⟨i, hi⟩ := h.of_not_adj huv hadj
      have hpos : 0 < Fintype.card (G.commonNeighbors u v) := hi ▸ hc i
      obtain ⟨⟨w, hwu, hwv⟩⟩ := Fintype.card_pos_iff.mp hpos
      have hd2 : G.edist u v = 2 :=
        edist_eq_two_iff.mpr ⟨huv, hadj, ⟨w, G.mem_commonNeighbors.mpr ⟨hwu, hwv⟩⟩⟩
      exact hd2.le

/-- Any non-complete QSR graph with all `c i > 0` has extended diameter equal to `2`. -/
theorem IsQSRWith.ediam_eq_two (h : G.IsQSRWith n k a c) (ht : G ≠ ⊤)
    (hc : ∀ i : Fin p, 0 < c i) : G.ediam = 2 := by
  refine le_antisymm (h.ediam_le_two hc) ?_
  obtain ⟨u, v, huv, hnadj⟩ := exists_nonadj_of_ne_top ht
  obtain ⟨i, hi⟩ := h.of_not_adj huv hnadj
  have hpos : 0 < Fintype.card (G.commonNeighbors u v) := hi ▸ hc i
  obtain ⟨⟨w, hwu, hwv⟩⟩ := Fintype.card_pos_iff.mp hpos
  have hd2 : G.edist u v = 2 :=
    edist_eq_two_iff.mpr ⟨huv, hnadj, ⟨w, G.mem_commonNeighbors.mpr ⟨hwu, hwv⟩⟩⟩
  exact hd2 ▸ G.edist_le_ediam (u := u) (v := v)

/-- A nonempty QSR graph with all `c i > 0` is connected. -/
theorem IsQSRWith.connected [Nonempty V] (h : G.IsQSRWith n k a c)
    (hc : ∀ i : Fin p, 0 < c i) : G.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; exact Reachable.refl u
  · by_cases hadj : G.Adj u v
    · exact hadj.reachable
    · obtain ⟨i, hi⟩ := h.of_not_adj huv hadj
      have hpos : 0 < Fintype.card (G.commonNeighbors u v) := hi ▸ hc i
      obtain ⟨⟨w, hwu, hwv⟩⟩ := Fintype.card_pos_iff.mp hpos
      exact hwu.reachable.trans hwv.symm.reachable

/-- Any proper QSR graph of positive grade with all `c i > 0` has extended diameter equal to `2`. -/
theorem IsProperQSRWith.ediam_eq_two (h : G.IsProperQSRWith n k a c) (hp : 0 < p)
    (hc : ∀ i : Fin p, 0 < c i) : G.ediam = 2 :=
  h.isQSRWith.ediam_eq_two (h.ne_top_of_pos hp) hc

/-- Any proper QSR graph of positive grade with all `c i > 0` is connected. -/
theorem IsProperQSRWith.connected (h : G.IsProperQSRWith n k a c) (hp : 0 < p)
    (hc : ∀ i : Fin p, 0 < c i) : G.Connected := by
  obtain ⟨u, _, _, _, _⟩ := h.exists_not_adj ⟨0, hp⟩
  let _ : Nonempty V := ⟨u⟩
  exact h.isQSRWith.connected hc

end QSRProjections

/-! ### 2. Isomorphism Invariance and Grade-1 Strongly Regular Bridge -/

section IsomorphismAndSRG

private lemma iso_isQSRWith_mp {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (φ : G₁ ≃g G₂) {n k a p : ℕ} {c : Fin p → ℕ} (h : G₁.IsQSRWith n k a c) :
    G₂.IsQSRWith n k a c := by
  refine ⟨φ.card_eq.symm.trans h.card_eq, fun y ↦ ?_, fun y₁ y₂ hy ↦ ?_, fun y₁ y₂ hne hna ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := φ.surjective y; rw [φ.degree_eq x, h.regular x]
  · obtain ⟨x₁, rfl⟩ := φ.surjective y₁; obtain ⟨x₂, rfl⟩ := φ.surjective y₂
    rw [φ.card_commonNeighbors_eq x₁ x₂, h.of_adj (φ.map_adj_iff.mp hy)]
  · obtain ⟨x₁, rfl⟩ := φ.surjective y₁; obtain ⟨x₂, rfl⟩ := φ.surjective y₂
    have hxne : x₁ ≠ x₂ := fun heq ↦ hne (congrArg φ heq)
    have hxna : ¬ G₁.Adj x₁ x₂ := fun hadj ↦ hna (φ.map_adj_iff.mpr hadj)
    simpa [φ.card_commonNeighbors_eq x₁ x₂] using h.of_not_adj hxne hxna

/-- Graph isomorphisms preserve `IsQSRWith`. -/
theorem Iso.isQSRWith_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (φ : G₁ ≃g G₂) {n k a p : ℕ} {c : Fin p → ℕ} :
    G₁.IsQSRWith n k a c ↔ G₂.IsQSRWith n k a c :=
  ⟨iso_isQSRWith_mp φ, iso_isQSRWith_mp φ.symm⟩

/-- Graph isomorphisms preserve `qsrGrade`. -/
theorem Iso.qsrGrade_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (φ : G₁ ≃g G₂) {p : ℕ} (c : Fin p → ℕ) :
    G₁.qsrGrade c = G₂.qsrGrade c := by
  rw [qsrGrade_def, qsrGrade_def]
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x₁, x₂, hne, hna, hcn⟩
    exact ⟨φ x₁, φ x₂, fun h ↦ hne (φ.injective h),
      fun h ↦ hna (φ.map_adj_iff.mp h), (φ.card_commonNeighbors_eq x₁ x₂).trans hcn⟩
  · rintro ⟨y₁, y₂, hne, hna, hcn⟩
    exact ⟨φ.symm y₁, φ.symm y₂, fun h ↦ hne (φ.symm.injective h),
      fun h ↦ hna (φ.symm.map_adj_iff.mp h),
      (φ.symm.card_commonNeighbors_eq y₁ y₂).trans hcn⟩

private lemma iso_isProperQSRWith_mp {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (φ : G₁ ≃g G₂) {n k a p : ℕ} {c : Fin p → ℕ} (h : G₁.IsProperQSRWith n k a c) :
    G₂.IsProperQSRWith n k a c := by
  refine ⟨(φ.isQSRWith_iff).mp h.isQSRWith, fun i ↦ ?_⟩
  obtain ⟨x₁, x₂, hne, hna, hcn⟩ := h.exists_not_adj i
  exact ⟨φ x₁, φ x₂, fun heq ↦ hne (φ.injective heq),
    fun hadj ↦ hna (φ.map_adj_iff.mp hadj), (φ.card_commonNeighbors_eq x₁ x₂).trans hcn⟩

/-- Graph isomorphisms preserve `IsProperQSRWith`. -/
theorem Iso.isProperQSRWith_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (φ : G₁ ≃g G₂) {n k a p : ℕ} {c : Fin p → ℕ} :
    G₁.IsProperQSRWith n k a c ↔ G₂.IsProperQSRWith n k a c :=
  ⟨iso_isProperQSRWith_mp φ, iso_isProperQSRWith_mp φ.symm⟩

/-- Graph isomorphisms preserve `IsSQSRWith`. -/
theorem Iso.isSQSRWith_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (φ : G₁ ≃g G₂) {n k a p : ℕ} {c : Fin p → ℕ} :
    G₁.IsSQSRWith n k a c ↔ G₂.IsSQSRWith n k a c := by
  rw [isSQSRWith_def, isSQSRWith_def, φ.isProperQSRWith_iff]

/-- A finite simple graph is `QSR(n, k, a; μ)` of grade-bound `1` if and only if it is strongly
regular with parameters `(n, k, a, μ)`. -/
theorem isQSRWith_finOne_iff_isSRGWith {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n k a μ : ℕ} :
    G.IsQSRWith n k a (fun _ : Fin 1 ↦ μ) ↔ G.IsSRGWith n k a μ := by
  constructor
  · intro h
    exact
      { card := h.card_eq
        regular := h.regular
        of_adj := h.2.2.1
        of_not_adj := fun u v hne hnadj ↦ by
          obtain ⟨_, hi⟩ := h.of_not_adj hne hnadj
          exact hi }
  · intro h
    refine ⟨h.card, h.regular, h.of_adj, fun u v hne hnadj ↦ ⟨0, h.of_not_adj hne hnadj⟩⟩

/-- Every strongly regular graph `IsSRGWith n k a μ` is `IsQSRWith n k a (fun _ : Fin 1 ↦ μ)`. -/
theorem IsSRGWith.isQSRWith_finOne {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k a μ : ℕ} (h : G.IsSRGWith n k a μ) :
    G.IsQSRWith n k a (fun _ : Fin 1 ↦ μ) :=
  (isQSRWith_finOne_iff_isSRGWith G).mpr h

/-- Every `IsQSRWith n k a c` with `c : Fin 1 → ℕ` is strongly regular `IsSRGWith n k a (c 0)`. -/
theorem IsQSRWith.isSRGWith_of_finOne {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k a : ℕ} {c : Fin 1 → ℕ} (h : G.IsQSRWith n k a c) :
    G.IsSRGWith n k a (c 0) :=
  (isQSRWith_finOne_iff_isSRGWith G).mp (by
    convert h using 1; ext i; fin_cases i; rfl)

end IsomorphismAndSRG

/-! ### 3. Non-Neighborhood Classes and Goldberg Double-Counting Identities -/

section GoldbergCounting

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finset of vertices `v ≠ u` that are not adjacent to `u`, i.e. `V \ N_G[u]`. -/
def nonNeighborFinset (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Finset V :=
  Finset.univ.filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v

/-- Definitional unfolding of `SimpleGraph.nonNeighborFinset`. -/
theorem nonNeighborFinset_def (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    G.nonNeighborFinset u = Finset.univ.filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v := rfl

@[simp, grind =]
theorem mem_nonNeighborFinset {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} :
    v ∈ G.nonNeighborFinset u ↔ v ≠ u ∧ ¬ G.Adj u v := by
  simp [nonNeighborFinset_def]

/-- The finset of vertices in `G.nonNeighborFinset u` sharing exactly `m` common neighbors with
`u`. -/
def nonNeighborCommonClass (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (m : ℕ) : Finset V :=
  (G.nonNeighborFinset u).filter fun v ↦ Fintype.card (G.commonNeighbors u v) = m

/-- Definitional unfolding of `SimpleGraph.nonNeighborCommonClass`. -/
theorem nonNeighborCommonClass_def (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (m : ℕ) :
    G.nonNeighborCommonClass u m =
      (G.nonNeighborFinset u).filter fun v ↦ Fintype.card (G.commonNeighbors u v) = m :=
  rfl

@[simp, grind =]
theorem mem_nonNeighborCommonClass {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {m : ℕ} :
    v ∈ G.nonNeighborCommonClass u m ↔
      v ≠ u ∧ ¬ G.Adj u v ∧ Fintype.card (G.commonNeighbors u v) = m := by
  simp [nonNeighborCommonClass_def, and_assoc]

/-- The number `t_G(u, m)` of non-adjacent vertices `v ≠ u` sharing exactly `m` common neighbors
with `u`. -/
def nonNeighborCommonCount (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (m : ℕ) : ℕ :=
  (G.nonNeighborCommonClass u m).card

/-- Definitional unfolding of `SimpleGraph.nonNeighborCommonCount`. -/
theorem nonNeighborCommonCount_def (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (m : ℕ) :
    G.nonNeighborCommonCount u m = (G.nonNeighborCommonClass u m).card := rfl

/-- Graph isomorphisms preserve `nonNeighborCommonCount`. -/
theorem Iso.nonNeighborCommonCount_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (u : V) (m : ℕ) :
    H.nonNeighborCommonCount (φ u) m = G.nonNeighborCommonCount u m := by
  simp only [nonNeighborCommonCount_def]
  refine Finset.card_bij (fun w _ ↦ φ.symm w) (fun w hw ↦ ?_) (fun w₁ _ w₂ _ h ↦ ?_)
    (fun v hv ↦ ?_)
  · simp only [mem_nonNeighborCommonClass] at hw ⊢
    refine ⟨fun heq ↦ hw.1 (by simpa using congrArg φ heq),
      fun hadj ↦ hw.2.1 (by simpa using φ.map_adj_iff.mpr hadj), ?_⟩
    have hcn := φ.card_commonNeighbors_eq u (φ.symm w)
    rw [φ.apply_symm_apply] at hcn
    exact hcn.symm.trans hw.2.2
  · simpa using congrArg φ h
  · refine ⟨φ v, ?_, by simp⟩
    simp only [mem_nonNeighborCommonClass] at hv ⊢
    exact ⟨fun heq ↦ hv.1 (φ.injective heq), fun hadj ↦ hv.2.1 (φ.map_adj_iff.mp hadj),
      (φ.card_commonNeighbors_eq u v).trans hv.2.2⟩

/-- In a `k`-regular graph on `n` vertices, `nonNeighborFinset u` has cardinality `n - k - 1`. -/
theorem IsRegularOfDegree.card_nonNeighborFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) (u : V) :
    (G.nonNeighborFinset u).card = Fintype.card V - k - 1 := by
  have hpart : Disjoint (insert u (G.neighborFinset u)) (G.nonNeighborFinset u) := by
    rw [Finset.disjoint_left]
    intro v hv hnv
    simp only [Finset.mem_insert, mem_neighborFinset, mem_nonNeighborFinset] at hv hnv
    rcases hv with rfl | hadj
    · exact hnv.1 rfl
    · exact hnv.2 hadj
  have hunion : insert u (G.neighborFinset u) ∪ G.nonNeighborFinset u = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_insert, mem_neighborFinset, mem_nonNeighborFinset,
      Finset.mem_univ, iff_true]
    tauto
  have hcard_union : (insert u (G.neighborFinset u)).card + (G.nonNeighborFinset u).card =
      Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hpart, hunion, Finset.card_univ]
  have hu_not_mem : u ∉ G.neighborFinset u := G.notMem_neighborFinset_self u
  have hcard_ins : (insert u (G.neighborFinset u)).card = k + 1 := by
    rw [Finset.card_insert_of_notMem hu_not_mem, card_neighborFinset_eq_degree, hreg u]
  omega

/-- Every neighbor `w` of `u` in an `(n, k, a; c)` QSR graph has `k - a - 1` neighbors in
`G.nonNeighborFinset u`. -/
theorem IsQSRWith.card_neighborFinset_inter_nonNeighborFinset {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k a p : ℕ} {c : Fin p → ℕ} (h : G.IsQSRWith n k a c)
    {u w : V} (huw : G.Adj u w) :
    (G.neighborFinset w ∩ G.nonNeighborFinset u).card = k - a - 1 := by
  have hsub_u : {u} ⊆ G.neighborFinset w := by
    rw [Finset.singleton_subset_iff, mem_neighborFinset]; exact huw.symm
  have hsub_cn : (G.neighborFinset u ∩ G.neighborFinset w) ⊆ G.neighborFinset w \ {u} := by
    intro z hz
    simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_sdiff,
      Finset.mem_singleton] at hz ⊢
    exact ⟨hz.2, fun hzu ↦ G.ne_of_adj hz.1 hzu.symm⟩
  have hEq : G.neighborFinset w ∩ G.nonNeighborFinset u =
      (G.neighborFinset w \ {u}) \ (G.neighborFinset u ∩ G.neighborFinset w) := by
    ext z
    simp only [Finset.mem_inter, mem_neighborFinset, mem_nonNeighborFinset, Finset.mem_sdiff,
      Finset.mem_singleton]
    tauto
  rw [hEq, Finset.card_sdiff_of_subset hsub_cn, Finset.card_sdiff_of_subset hsub_u,
    Finset.card_singleton, h.card_neighborFinset_eq w,
    G.card_neighborFinset_inter_eq_card_commonNeighbors u w, h.of_adj huw]
  omega

private lemma sum_card_neighborFinset_inter_eq {G : SimpleGraph V} [DecidableRel G.Adj] (u : V) :
    ∑ w ∈ G.neighborFinset u, (G.neighborFinset w ∩ G.nonNeighborFinset u).card =
      ∑ v ∈ G.nonNeighborFinset u, Fintype.card (G.commonNeighbors u v) := by
  have h1 : ∀ w ∈ G.neighborFinset u,
      (G.neighborFinset w ∩ G.nonNeighborFinset u).card =
        ∑ v ∈ G.nonNeighborFinset u, if G.Adj w v then 1 else 0 := by
    intro w _
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    refine Finset.sum_congr (by ext v; simp [mem_neighborFinset, and_comm]) fun _ _ ↦ rfl
  have h2 : ∀ v ∈ G.nonNeighborFinset u,
      Fintype.card (G.commonNeighbors u v) =
        ∑ w ∈ G.neighborFinset u, if G.Adj w v then 1 else 0 := by
    intro v _
    rw [← G.card_neighborFinset_inter_eq_card_commonNeighbors u v, Finset.card_eq_sum_ones,
      ← Finset.sum_filter]
    refine Finset.sum_congr (by ext w; simp [mem_neighborFinset, adj_comm]) fun _ _ ↦ rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv ↦ (h2 v hv).symm

/-- First Goldberg counting equation: in any `QSR(n, k, a; c)` graph with injective `c : Fin p → ℕ`,
`∑ i, t_G(u, c i) = n - k - 1`. -/
theorem IsQSRWith.sum_nonNeighborCommonCount {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k a p : ℕ} {c : Fin p → ℕ} (h : G.IsQSRWith n k a c) (hc : Function.Injective c)
    (u : V) :
    ∑ i : Fin p, G.nonNeighborCommonCount u (c i) = n - k - 1 := by
  simp only [nonNeighborCommonCount_def]
  rw [← Finset.card_biUnion]
  · have hunion : (Finset.univ : Finset (Fin p)).biUnion
        (fun i ↦ G.nonNeighborCommonClass u (c i)) = G.nonNeighborFinset u := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_nonNeighborCommonClass,
        mem_nonNeighborFinset]
      constructor
      · rintro ⟨_, hne, hna, _⟩; exact ⟨hne, hna⟩
      · rintro ⟨hne, hna⟩
        obtain ⟨i, hi⟩ := h.of_not_adj hne.symm hna
        exact ⟨i, hne, hna, hi⟩
    rw [hunion, h.regular.card_nonNeighborFinset u, h.card_eq]
  · intro i _ j _ hij
    change Disjoint (G.nonNeighborCommonClass u (c i)) (G.nonNeighborCommonClass u (c j))
    rw [Finset.disjoint_left]
    intro v hvi hvj
    simp only [mem_nonNeighborCommonClass] at hvi hvj
    exact hij (hc (hvi.2.2.symm.trans hvj.2.2))

/-- Second Goldberg counting equation: in any `QSR(n, k, a; c)` graph with injective
`c : Fin p → ℕ`, `∑ i, c i * t_G(u, c i) = k * (k - a - 1)`. -/
theorem IsQSRWith.sum_mul_nonNeighborCommonCount {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k a p : ℕ} {c : Fin p → ℕ} (h : G.IsQSRWith n k a c) (hc : Function.Injective c)
    (u : V) :
    ∑ i : Fin p, c i * G.nonNeighborCommonCount u (c i) = k * (k - a - 1) := by
  have hL : ∑ w ∈ G.neighborFinset u, (G.neighborFinset w ∩ G.nonNeighborFinset u).card =
      k * (k - a - 1) := by
    calc
      ∑ w ∈ G.neighborFinset u, (G.neighborFinset w ∩ G.nonNeighborFinset u).card
          = ∑ _w ∈ G.neighborFinset u, (k - a - 1) :=
            Finset.sum_congr rfl fun w hw ↦
              h.card_neighborFinset_inter_nonNeighborFinset ((mem_neighborFinset G u w).mp hw)
      _ = k * (k - a - 1) := by
            rw [Finset.sum_const, smul_eq_mul, h.card_neighborFinset_eq u]
  have hunion : (Finset.univ : Finset (Fin p)).biUnion
      (fun i ↦ G.nonNeighborCommonClass u (c i)) = G.nonNeighborFinset u := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_nonNeighborCommonClass,
      mem_nonNeighborFinset]
    constructor
    · rintro ⟨_, hne, hna, _⟩; exact ⟨hne, hna⟩
    · rintro ⟨hne, hna⟩
      obtain ⟨i, hi⟩ := h.of_not_adj hne.symm hna
      exact ⟨i, hne, hna, hi⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin p))
      (fun i ↦ G.nonNeighborCommonClass u (c i)) := by
    intro i _ j _ hij
    change Disjoint (G.nonNeighborCommonClass u (c i)) (G.nonNeighborCommonClass u (c j))
    rw [Finset.disjoint_left]
    intro v hvi hvj
    simp only [mem_nonNeighborCommonClass] at hvi hvj
    exact hij (hc (hvi.2.2.symm.trans hvj.2.2))
  have hR : ∑ v ∈ G.nonNeighborFinset u, Fintype.card (G.commonNeighbors u v) =
      ∑ i : Fin p, c i * G.nonNeighborCommonCount u (c i) := by
    rw [← hunion, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      ∑ v ∈ G.nonNeighborCommonClass u (c i), Fintype.card (G.commonNeighbors u v)
          = ∑ _v ∈ G.nonNeighborCommonClass u (c i), c i := by
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            exact ((mem_nonNeighborCommonClass).mp hv).2.2
      _ = c i * G.nonNeighborCommonCount u (c i) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm, nonNeighborCommonCount_def]
  rw [← hR, ← sum_card_neighborFinset_inter_eq u, hL]

/-- Specialization of the second Goldberg counting identity to triangle-free (`a = 0`) QSR graphs:
`∑ i, c i * t_G(u, c i) = k * (k - 1)`. -/
theorem IsQSRWith.sum_mul_nonNeighborCommonCount_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k p : ℕ} {c : Fin p → ℕ} (h : G.IsQSRWith n k 0 c) (hc : Function.Injective c) (u : V) :
    ∑ i : Fin p, c i * G.nonNeighborCommonCount u (c i) = k * (k - 1) := by
  simpa using h.sum_mul_nonNeighborCommonCount hc u

end GoldbergCounting

/-- Quadratic upper bound on the order of a triangle-free (`a = 0`) QSR graph with positive
non-adjacent common-neighbor parameters: `n ≤ k ^ 2 + 1`. -/
theorem IsQSRWith.card_le_sq_add_one {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k p : ℕ} {c : Fin p → ℕ}
    (h : G.IsQSRWith n k 0 c) (hc_pos : ∀ i : Fin p, 0 < c i) :
    n ≤ k ^ 2 + 1 := by
  classical
  obtain ⟨u⟩ := ‹Nonempty V›
  have hcard_le : (G.nonNeighborFinset u).card ≤
      ∑ v ∈ G.nonNeighborFinset u, Fintype.card (G.commonNeighbors u v) := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    obtain ⟨hne, hna⟩ := mem_nonNeighborFinset.mp hv
    obtain ⟨i, hi⟩ := h.of_not_adj hne.symm hna
    exact hi ▸ hc_pos i
  have hsum : ∑ v ∈ G.nonNeighborFinset u, Fintype.card (G.commonNeighbors u v) = k * (k - 1) := by
    rw [← sum_card_neighborFinset_inter_eq u]
    calc
      ∑ w ∈ G.neighborFinset u, (G.neighborFinset w ∩ G.nonNeighborFinset u).card
          = ∑ _w ∈ G.neighborFinset u, (k - 0 - 1) :=
            Finset.sum_congr rfl fun w hw ↦
              h.card_neighborFinset_inter_nonNeighborFinset ((mem_neighborFinset G u w).mp hw)
      _ = k * (k - 1) := by
            rw [Finset.sum_const, smul_eq_mul, h.card_neighborFinset_eq u, Nat.sub_zero]
  rw [h.regular.card_nonNeighborFinset u, h.card_eq] at hcard_le
  rw [hsum] at hcard_le
  have hklt : k < n := h.k_lt_n
  have hle : n ≤ k + 1 + k * (k - 1) := by omega
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · omega
  · have hmul : k * (k - 1) + k = k ^ 2 := by
      have h1 : k * (k - 1) + k * 1 = k * ((k - 1) + 1) := by rw [← Nat.mul_add]
      rw [Nat.mul_one, Nat.sub_add_cancel hkpos, ← sq] at h1
      exact h1
    omega

/-! ### 4. Concrete QSR and SQSR Witnesses Across Regimes -/

section Witnesses

private lemma isRegularOfDegree_iff_forall_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    G.IsRegularOfDegree k ↔ ∀ v : V, (Finset.univ.filter fun w ↦ G.Adj v w).card = k := by
  classical
  refine forall_congr' fun v ↦ ?_
  rw [← G.card_neighborFinset_eq_degree]
  simp [neighborFinset_def]

private lemma card_commonNeighbors_eq_filter_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    Fintype.card (G.commonNeighbors u v) =
      (Finset.univ.filter fun w ↦ G.Adj u w ∧ G.Adj v w).card := by
  rw [← Set.toFinset_card]
  congr 1
  ext w
  simp [mem_commonNeighbors]

/-- The `4`-cycle `C_4` is `SQSR(4, 2, 0; 2)` of grade `1`. -/
theorem isSQSRWith_cycleGraph_four :
    (cycleGraph 4).IsSQSRWith 4 2 0 ![2] := by
  refine ⟨⟨⟨by simp, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · rw [isRegularOfDegree_iff_forall_card]; decide
  · intro u v hadj; rw [card_commonNeighbors_eq_filter_card]; revert u v hadj; decide
  · intro u v hne hna
    have hcard :
        (Finset.univ.filter fun w ↦ (cycleGraph 4).Adj u w ∧ (cycleGraph 4).Adj v w).card =
          2 := by
      revert u v hne hna; decide
    exact ⟨0, (card_commonNeighbors_eq_filter_card _ _ _).trans hcard⟩
  · intro i; fin_cases i
    refine ⟨0, 2, by decide, by decide, ?_⟩
    rw [card_commonNeighbors_eq_filter_card]; decide
  · intro i j _; fin_cases i; fin_cases j; rfl
  · intro i; fin_cases i; decide

/-- The `5`-cycle `C_5` is `SQSR(5, 2, 0; 1)` of grade `1`. -/
theorem isSQSRWith_cycleGraph_five :
    (cycleGraph 5).IsSQSRWith 5 2 0 ![1] := by
  refine ⟨⟨⟨by simp, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · rw [isRegularOfDegree_iff_forall_card]; decide
  · intro u v hadj; rw [card_commonNeighbors_eq_filter_card]; revert u v hadj; decide
  · intro u v hne hna
    have hcard :
        (Finset.univ.filter fun w ↦ (cycleGraph 5).Adj u w ∧ (cycleGraph 5).Adj v w).card =
          1 := by
      revert u v hne hna; decide
    exact ⟨0, (card_commonNeighbors_eq_filter_card _ _ _).trans hcard⟩
  · intro i; fin_cases i
    refine ⟨0, 2, by decide, by decide, ?_⟩
    rw [card_commonNeighbors_eq_filter_card]; decide
  · intro i j _; fin_cases i; fin_cases j; rfl
  · intro i; fin_cases i; decide

/-- The `5`-cycle `C_5` satisfies `QSR(5, 2, 0; 1, 2)` with respect to `![1, 2]`. -/
theorem isQSRWith_cycleGraph_five_one_two :
    (cycleGraph 5).IsQSRWith 5 2 0 ![1, 2] := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · rw [isRegularOfDegree_iff_forall_card]; decide
  · intro u v hadj; rw [card_commonNeighbors_eq_filter_card]; revert u v hadj; decide
  · intro u v hne hna
    have hcard : (Finset.univ.filter fun w ↦ (cycleGraph 5).Adj u w ∧ (cycleGraph 5).Adj v w).card =
        1 := by
      revert u v hne hna; decide
    exact ⟨0, (card_commonNeighbors_eq_filter_card _ _ _).trans hcard⟩

/-- The `5`-cycle `C_5` is not proper `QSR(5, 2, 0; 1, 2)` since no non-adjacent pair has `2`
common neighbors. -/
theorem not_isProperQSRWith_cycleGraph_five_one_two :
    ¬ (cycleGraph 5).IsProperQSRWith 5 2 0 ![1, 2] := by
  intro h
  obtain ⟨u, v, hne, hna, hcn⟩ := h.exists_not_adj 1
  rw [card_commonNeighbors_eq_filter_card] at hcn
  revert u v hne hna hcn
  decide

/-- The `6`-cycle `C_6` is proper `QSR(6, 2, 0; 1, 0)` of grade `2`. -/
theorem isProperQSRWith_cycleGraph_six :
    (cycleGraph 6).IsProperQSRWith 6 2 0 ![1, 0] := by
  refine ⟨⟨by simp, ?_, ?_, ?_⟩, fun i ↦ ?_⟩
  · rw [isRegularOfDegree_iff_forall_card]; decide
  · intro u v hadj; rw [card_commonNeighbors_eq_filter_card]; revert u v hadj; decide
  · intro u v hne hna
    rw [card_commonNeighbors_eq_filter_card]
    revert u v hne hna
    decide
  · fin_cases i
    · refine ⟨0, 2, by decide, by decide, ?_⟩
      rw [card_commonNeighbors_eq_filter_card]; decide
    · refine ⟨0, 3, by decide, by decide, ?_⟩
      rw [card_commonNeighbors_eq_filter_card]; decide

/-- The `6`-cycle `C_6` is not `SQSR(6, 2, 0; 1, 0)` because `c_2 = 0 = a`. -/
theorem not_isSQSRWith_cycleGraph_six :
    ¬ (cycleGraph 6).IsSQSRWith 6 2 0 ![1, 0] := by
  intro h
  exact h.ne_adj 1 rfl

/-- The complete graph `K_4` is `QSR(4, 3, 2; 0)`. -/
theorem isQSRWith_top_finFour :
    (⊤ : SimpleGraph (Fin 4)).IsQSRWith 4 3 2 ![0] := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · rw [isRegularOfDegree_iff_forall_card]; decide
  · intro u v hadj; rw [card_commonNeighbors_eq_filter_card]; revert u v hadj; decide
  · intro u v hne hna; exact (hna ((top_adj u v).mpr hne)).elim

/-- The complete graph `K_4` is not proper `QSR(4, 3, 2; 0)` because it has no non-adjacent
pairs. -/
theorem not_isProperQSRWith_top_finFour :
    ¬ (⊤ : SimpleGraph (Fin 4)).IsProperQSRWith 4 3 2 ![0] := by
  intro h
  obtain ⟨u, v, hne, hna, _⟩ := h.exists_not_adj 0
  exact hna ((top_adj u v).mpr hne)

/-- The `3`-regular circulant graph on `ZMod 8` with connection set `{1, 4, 7}` (the `8`-vertex
Möbius ladder), an `SQSR(8, 3, 0; 2, 1)` graph of grade `2`. -/
def circulant8OneFour : SimpleGraph (ZMod 8) :=
  SimpleGraph.fromRel fun x y : ZMod 8 ↦
    x - y = 1 ∨ x - y = 4 ∨ x - y = 7

/-- Definitional unfolding of `SimpleGraph.circulant8OneFour`. -/
theorem circulant8OneFour_def :
    circulant8OneFour =
      SimpleGraph.fromRel fun x y : ZMod 8 ↦ x - y = 1 ∨ x - y = 4 ∨ x - y = 7 :=
  rfl

/-- Decidability of the adjacency relation of `SimpleGraph.circulant8OneFour`. -/
instance instDecidableRelCirculant8OneFourAdj : DecidableRel circulant8OneFour.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel _).Adj)

/-- Adjacency characterization for `SimpleGraph.circulant8OneFour`. -/
@[simp, grind =]
theorem circulant8OneFour_adj_iff (x y : ZMod 8) :
    circulant8OneFour.Adj x y ↔
      x ≠ y ∧ ((x - y = 1 ∨ x - y = 4 ∨ x - y = 7) ∨
        (y - x = 1 ∨ y - x = 4 ∨ y - x = 7)) :=
  Iff.rfl

/-- `circulant8OneFour` is a concrete `SQSR(8, 3, 0; 2, 1)` graph of grade `2`. -/
theorem isSQSRWith_circulant8OneFour :
    circulant8OneFour.IsSQSRWith 8 3 0 ![2, 1] := by
  refine ⟨⟨⟨by simp, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · rw [isRegularOfDegree_iff_forall_card]; decide
  · intro u v hadj; rw [card_commonNeighbors_eq_filter_card]; revert u v hadj; decide
  · intro u v hne hna
    rw [card_commonNeighbors_eq_filter_card]
    revert u v hne hna
    decide
  · intro i
    fin_cases i
    · refine ⟨0, 3, by decide, by decide, ?_⟩
      rw [card_commonNeighbors_eq_filter_card]; decide
    · refine ⟨0, 2, by decide, by decide, ?_⟩
      rw [card_commonNeighbors_eq_filter_card]; decide
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> decide

/-- The `4`-regular circulant graph on `ZMod 11` with connection set `{±1, ±3}` (`{1, 3, 8, 10}`),
an `SQSR(11, 4, 0; 3, 2, 1)` graph of grade `3`. -/
def circulant11OneThree : SimpleGraph (ZMod 11) :=
  SimpleGraph.fromRel fun x y : ZMod 11 ↦
    x - y = 1 ∨ x - y = 3 ∨ x - y = 8 ∨ x - y = 10

/-- Definitional unfolding of `SimpleGraph.circulant11OneThree`. -/
theorem circulant11OneThree_def :
    circulant11OneThree =
      SimpleGraph.fromRel fun x y : ZMod 11 ↦
        x - y = 1 ∨ x - y = 3 ∨ x - y = 8 ∨ x - y = 10 :=
  rfl

/-- Decidability of the adjacency relation of `SimpleGraph.circulant11OneThree`. -/
instance instDecidableRelCirculant11OneThreeAdj : DecidableRel circulant11OneThree.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel _).Adj)

/-- Adjacency characterization for `SimpleGraph.circulant11OneThree`. -/
@[simp, grind =]
theorem circulant11OneThree_adj_iff (x y : ZMod 11) :
    circulant11OneThree.Adj x y ↔
      x ≠ y ∧ ((x - y = 1 ∨ x - y = 3 ∨ x - y = 8 ∨ x - y = 10) ∨
        (y - x = 1 ∨ y - x = 3 ∨ y - x = 8 ∨ y - x = 10)) :=
  Iff.rfl

/-- `circulant11OneThree` is a concrete `SQSR(11, 4, 0; 3, 2, 1)` graph of grade `3`. -/
theorem isSQSRWith_circulant11OneThree :
    circulant11OneThree.IsSQSRWith 11 4 0 ![3, 2, 1] := by
  refine ⟨⟨⟨by simp, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · rw [isRegularOfDegree_iff_forall_card]; decide
  · intro u v hadj; rw [card_commonNeighbors_eq_filter_card]; revert u v hadj; decide
  · intro u v hne hna
    rw [card_commonNeighbors_eq_filter_card]
    revert u v hne hna
    decide
  · intro i
    fin_cases i
    · refine ⟨0, 2, by decide, by decide, ?_⟩
      rw [card_commonNeighbors_eq_filter_card]; decide
    · refine ⟨0, 4, by decide, by decide, ?_⟩
      rw [card_commonNeighbors_eq_filter_card]; decide
    · refine ⟨0, 5, by decide, by decide, ?_⟩
      rw [card_commonNeighbors_eq_filter_card]; decide
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> decide

end Witnesses

end SimpleGraph
