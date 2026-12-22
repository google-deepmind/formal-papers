module

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
import Mathlib.Data.Finset.Sort

/-!
# The Erdős–Rado Canonization Theorem for Graphs and Quadratic-Exponent Lower Bounds

This module formalizes the Erdős–Rado canonization theorem for pair colorings of linearly ordered
vertex sets, the Erdős–Rado canonical graph Ramsey number `PaperLib.Nat.erdosRadoGraph`, multicolor
graph Ramsey comparisons, Abbott's product coloring step for multicolor clique Ramsey numbers, and
the quadratic-exponent lower bound $\log \mathrm{ER}(m) \ge c m^2$.

1. **Canonical pair-coloring patterns (`PaperLib.Finset`)**: bundled ordered `2`-subsets
   `PaperLib.Finset.pairTwo`, the four canonical patterns (`PaperLib.Finset.IsMonoPairSet`,
   `PaperLib.Finset.IsMinColoredPairSet`, `PaperLib.Finset.IsMaxColoredPairSet`,
   `PaperLib.Finset.IsRainbowPairSet`) and their disjunction `PaperLib.Finset.IsCanonicalPairSet`,
   downward subset heredity, order-embedding functoriality, pairwise mutual exclusivity for
   `3 ≤ M.card`, and the lexical benchmark witnesses `PaperLib.Finset.minPairColoring` and
   `PaperLib.Finset.maxPairColoring`.
2. **Erdős–Rado graph canonization (`PaperLib.Nat`)**: the arrow predicate
   `PaperLib.Nat.IsErdosRadoGraph`, monotonicity, equivalences over arbitrary palettes,
   `Finset.Icc 1 n`, and `(⊤ : SimpleGraph (Fin n)).EdgeLabeling ℕ`, unconditional finiteness
   `PaperLib.Nat.exists_isErdosRadoGraph` via $4$-uniform hypergraph Ramsey extraction and
   algebraic classification of $4$-vertex pair-equivalence patterns on `Fin 8`, and threshold
   properties of `PaperLib.Nat.erdosRadoGraph`.
3. **Multicolor Ramsey comparison and quadratic-exponent lower bound (`PaperLib.SimpleGraph`,
   `PaperLib.Nat`)**: `PaperLib.SimpleGraph.multicolorCliqueRamsey_le_erdosRadoGraph`, Abbott's
   product construction `PaperLib.SimpleGraph.mul_lt_multicolorCliqueRamsey_sumElim` and
   `Fin (q₁ + q₂)` specialization, and `PaperLib.Nat.exists_quadratic_log_le_erdosRadoGraph`.

## Main declarations

- `PaperLib.Finset.pairTwo`, `PaperLib.Finset.minPairColoring`, `PaperLib.Finset.maxPairColoring`,
  `PaperLib.Finset.pairTwoEquivTopEdgeSet`: ordered `2`-subset constructor, lexical
  minimum/maximum pair colorings, and bijection with `(⊤ : SimpleGraph V).edgeSet`.
- `PaperLib.Finset.IsMonoPairSet`, `PaperLib.Finset.IsMinColoredPairSet`,
  `PaperLib.Finset.IsMaxColoredPairSet`, `PaperLib.Finset.IsRainbowPairSet`,
  `PaperLib.Finset.IsCanonicalPairSet`: the four Erdős–Rado canonical graph coloring patterns and
  their disjunction.
- `PaperLib.Nat.IsErdosRadoGraph`, `PaperLib.Nat.erdosRadoGraph`: canonical graph Ramsey arrow
  predicate and threshold function.
- `PaperLib.Nat.exists_isErdosRadoGraph`, `PaperLib.Nat.isLeast_erdosRadoGraph`,
  `PaperLib.Nat.isLeast_pos_erdosRadoGraph`, `PaperLib.Nat.erdosRadoGraph_le_iff`,
  `PaperLib.Nat.erdosRadoGraph_two`: unconditional Erdős–Rado canonization theorem for graphs and
  threshold characterizations.
- `PaperLib.SimpleGraph.multicolorCliqueRamsey_le_erdosRadoGraph`,
  `PaperLib.SimpleGraph.mul_lt_multicolorCliqueRamsey_sumElim`,
  `PaperLib.SimpleGraph.mul_lt_multicolorCliqueRamsey_add`,
  `PaperLib.Nat.exists_quadratic_log_le_erdosRadoGraph`: multicolor Ramsey lower bound, Abbott's
  product coloring bound, and quadratic-exponent lower bound for `PaperLib.Nat.erdosRadoGraph`.

## References

- P. Erdős and R. Rado, *A Combinatorial Theorem*, J. London Math. Soc. **25** (1950), 249–255,
  doi:10.1112/jlms/s1-25.4.249.
- H. Lefmann and V. Rödl, *On Erdős–Rado numbers*, Combinatorica **15** (1995), 85–104,
  doi:10.1007/BF01294461.
- R. L. Graham, B. L. Rothschild, and J. H. Spencer, *Ramsey Theory*, 2nd ed., Wiley, 1990,
  ISBN 0-471-50046-1.
* Dániel Dobák, Eion Mulrenin, *Sharp exponents for bipartite Erd\H{o}s-Rado numbers*,
  arXiv:2410.08982 (2024) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Ordered 2-Subsets and the Four Canonical Graph Patterns -/

namespace PaperLib.Finset

open _root_.Finset

section Patterns

variable {V V' α β : Type*} [LinearOrder V] [LinearOrder V']

/-- The `2`-element subset `{u, v}` bundled in `{e : Finset V // e.card = 2}` from a strict
inequality `h : u < v` in a linearly ordered type `V`. -/
def pairTwo {u v : V} (h : u < v) : {e : Finset V // e.card = 2} :=
  ⟨{u, v}, card_pair h.ne⟩

/-- Definitional equality for `PaperLib.Finset.pairTwo`. -/
lemma pairTwo_def {u v : V} (h : u < v) :
    pairTwo h = ⟨{u, v}, card_pair h.ne⟩ := by rfl

/-- Underlying finite set of `PaperLib.Finset.pairTwo h`. -/
@[simp, grind =]
lemma coe_pairTwo {u v : V} (h : u < v) :
    (pairTwo h : Finset V) = {u, v} := by rfl

/-- Two ordered pairs `pairTwo h₁` (`u₁ < v₁`) and `pairTwo h₂` (`u₂ < v₂`) are equal if and only
if their minimum and maximum endpoints both coincide. -/
@[simp, grind =]
theorem pairTwo_eq_iff {u₁ v₁ u₂ v₂ : V} (h₁ : u₁ < v₁) (h₂ : u₂ < v₂) :
    pairTwo h₁ = pairTwo h₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨hu, hv⟩ ↦ by subst hu; subst hv; rfl⟩
  have hset : ({u₁, v₁} : Finset V) = {u₂, v₂} := congrArg Subtype.val heq
  have hu₁ : u₁ ∈ ({u₂, v₂} : Finset V) := by rw [← hset]; simp
  have hv₁ : v₁ ∈ ({u₂, v₂} : Finset V) := by rw [← hset]; simp
  simp only [mem_insert, mem_singleton] at hu₁ hv₁
  rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl
  · exact (lt_irrefl _ h₁).elim
  · exact ⟨rfl, rfl⟩
  · exact (lt_asymm h₁ h₂).elim
  · exact (lt_irrefl _ h₁).elim

private lemma map_pairTwo (f : V' ↪o V) {u v : V'} (h : u < v) :
    (⟨(pairTwo h).val.map f.toEmbedding,
      (card_map f.toEmbedding).trans (pairTwo h).property⟩ : {e : Finset V // e.card = 2}) =
      pairTwo (f.strictMono h) := by
  ext x
  simp

/-- A finite subset `M : Finset V` is monochromatic under a pair coloring
`Δ : {e : Finset V // e.card = 2} → α` if all `2`-element subsets of `M` receive the same color. -/
def IsMonoPairSet (Δ : {e : Finset V // e.card = 2} → α) (M : Finset V) : Prop :=
  ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, u₁ ∈ M → v₁ ∈ M → u₂ ∈ M → v₂ ∈ M →
    (h₁ : u₁ < v₁) → (h₂ : u₂ < v₂) → Δ (pairTwo h₁) = Δ (pairTwo h₂)

/-- Definitional equality for `PaperLib.Finset.IsMonoPairSet`. -/
lemma isMonoPairSet_def (Δ : {e : Finset V // e.card = 2} → α) (M : Finset V) :
    IsMonoPairSet Δ M =
      (∀ ⦃u₁ v₁ u₂ v₂ : V⦄, u₁ ∈ M → v₁ ∈ M → u₂ ∈ M → v₂ ∈ M →
        (h₁ : u₁ < v₁) → (h₂ : u₂ < v₂) → Δ (pairTwo h₁) = Δ (pairTwo h₂)) := by rfl

/-- Characterization of `PaperLib.Finset.IsMonoPairSet`. -/
@[grind =]
lemma isMonoPairSet_iff {Δ : {e : Finset V // e.card = 2} → α} {M : Finset V} :
    IsMonoPairSet Δ M ↔
      ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, u₁ ∈ M → v₁ ∈ M → u₂ ∈ M → v₂ ∈ M →
        (h₁ : u₁ < v₁) → (h₂ : u₂ < v₂) → Δ (pairTwo h₁) = Δ (pairTwo h₂) := by rfl

/-- A finite subset `M : Finset V` is minimum-colored under `Δ` if two pairs `{u₁ < v₁}` and
`{u₂ < v₂}` in `M` receive the same color if and only if their minimum elements `u₁` and `u₂`
coincide. -/
def IsMinColoredPairSet (Δ : {e : Finset V // e.card = 2} → α) (M : Finset V) : Prop :=
  ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, u₁ ∈ M → v₁ ∈ M → u₂ ∈ M → v₂ ∈ M →
    (h₁ : u₁ < v₁) → (h₂ : u₂ < v₂) → (Δ (pairTwo h₁) = Δ (pairTwo h₂) ↔ u₁ = u₂)

/-- Definitional equality for `PaperLib.Finset.IsMinColoredPairSet`. -/
lemma isMinColoredPairSet_def (Δ : {e : Finset V // e.card = 2} → α) (M : Finset V) :
    IsMinColoredPairSet Δ M =
      (∀ ⦃u₁ v₁ u₂ v₂ : V⦄, u₁ ∈ M → v₁ ∈ M → u₂ ∈ M → v₂ ∈ M →
        (h₁ : u₁ < v₁) → (h₂ : u₂ < v₂) → (Δ (pairTwo h₁) = Δ (pairTwo h₂) ↔ u₁ = u₂)) := by rfl

/-- Characterization of `PaperLib.Finset.IsMinColoredPairSet`. -/
@[grind =]
lemma isMinColoredPairSet_iff {Δ : {e : Finset V // e.card = 2} → α} {M : Finset V} :
    IsMinColoredPairSet Δ M ↔
      ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, u₁ ∈ M → v₁ ∈ M → u₂ ∈ M → v₂ ∈ M →
        (h₁ : u₁ < v₁) → (h₂ : u₂ < v₂) → (Δ (pairTwo h₁) = Δ (pairTwo h₂) ↔ u₁ = u₂) := by rfl

/-- A finite subset `M : Finset V` is maximum-colored under `Δ` if two pairs `{u₁ < v₁}` and
`{u₂ < v₂}` in `M` receive the same color if and only if their maximum elements `v₁` and `v₂`
coincide. -/
def IsMaxColoredPairSet (Δ : {e : Finset V // e.card = 2} → α) (M : Finset V) : Prop :=
  ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, u₁ ∈ M → v₁ ∈ M → u₂ ∈ M → v₂ ∈ M →
    (h₁ : u₁ < v₁) → (h₂ : u₂ < v₂) → (Δ (pairTwo h₁) = Δ (pairTwo h₂) ↔ v₁ = v₂)

/-- Definitional equality for `PaperLib.Finset.IsMaxColoredPairSet`. -/
lemma isMaxColoredPairSet_def (Δ : {e : Finset V // e.card = 2} → α) (M : Finset V) :
    IsMaxColoredPairSet Δ M =
      (∀ ⦃u₁ v₁ u₂ v₂ : V⦄, u₁ ∈ M → v₁ ∈ M → u₂ ∈ M → v₂ ∈ M →
        (h₁ : u₁ < v₁) → (h₂ : u₂ < v₂) → (Δ (pairTwo h₁) = Δ (pairTwo h₂) ↔ v₁ = v₂)) := by rfl

/-- Characterization of `PaperLib.Finset.IsMaxColoredPairSet`. -/
@[grind =]
lemma isMaxColoredPairSet_iff {Δ : {e : Finset V // e.card = 2} → α} {M : Finset V} :
    IsMaxColoredPairSet Δ M ↔
      ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, u₁ ∈ M → v₁ ∈ M → u₂ ∈ M → v₂ ∈ M →
        (h₁ : u₁ < v₁) → (h₂ : u₂ < v₂) → (Δ (pairTwo h₁) = Δ (pairTwo h₂) ↔ v₁ = v₂) := by rfl

/-- A finite subset `M : Finset V` is rainbow (all pairs distinctly colored) under `Δ` if two pairs
`{u₁ < v₁}` and `{u₂ < v₂}` in `M` receive the same color if and only if `u₁ = u₂` and `v₁ = v₂`. -/
def IsRainbowPairSet (Δ : {e : Finset V // e.card = 2} → α) (M : Finset V) : Prop :=
  ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, u₁ ∈ M → v₁ ∈ M → u₂ ∈ M → v₂ ∈ M →
    (h₁ : u₁ < v₁) → (h₂ : u₂ < v₂) → (Δ (pairTwo h₁) = Δ (pairTwo h₂) ↔ u₁ = u₂ ∧ v₁ = v₂)

/-- Definitional equality for `PaperLib.Finset.IsRainbowPairSet`. -/
lemma isRainbowPairSet_def (Δ : {e : Finset V // e.card = 2} → α) (M : Finset V) :
    IsRainbowPairSet Δ M =
      (∀ ⦃u₁ v₁ u₂ v₂ : V⦄, u₁ ∈ M → v₁ ∈ M → u₂ ∈ M → v₂ ∈ M →
        (h₁ : u₁ < v₁) → (h₂ : u₂ < v₂) →
          (Δ (pairTwo h₁) = Δ (pairTwo h₂) ↔ u₁ = u₂ ∧ v₁ = v₂)) := by rfl

/-- Characterization of `PaperLib.Finset.IsRainbowPairSet`. -/
@[grind =]
lemma isRainbowPairSet_iff {Δ : {e : Finset V // e.card = 2} → α} {M : Finset V} :
    IsRainbowPairSet Δ M ↔
      ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, u₁ ∈ M → v₁ ∈ M → u₂ ∈ M → v₂ ∈ M →
        (h₁ : u₁ < v₁) → (h₂ : u₂ < v₂) →
          (Δ (pairTwo h₁) = Δ (pairTwo h₂) ↔ u₁ = u₂ ∧ v₁ = v₂) := by rfl

/-- A finite subset `M : Finset V` is canonical under a pair coloring `Δ` if it is monochromatic,
minimum-colored, maximum-colored, or rainbow. -/
def IsCanonicalPairSet (Δ : {e : Finset V // e.card = 2} → α) (M : Finset V) : Prop :=
  IsMonoPairSet Δ M ∨ IsMinColoredPairSet Δ M ∨ IsMaxColoredPairSet Δ M ∨ IsRainbowPairSet Δ M

/-- Definitional equality for `PaperLib.Finset.IsCanonicalPairSet`. -/
lemma isCanonicalPairSet_def (Δ : {e : Finset V // e.card = 2} → α) (M : Finset V) :
    IsCanonicalPairSet Δ M =
      (IsMonoPairSet Δ M ∨ IsMinColoredPairSet Δ M ∨
        IsMaxColoredPairSet Δ M ∨ IsRainbowPairSet Δ M) := by rfl

/-- Characterization of `PaperLib.Finset.IsCanonicalPairSet` as the four-way canonical
disjunction. -/
@[simp, grind =]
lemma isCanonicalPairSet_iff {Δ : {e : Finset V // e.card = 2} → α} {M : Finset V} :
    IsCanonicalPairSet Δ M ↔
      IsMonoPairSet Δ M ∨ IsMinColoredPairSet Δ M ∨
        IsMaxColoredPairSet Δ M ∨ IsRainbowPairSet Δ M := by rfl

/-- Downward subset closure of `PaperLib.Finset.IsMonoPairSet`. -/
theorem IsMonoPairSet.subset {Δ : {e : Finset V // e.card = 2} → α} {M N : Finset V}
    (hM : IsMonoPairSet Δ M) (hNM : N ⊆ M) : IsMonoPairSet Δ N :=
  fun _ _ _ _ hu₁ hv₁ hu₂ hv₂ h₁ h₂ ↦ hM (hNM hu₁) (hNM hv₁) (hNM hu₂) (hNM hv₂) h₁ h₂

/-- Downward subset closure of `PaperLib.Finset.IsMinColoredPairSet`. -/
theorem IsMinColoredPairSet.subset {Δ : {e : Finset V // e.card = 2} → α} {M N : Finset V}
    (hM : IsMinColoredPairSet Δ M) (hNM : N ⊆ M) : IsMinColoredPairSet Δ N :=
  fun _ _ _ _ hu₁ hv₁ hu₂ hv₂ h₁ h₂ ↦ hM (hNM hu₁) (hNM hv₁) (hNM hu₂) (hNM hv₂) h₁ h₂

/-- Downward subset closure of `PaperLib.Finset.IsMaxColoredPairSet`. -/
theorem IsMaxColoredPairSet.subset {Δ : {e : Finset V // e.card = 2} → α} {M N : Finset V}
    (hM : IsMaxColoredPairSet Δ M) (hNM : N ⊆ M) : IsMaxColoredPairSet Δ N :=
  fun _ _ _ _ hu₁ hv₁ hu₂ hv₂ h₁ h₂ ↦ hM (hNM hu₁) (hNM hv₁) (hNM hu₂) (hNM hv₂) h₁ h₂

/-- Downward subset closure of `PaperLib.Finset.IsRainbowPairSet`. -/
theorem IsRainbowPairSet.subset {Δ : {e : Finset V // e.card = 2} → α} {M N : Finset V}
    (hM : IsRainbowPairSet Δ M) (hNM : N ⊆ M) : IsRainbowPairSet Δ N :=
  fun _ _ _ _ hu₁ hv₁ hu₂ hv₂ h₁ h₂ ↦ hM (hNM hu₁) (hNM hv₁) (hNM hu₂) (hNM hv₂) h₁ h₂

/-- Downward subset closure of `PaperLib.Finset.IsCanonicalPairSet`. -/
theorem IsCanonicalPairSet.subset {Δ : {e : Finset V // e.card = 2} → α} {M N : Finset V}
    (hM : IsCanonicalPairSet Δ M) (hNM : N ⊆ M) : IsCanonicalPairSet Δ N := by
  rcases hM with h | h | h | h
  exacts [Or.inl (h.subset hNM), Or.inr (Or.inl (h.subset hNM)),
    Or.inr (Or.inr (Or.inl (h.subset hNM))), Or.inr (Or.inr (Or.inr (h.subset hNM)))]

private lemma forall_pair_map_iff (f : V' ↪o V) {M : Finset V'}
    (P : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, u₁ < v₁ → u₂ < v₂ → Prop) :
    (∀ ⦃u₁ v₁ u₂ v₂ : V⦄, u₁ ∈ M.map f.toEmbedding → v₁ ∈ M.map f.toEmbedding →
        u₂ ∈ M.map f.toEmbedding → v₂ ∈ M.map f.toEmbedding →
        (h₁ : u₁ < v₁) → (h₂ : u₂ < v₂) → P h₁ h₂) ↔
      (∀ ⦃u₁ v₁ u₂ v₂ : V'⦄, u₁ ∈ M → v₁ ∈ M → u₂ ∈ M → v₂ ∈ M →
        (h₁ : u₁ < v₁) → (h₂ : u₂ < v₂) → P (f.strictMono h₁) (f.strictMono h₂)) := by
  refine ⟨fun h u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ h₁ h₂ ↦
    h (mem_map_of_mem _ hu₁) (mem_map_of_mem _ hv₁)
      (mem_map_of_mem _ hu₂) (mem_map_of_mem _ hv₂) (f.strictMono h₁) (f.strictMono h₂),
    fun h u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ h₁ h₂ ↦ ?_⟩
  obtain ⟨u₁', hu₁', rfl⟩ := mem_map.mp hu₁
  obtain ⟨v₁', hv₁', rfl⟩ := mem_map.mp hv₁
  obtain ⟨u₂', hu₂', rfl⟩ := mem_map.mp hu₂
  obtain ⟨v₂', hv₂', rfl⟩ := mem_map.mp hv₂
  exact h hu₁' hv₁' hu₂' hv₂' (f.lt_iff_lt.mp h₁) (f.lt_iff_lt.mp h₂)

/-- Pullback of `PaperLib.Finset.IsMonoPairSet` along an order embedding `f : V' ↪o V`. -/
theorem IsMonoPairSet.map {Δ : {e : Finset V // e.card = 2} → α} {M : Finset V'}
    (f : V' ↪o V) (hM : IsMonoPairSet Δ (M.map f.toEmbedding)) :
    IsMonoPairSet (fun e ↦ Δ ⟨e.val.map f.toEmbedding,
        (card_map f.toEmbedding).trans e.property⟩) M := by
  have h := (forall_pair_map_iff f
    (fun _ _ _ _ h₁ h₂ ↦ Δ (pairTwo h₁) = Δ (pairTwo h₂))).mp hM
  exact fun _ _ _ _ hu₁ hv₁ hu₂ hv₂ h₁ h₂ ↦ by
    simpa only [map_pairTwo] using h hu₁ hv₁ hu₂ hv₂ h₁ h₂

/-- Pushforward of `PaperLib.Finset.IsMonoPairSet` along an order embedding `f : V' ↪o V`. -/
theorem IsMonoPairSet.of_map {Δ : {e : Finset V // e.card = 2} → α} {M : Finset V'}
    (f : V' ↪o V)
    (hM : IsMonoPairSet
      (fun e ↦ Δ ⟨e.val.map f.toEmbedding, (card_map f.toEmbedding).trans e.property⟩) M) :
    IsMonoPairSet Δ (M.map f.toEmbedding) :=
  (forall_pair_map_iff f (fun _ _ _ _ h₁ h₂ ↦ Δ (pairTwo h₁) = Δ (pairTwo h₂))).mpr
    fun _ _ _ _ hu₁ hv₁ hu₂ hv₂ h₁ h₂ ↦ by
      simpa only [map_pairTwo] using hM hu₁ hv₁ hu₂ hv₂ h₁ h₂

/-- Pullback of `PaperLib.Finset.IsMinColoredPairSet` along an order embedding `f : V' ↪o V`. -/
theorem IsMinColoredPairSet.map {Δ : {e : Finset V // e.card = 2} → α} {M : Finset V'}
    (f : V' ↪o V) (hM : IsMinColoredPairSet Δ (M.map f.toEmbedding)) :
    IsMinColoredPairSet
      (fun e ↦ Δ ⟨e.val.map f.toEmbedding, (card_map f.toEmbedding).trans e.property⟩) M := by
  have h := (forall_pair_map_iff f
    (fun u₁ _ u₂ _ h₁ h₂ ↦ Δ (pairTwo h₁) = Δ (pairTwo h₂) ↔ u₁ = u₂)).mp hM
  exact fun _ _ _ _ hu₁ hv₁ hu₂ hv₂ h₁ h₂ ↦ by
    simpa only [map_pairTwo, f.injective.eq_iff] using h hu₁ hv₁ hu₂ hv₂ h₁ h₂

/-- Pushforward of `PaperLib.Finset.IsMinColoredPairSet` along an order embedding `f : V' ↪o V`. -/
theorem IsMinColoredPairSet.of_map {Δ : {e : Finset V // e.card = 2} → α} {M : Finset V'}
    (f : V' ↪o V)
    (hM : IsMinColoredPairSet
      (fun e ↦ Δ ⟨e.val.map f.toEmbedding, (card_map f.toEmbedding).trans e.property⟩) M) :
    IsMinColoredPairSet Δ (M.map f.toEmbedding) :=
  (forall_pair_map_iff f
    (fun u₁ _ u₂ _ h₁ h₂ ↦ Δ (pairTwo h₁) = Δ (pairTwo h₂) ↔ u₁ = u₂)).mpr
    fun _ _ _ _ hu₁ hv₁ hu₂ hv₂ h₁ h₂ ↦ by
      simpa only [map_pairTwo, f.injective.eq_iff] using hM hu₁ hv₁ hu₂ hv₂ h₁ h₂

/-- Pullback of `PaperLib.Finset.IsMaxColoredPairSet` along an order embedding `f : V' ↪o V`. -/
theorem IsMaxColoredPairSet.map {Δ : {e : Finset V // e.card = 2} → α} {M : Finset V'}
    (f : V' ↪o V) (hM : IsMaxColoredPairSet Δ (M.map f.toEmbedding)) :
    IsMaxColoredPairSet
      (fun e ↦ Δ ⟨e.val.map f.toEmbedding, (card_map f.toEmbedding).trans e.property⟩) M := by
  have h := (forall_pair_map_iff f
    (fun _ v₁ _ v₂ h₁ h₂ ↦ Δ (pairTwo h₁) = Δ (pairTwo h₂) ↔ v₁ = v₂)).mp hM
  exact fun _ _ _ _ hu₁ hv₁ hu₂ hv₂ h₁ h₂ ↦ by
    simpa only [map_pairTwo, f.injective.eq_iff] using h hu₁ hv₁ hu₂ hv₂ h₁ h₂

/-- Pushforward of `PaperLib.Finset.IsMaxColoredPairSet` along an order embedding `f : V' ↪o V`. -/
theorem IsMaxColoredPairSet.of_map {Δ : {e : Finset V // e.card = 2} → α} {M : Finset V'}
    (f : V' ↪o V)
    (hM : IsMaxColoredPairSet
      (fun e ↦ Δ ⟨e.val.map f.toEmbedding, (card_map f.toEmbedding).trans e.property⟩) M) :
    IsMaxColoredPairSet Δ (M.map f.toEmbedding) :=
  (forall_pair_map_iff f
    (fun _ v₁ _ v₂ h₁ h₂ ↦ Δ (pairTwo h₁) = Δ (pairTwo h₂) ↔ v₁ = v₂)).mpr
    fun _ _ _ _ hu₁ hv₁ hu₂ hv₂ h₁ h₂ ↦ by
      simpa only [map_pairTwo, f.injective.eq_iff] using hM hu₁ hv₁ hu₂ hv₂ h₁ h₂

/-- Pullback of `PaperLib.Finset.IsRainbowPairSet` along an order embedding `f : V' ↪o V`. -/
theorem IsRainbowPairSet.map {Δ : {e : Finset V // e.card = 2} → α} {M : Finset V'}
    (f : V' ↪o V) (hM : IsRainbowPairSet Δ (M.map f.toEmbedding)) :
    IsRainbowPairSet
      (fun e ↦ Δ ⟨e.val.map f.toEmbedding, (card_map f.toEmbedding).trans e.property⟩) M := by
  have h := (forall_pair_map_iff f
    (fun u₁ v₁ u₂ v₂ h₁ h₂ ↦ Δ (pairTwo h₁) = Δ (pairTwo h₂) ↔ u₁ = u₂ ∧ v₁ = v₂)).mp hM
  exact fun _ _ _ _ hu₁ hv₁ hu₂ hv₂ h₁ h₂ ↦ by
    simpa only [map_pairTwo, f.injective.eq_iff] using h hu₁ hv₁ hu₂ hv₂ h₁ h₂

/-- Pushforward of `PaperLib.Finset.IsRainbowPairSet` along an order embedding `f : V' ↪o V`. -/
theorem IsRainbowPairSet.of_map {Δ : {e : Finset V // e.card = 2} → α} {M : Finset V'}
    (f : V' ↪o V)
    (hM : IsRainbowPairSet
      (fun e ↦ Δ ⟨e.val.map f.toEmbedding, (card_map f.toEmbedding).trans e.property⟩) M) :
    IsRainbowPairSet Δ (M.map f.toEmbedding) :=
  (forall_pair_map_iff f
    (fun u₁ v₁ u₂ v₂ h₁ h₂ ↦ Δ (pairTwo h₁) = Δ (pairTwo h₂) ↔ u₁ = u₂ ∧ v₁ = v₂)).mpr
    fun _ _ _ _ hu₁ hv₁ hu₂ hv₂ h₁ h₂ ↦ by
      simpa only [map_pairTwo, f.injective.eq_iff] using hM hu₁ hv₁ hu₂ hv₂ h₁ h₂

/-- Pullback of `PaperLib.Finset.IsCanonicalPairSet` along an order embedding `f : V' ↪o V`. -/
theorem IsCanonicalPairSet.map {Δ : {e : Finset V // e.card = 2} → α} {M : Finset V'}
    (f : V' ↪o V) (hM : IsCanonicalPairSet Δ (M.map f.toEmbedding)) :
    IsCanonicalPairSet
      (fun e ↦ Δ ⟨e.val.map f.toEmbedding, (card_map f.toEmbedding).trans e.property⟩) M := by
  rcases hM with h | h | h | h
  exacts [Or.inl (h.map f), Or.inr (Or.inl (h.map f)),
    Or.inr (Or.inr (Or.inl (h.map f))), Or.inr (Or.inr (Or.inr (h.map f)))]

/-- Pushforward of `PaperLib.Finset.IsCanonicalPairSet` along an order embedding `f : V' ↪o V`. -/
theorem IsCanonicalPairSet.of_map {Δ : {e : Finset V // e.card = 2} → α} {M : Finset V'}
    (f : V' ↪o V)
    (hM : IsCanonicalPairSet
      (fun e ↦ Δ ⟨e.val.map f.toEmbedding, (card_map f.toEmbedding).trans e.property⟩) M) :
    IsCanonicalPairSet Δ (M.map f.toEmbedding) := by
  rcases hM with h | h | h | h
  exacts [Or.inl (h.of_map f), Or.inr (Or.inl (h.of_map f)),
    Or.inr (Or.inr (Or.inl (h.of_map f))), Or.inr (Or.inr (Or.inr (h.of_map f)))]

/-- Invariance of `PaperLib.Finset.IsCanonicalPairSet` when two colorings induce the same
pair-equality relation on `M`. -/
theorem IsCanonicalPairSet.congr_eq {Δ₁ : {e : Finset V // e.card = 2} → α}
    {Δ₂ : {e : Finset V // e.card = 2} → β} {M : Finset V}
    (heq : ∀ e₁ e₂ : {e : Finset V // e.card = 2}, Δ₁ e₁ = Δ₁ e₂ ↔ Δ₂ e₁ = Δ₂ e₂)
    (hM : IsCanonicalPairSet Δ₁ M) : IsCanonicalPairSet Δ₂ M := by
  rcases hM with h | h | h | h
  · exact Or.inl fun u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ h₁ h₂ ↦
      (heq _ _).mp (h hu₁ hv₁ hu₂ hv₂ h₁ h₂)
  · exact Or.inr <| Or.inl fun u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ h₁ h₂ ↦
      (heq _ _).symm.trans (h hu₁ hv₁ hu₂ hv₂ h₁ h₂)
  · exact Or.inr <| Or.inr <| Or.inl fun u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ h₁ h₂ ↦
      (heq _ _).symm.trans (h hu₁ hv₁ hu₂ hv₂ h₁ h₂)
  · exact Or.inr <| Or.inr <| Or.inr fun u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ h₁ h₂ ↦
      (heq _ _).symm.trans (h hu₁ hv₁ hu₂ hv₂ h₁ h₂)

/-- Every subset of cardinality at most `2` is monochromatic (and hence canonical) under every pair
coloring, since it contains at most one `2`-element subset. -/
theorem isMonoPairSet_of_card_le_two (Δ : {e : Finset V // e.card = 2} → α) {M : Finset V}
    (hM : M.card ≤ 2) : IsMonoPairSet Δ M := by
  intro u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ h₁ h₂
  have hsub₁ : ({u₁, v₁} : Finset V) ⊆ M := insert_subset hu₁ (singleton_subset_iff.mpr hv₁)
  have hsub₂ : ({u₂, v₂} : Finset V) ⊆ M := insert_subset hu₂ (singleton_subset_iff.mpr hv₂)
  have heq₁ : ({u₁, v₁} : Finset V) = M :=
    eq_of_subset_of_card_le hsub₁ (hM.trans_eq (card_pair h₁.ne).symm)
  have heq₂ : ({u₂, v₂} : Finset V) = M :=
    eq_of_subset_of_card_le hsub₂ (hM.trans_eq (card_pair h₂.ne).symm)
  exact congrArg Δ (Subtype.ext (heq₁.trans heq₂.symm))

/-- Every subset of cardinality at most `2` satisfies `PaperLib.Finset.IsCanonicalPairSet` under
every pair coloring. -/
theorem isCanonicalPairSet_of_card_le_two (Δ : {e : Finset V // e.card = 2} → α) {M : Finset V}
    (hM : M.card ≤ 2) : IsCanonicalPairSet Δ M :=
  Or.inl (isMonoPairSet_of_card_le_two Δ hM)

/-- The lexical minimum pair coloring sending each `2`-element subset `e` of `V` to its minimum
element `e.1.min' _`. -/
def minPairColoring (e : {e : Finset V // e.card = 2}) : V :=
  e.val.min' (card_pos.mp (by omega))

/-- Definitional equality for `PaperLib.Finset.minPairColoring`. -/
lemma minPairColoring_def (e : {e : Finset V // e.card = 2}) :
    minPairColoring e = e.val.min' (card_pos.mp (by omega)) := by rfl

/-- Evaluating `PaperLib.Finset.minPairColoring` on `pairTwo h` (`u < v`) yields `u`. -/
@[simp, grind =]
theorem minPairColoring_pairTwo {u v : V} (h : u < v) :
    minPairColoring (pairTwo h) = u := by
  apply le_antisymm
  · exact min'_le _ u (by simp)
  · refine le_min' _ _ _ fun y hy ↦ ?_
    rcases mem_insert.mp hy with rfl | hy
    · exact le_rfl
    · rw [mem_singleton.mp hy]; exact h.le

/-- The lexical maximum pair coloring sending each `2`-element subset `e` of `V` to its maximum
element `e.1.max' _`. -/
def maxPairColoring (e : {e : Finset V // e.card = 2}) : V :=
  e.val.max' (card_pos.mp (by omega))

/-- Definitional equality for `PaperLib.Finset.maxPairColoring`. -/
lemma maxPairColoring_def (e : {e : Finset V // e.card = 2}) :
    maxPairColoring e = e.val.max' (card_pos.mp (by omega)) := by rfl

/-- Evaluating `PaperLib.Finset.maxPairColoring` on `pairTwo h` (`u < v`) yields `v`. -/
@[simp, grind =]
theorem maxPairColoring_pairTwo {u v : V} (h : u < v) :
    maxPairColoring (pairTwo h) = v := by
  apply le_antisymm
  · refine max'_le _ _ _ fun y hy ↦ ?_
    rcases mem_insert.mp hy with rfl | hy
    · exact h.le
    · rw [mem_singleton.mp hy]
  · exact le_max' _ v (by simp)

private lemma minPairColoring_lt_maxPairColoring (e : {e : Finset V // e.card = 2}) :
    minPairColoring e < maxPairColoring e := by
  obtain ⟨u, v, huv, he⟩ := card_eq_two.mp e.property
  rcases lt_or_gt_of_ne huv with h | h
  · have hp : e = pairTwo h := Subtype.ext he
    rw [hp, minPairColoring_pairTwo, maxPairColoring_pairTwo]; exact h
  · have hp : e = pairTwo h := Subtype.ext (he.trans (pair_comm u v))
    rw [hp, minPairColoring_pairTwo, maxPairColoring_pairTwo]; exact h

private lemma pairTwo_min_max (e : {e : Finset V // e.card = 2}) :
    pairTwo (minPairColoring_lt_maxPairColoring e) = e := by
  obtain ⟨u, v, huv, he⟩ := card_eq_two.mp e.property
  rcases lt_or_gt_of_ne huv with h | h
  · have hp : e = pairTwo h := Subtype.ext he
    subst hp; simp
  · have hp : e = pairTwo h := Subtype.ext (he.trans (pair_comm u v))
    subst hp; simp

/-- Canonical bijection between `{e : Finset V // e.card = 2}` on a linearly ordered type `V` and
the edge set `(⊤ : SimpleGraph V).edgeSet` of the complete simple graph on `V`. -/
def pairTwoEquivTopEdgeSet : {e : Finset V // e.card = 2} ≃ (⊤ : SimpleGraph V).edgeSet where
  toFun e := ⟨s(minPairColoring e, maxPairColoring e),
    by simpa using (minPairColoring_lt_maxPairColoring e).ne⟩
  invFun e := ⟨Sym2.lift ⟨fun x y ↦ ({x, y} : Finset V), fun x y ↦ pair_comm x y⟩ e.val, by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.inductionOn with
    | mk x y => exact card_pair (by simpa using hs)⟩
  left_inv e := by
    conv_rhs => rw [← pairTwo_min_max e]
    set h := minPairColoring_lt_maxPairColoring e
    ext x
    simp [pairTwo]
  right_inv e := by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.inductionOn with
    | mk x y =>
      apply Subtype.ext
      have hxy : x ≠ y := by simpa using hs
      rcases lt_or_gt_of_ne hxy with h | h
      · change s(minPairColoring (pairTwo h), maxPairColoring (pairTwo h)) = s(x, y)
        simp
      · have hp : (⟨{x, y}, card_pair hxy⟩ : {e : Finset V // e.card = 2}) = pairTwo h :=
          Subtype.ext (pair_comm x y)
        change s(minPairColoring ⟨{x, y}, card_pair hxy⟩,
          maxPairColoring ⟨{x, y}, card_pair hxy⟩) = s(x, y)
        rw [hp, minPairColoring_pairTwo, maxPairColoring_pairTwo, Sym2.eq_swap]

/-- Definitional formula for `PaperLib.Finset.pairTwoEquivTopEdgeSet`. -/
lemma pairTwoEquivTopEdgeSet_def (e : {e : Finset V // e.card = 2}) :
    pairTwoEquivTopEdgeSet e = ⟨s(minPairColoring e, maxPairColoring e),
      by simpa using (minPairColoring_lt_maxPairColoring e).ne⟩ := by rfl

/-- Evaluating `PaperLib.Finset.pairTwoEquivTopEdgeSet` on `pairTwo h` (`u < v`) yields
`s(u, v)`. -/
@[simp, grind =]
lemma pairTwoEquivTopEdgeSet_pairTwo {u v : V} (h : u < v) :
    pairTwoEquivTopEdgeSet (pairTwo h) = ⟨s(u, v), by simpa using h.ne⟩ := by
  ext; simp [pairTwoEquivTopEdgeSet]

/-- The lexical coloring `PaperLib.Finset.minPairColoring` satisfies
`PaperLib.Finset.IsMinColoredPairSet` on every finite subset `M : Finset V`. -/
theorem isMinColoredPairSet_minPairColoring (M : Finset V) :
    IsMinColoredPairSet (minPairColoring (V := V)) M := by
  intro _ _ _ _ _ _ _ _ h₁ h₂
  simp

/-- The lexical coloring `PaperLib.Finset.maxPairColoring` satisfies
`PaperLib.Finset.IsMaxColoredPairSet` on every finite subset `M : Finset V`. -/
theorem isMaxColoredPairSet_maxPairColoring (M : Finset V) :
    IsMaxColoredPairSet (maxPairColoring (V := V)) M := by
  intro _ _ _ _ _ _ _ _ h₁ h₂
  simp

private lemma exists_three_lt_of_three_le_card {M : Finset V} (hM : 3 ≤ M.card) :
    ∃ a b c : V, a ∈ M ∧ b ∈ M ∧ c ∈ M ∧ a < b ∧ b < c := by
  let emb := M.orderEmbOfFin rfl
  refine ⟨emb ⟨0, by omega⟩, emb ⟨1, by omega⟩, emb ⟨2, by omega⟩,
    orderEmbOfFin_mem M rfl _, orderEmbOfFin_mem M rfl _, orderEmbOfFin_mem M rfl _,
    emb.strictMono (Fin.mk_lt_mk.mpr (by omega)), emb.strictMono (Fin.mk_lt_mk.mpr (by omega))⟩

/-- On any finite subset `M` with `3 ≤ M.card`, `PaperLib.Finset.minPairColoring` is not
monochromatic. -/
theorem not_isMonoPairSet_minPairColoring {M : Finset V} (hM : 3 ≤ M.card) :
    ¬ IsMonoPairSet (minPairColoring (V := V)) M := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hbc⟩ := exists_three_lt_of_three_le_card hM
  intro hmono
  have heq := hmono ha hb hb hc hab hbc
  simp only [minPairColoring_pairTwo] at heq
  exact hab.ne heq

/-- On any finite subset `M` with `3 ≤ M.card`, `PaperLib.Finset.minPairColoring` is not
rainbow. -/
theorem not_isRainbowPairSet_minPairColoring {M : Finset V} (hM : 3 ≤ M.card) :
    ¬ IsRainbowPairSet (minPairColoring (V := V)) M := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hbc⟩ := exists_three_lt_of_three_le_card hM
  intro hrain
  have hac : a < c := hab.trans hbc
  have hiff := hrain ha hb ha hc hab hac
  simp only [minPairColoring_pairTwo, true_iff, true_and] at hiff
  exact hbc.ne hiff

/-- On any finite subset `M` with `3 ≤ M.card`, `PaperLib.Finset.maxPairColoring` is not
monochromatic. -/
theorem not_isMonoPairSet_maxPairColoring {M : Finset V} (hM : 3 ≤ M.card) :
    ¬ IsMonoPairSet (maxPairColoring (V := V)) M := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hbc⟩ := exists_three_lt_of_three_le_card hM
  intro hmono
  have heq := hmono ha hb hb hc hab hbc
  simp only [maxPairColoring_pairTwo] at heq
  exact hbc.ne heq

/-- On any finite subset `M` with `3 ≤ M.card`, `PaperLib.Finset.maxPairColoring` is not
rainbow. -/
theorem not_isRainbowPairSet_maxPairColoring {M : Finset V} (hM : 3 ≤ M.card) :
    ¬ IsRainbowPairSet (maxPairColoring (V := V)) M := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hbc⟩ := exists_three_lt_of_three_le_card hM
  intro hrain
  have hac : a < c := hab.trans hbc
  have hiff := hrain ha hc hb hc hac hbc
  simp only [maxPairColoring_pairTwo, true_iff, and_true] at hiff
  exact hab.ne hiff

end Patterns

end PaperLib.Finset

/-! ### 2. The Erdős–Rado Canonization Theorem for Graphs -/

namespace PaperLib.Nat

section ErdosRadoTheorem

/-- The Erdős–Rado graph canonization arrow predicate `n → (m)²_can`: every coloring
`Δ : {e : Finset (Fin n) // e.card = 2} → ℕ` of the `2`-element subsets of `Fin n` admits an
`m`-element subset `M : Finset (Fin n)` satisfying `PaperLib.Finset.IsCanonicalPairSet Δ M`. -/
def IsErdosRadoGraph (n m : ℕ) : Prop :=
  ∀ Δ : {e : Finset (Fin n) // e.card = 2} → ℕ,
    ∃ M : Finset (Fin n), M.card = m ∧ PaperLib.Finset.IsCanonicalPairSet Δ M

/-- Definitional equality for `PaperLib.Nat.IsErdosRadoGraph`. -/
lemma isErdosRadoGraph_def (n m : ℕ) :
    IsErdosRadoGraph n m =
      (∀ Δ : {e : Finset (Fin n) // e.card = 2} → ℕ,
        ∃ M : Finset (Fin n), M.card = m ∧ PaperLib.Finset.IsCanonicalPairSet Δ M) := by rfl

/-- Characterization of `PaperLib.Nat.IsErdosRadoGraph`. -/
@[grind =]
lemma isErdosRadoGraph_iff {n m : ℕ} :
    IsErdosRadoGraph n m ↔
      ∀ Δ : {e : Finset (Fin n) // e.card = 2} → ℕ,
        ∃ M : Finset (Fin n), M.card = m ∧ PaperLib.Finset.IsCanonicalPairSet Δ M := by rfl

/-- Upward monotonicity of `PaperLib.Nat.IsErdosRadoGraph` in the ambient vertex count `n`. -/
theorem IsErdosRadoGraph.mono_left {n n' m : ℕ} (h : IsErdosRadoGraph n m) (hle : n ≤ n') :
    IsErdosRadoGraph n' m := by
  intro Δ
  let emb : Fin n ↪o Fin n' := Fin.castLEOrderEmb hle
  obtain ⟨M, hMcard, hMcan⟩ :=
    h fun e ↦ Δ ⟨e.val.map emb.toEmbedding, (_root_.Finset.card_map _).trans e.property⟩
  exact ⟨M.map emb.toEmbedding, (_root_.Finset.card_map _).trans hMcard, hMcan.of_map emb⟩

/-- Downward monotonicity of `PaperLib.Nat.IsErdosRadoGraph` in the target subset size `m`. -/
theorem IsErdosRadoGraph.mono_right {n m m' : ℕ} (h : IsErdosRadoGraph n m) (hle : m' ≤ m) :
    IsErdosRadoGraph n m' := by
  intro Δ
  obtain ⟨M, hMcard, hMcan⟩ := h Δ
  obtain ⟨N, hNM, hNcard⟩ := _root_.Finset.exists_subset_card_eq (hle.trans_eq hMcard.symm)
  exact ⟨N, hNcard, hMcan.subset hNM⟩

/-- Necessary cardinality bound `m ≤ n` whenever `PaperLib.Nat.IsErdosRadoGraph n m` holds. -/
theorem IsErdosRadoGraph.le {n m : ℕ} (h : IsErdosRadoGraph n m) : m ≤ n := by
  obtain ⟨M, hMcard, -⟩ := h (fun _ ↦ 0)
  simpa [← hMcard] using _root_.Finset.card_le_univ M

/-- Polymorphic palette elimination for `PaperLib.Nat.IsErdosRadoGraph`: if
`IsErdosRadoGraph n m` holds, then every pair coloring
`Δ : {e : Finset (Fin n) // e.card = 2} → α` into an arbitrary type `α` admits a canonical
`m`-element subset. -/
theorem IsErdosRadoGraph.exists_isCanonicalPairSet {n m : ℕ} {α : Type*}
    (h : IsErdosRadoGraph n m) (Δ : {e : Finset (Fin n) // e.card = 2} → α) :
    ∃ M : Finset (Fin n), M.card = m ∧ PaperLib.Finset.IsCanonicalPairSet Δ M := by
  let eqv := Fintype.equivFin {e : Finset (Fin n) // e.card = 2}
  let A (e : {e : Finset (Fin n) // e.card = 2}) : Set ℕ :=
    {k : ℕ | ∃ e', (eqv e' : ℕ) = k ∧ Δ e' = Δ e}
  have hAne : ∀ e, (A e).Nonempty := fun e ↦ ⟨(eqv e : ℕ), e, rfl, rfl⟩
  classical
  let Δ' : {e : Finset (Fin n) // e.card = 2} → ℕ := fun e ↦ sInf (A e)
  have heq : ∀ e₁ e₂, Δ' e₁ = Δ' e₂ ↔ Δ e₁ = Δ e₂ := fun e₁ e₂ ↦ by
    refine ⟨fun hs ↦ ?_, fun hd ↦ ?_⟩
    · obtain ⟨e₁', hk₁, hd₁⟩ := _root_.Nat.sInf_mem (hAne e₁)
      obtain ⟨e₂', hk₂, hd₂⟩ := _root_.Nat.sInf_mem (hAne e₂)
      have hkeq : eqv e₁' = eqv e₂' := Fin.ext (hk₁.trans (hs.trans hk₂.symm))
      rw [← hd₁, ← hd₂, eqv.injective hkeq]
    · have hAeq : A e₁ = A e₂ := by ext k; simp only [A, hd]
      simp only [Δ', hAeq]
  obtain ⟨M, hMcard, hMcan⟩ := h Δ'
  exact ⟨M, hMcard, hMcan.congr_eq heq⟩

/-- Universe-polymorphic characterization of `PaperLib.Nat.IsErdosRadoGraph`:
`IsErdosRadoGraph n m` holds if and only if canonical `m`-element subsets exist for pair colorings
into every palette `α`. -/
theorem isErdosRadoGraph_iff_forall_palette.{u} {n m : ℕ} :
    IsErdosRadoGraph n m ↔
      ∀ (α : Type u) (Δ : {e : Finset (Fin n) // e.card = 2} → α),
        ∃ M : Finset (Fin n), M.card = m ∧ PaperLib.Finset.IsCanonicalPairSet Δ M := by
  refine ⟨fun h α Δ ↦ h.exists_isCanonicalPairSet Δ, fun h Δ ↦ ?_⟩
  obtain ⟨M, hMcard, hMcan⟩ := h (ULift.{u} ℕ) (fun e ↦ ULift.up (Δ e))
  refine ⟨M, hMcard, hMcan.congr_eq fun e₁ e₂ ↦ ?_⟩
  exact ⟨congrArg ULift.down, congrArg ULift.up⟩

private def finOrderIsoIcc (n : ℕ) : Fin n ≃o ↥(_root_.Finset.Icc 1 n) where
  toFun i := ⟨i.val + 1, _root_.Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  invFun x := ⟨x.val - 1, by have := _root_.Finset.mem_Icc.mp x.property; omega⟩
  left_inv i := by ext; simp
  right_inv x := by ext; have := (_root_.Finset.mem_Icc.mp x.property).1; simp; omega
  map_rel_iff' := by
    intro i j
    change i.val + 1 ≤ j.val + 1 ↔ i ≤ j
    omega

/-- Equivalence between `PaperLib.Nat.IsErdosRadoGraph n m` on `Fin n` and canonical `m`-subset
forcing on the integer interval `[n] = Finset.Icc 1 n`. -/
theorem isErdosRadoGraph_iff_icc {n m : ℕ} :
    IsErdosRadoGraph n m ↔
      ∀ Δ : {e : Finset ↥(_root_.Finset.Icc 1 n) // e.card = 2} → ℕ,
        ∃ M : Finset ↥(_root_.Finset.Icc 1 n),
          M.card = m ∧ PaperLib.Finset.IsCanonicalPairSet Δ M := by
  let iso := finOrderIsoIcc n
  refine ⟨fun h Δ ↦ ?_, fun h Δ ↦ ?_⟩
  · obtain ⟨M, hMcard, hMcan⟩ := h fun e ↦
      Δ ⟨e.val.map iso.toOrderEmbedding.toEmbedding, (_root_.Finset.card_map _).trans e.property⟩
    exact ⟨M.map iso.toOrderEmbedding.toEmbedding, (_root_.Finset.card_map _).trans hMcard,
      hMcan.of_map iso.toOrderEmbedding⟩
  · obtain ⟨M, hMcard, hMcan⟩ := h fun e ↦
      Δ ⟨e.val.map iso.symm.toOrderEmbedding.toEmbedding,
          (_root_.Finset.card_map _).trans e.property⟩
    exact ⟨M.map iso.symm.toOrderEmbedding.toEmbedding, (_root_.Finset.card_map _).trans hMcard,
      hMcan.of_map iso.symm.toOrderEmbedding⟩

/-- Equivalence between `PaperLib.Nat.IsErdosRadoGraph n m` and canonical `m`-subset forcing for
`ℕ`-valued edge labelings of the complete graph `⊤ : SimpleGraph (Fin n)`. -/
theorem isErdosRadoGraph_iff_edgeLabeling {n m : ℕ} :
    IsErdosRadoGraph n m ↔
      ∀ C : (⊤ : SimpleGraph (Fin n)).EdgeLabeling ℕ,
        ∃ M : Finset (Fin n), M.card = m ∧
          PaperLib.Finset.IsCanonicalPairSet
            (fun e ↦ C (PaperLib.Finset.pairTwoEquivTopEdgeSet e)) M := by
  refine ⟨fun h C ↦ h _, fun h Δ ↦ ?_⟩
  obtain ⟨M, hMcard, hMcan⟩ :=
    h (fun s ↦ Δ (PaperLib.Finset.pairTwoEquivTopEdgeSet.symm s))
  refine ⟨M, hMcard, hMcan.congr_eq fun e₁ e₂ ↦ ?_⟩
  simp only [Equiv.symm_apply_apply]

private abbrev E4 := {p : Fin 4 × Fin 4 // p.1 < p.2}

private def e01 : E4 := ⟨(0, 1), by decide⟩

private def e02 : E4 := ⟨(0, 2), by decide⟩

private def e03 : E4 := ⟨(0, 3), by decide⟩

private def e12 : E4 := ⟨(1, 2), by decide⟩

private def e13 : E4 := ⟨(1, 3), by decide⟩

private def e23 : E4 := ⟨(2, 3), by decide⟩

private lemma e4_cases (p : E4) :
    p = e01 ∨ p = e02 ∨ p = e03 ∨ p = e12 ∨ p = e13 ∨ p = e23 := by
  rcases p with ⟨⟨i, j⟩, hij⟩
  fin_cases i <;> fin_cases j
  all_goals first
    | exact ( absurd hij (by decide) )
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private def vec4 {α : Type*} (i₀ i₁ i₂ i₃ : α) : Fin 4 → α
  | ⟨0, _⟩ => i₀
  | ⟨1, _⟩ => i₁
  | ⟨2, _⟩ => i₂
  | ⟨3, _⟩ => i₃

private lemma strictMono_vec4 {α : Type*} [Preorder α] {i₀ i₁ i₂ i₃ : α}
    (h01 : i₀ < i₁) (h12 : i₁ < i₂) (h23 : i₂ < i₃) :
    StrictMono (vec4 i₀ i₁ i₂ i₃) := by
  intro a b hab
  fin_cases a <;> fin_cases b
  all_goals first
    | exact absurd hab (by decide)
    | exact h01
    | exact h01.trans h12
    | exact (h01.trans h12).trans h23
    | exact h12
    | exact h12.trans h23
    | exact h23

private lemma e4_endpoint_imp (R : E4 → E4 → Prop) (C8 : Fin 8 → Fin 8 → ℕ)
    (htrans : ∀ (i₀ i₁ i₂ i₃ : Fin 8), i₀ < i₁ → i₁ < i₂ → i₂ < i₃ → ∀ p₁ p₂ : E4,
      R p₁ p₂ ↔ C8 (vec4 i₀ i₁ i₂ i₃ p₁.val.1) (vec4 i₀ i₁ i₂ i₃ p₁.val.2) =
        C8 (vec4 i₀ i₁ i₂ i₃ p₂.val.1) (vec4 i₀ i₁ i₂ i₃ p₂.val.2)) :
    (∀ p₁ p₂ : E4, R p₁ p₂ → p₁.val.1 ≠ p₂.val.1 → R e13 e23) ∧
      (∀ p₁ p₂ : E4, R p₁ p₂ → p₁.val.2 ≠ p₂.val.2 → R e01 e02) := by
  have h0123 := htrans 0 1 2 3 (by decide) (by decide) (by decide)
  have hsymm : ∀ {p₁ p₂ : E4}, R p₁ p₂ → R p₂ p₁ :=
    fun {p₁ p₂} h ↦ (h0123 p₂ p₁).mpr ((h0123 p₁ p₂).mp h).symm
  have h12_13_to_min : R e12 e13 → R e01 e02 := fun h ↦
    (htrans 1 2 3 4 (by decide) (by decide) (by decide) e01 e02).mpr ((h0123 e12 e13).mp h)
  have h02_03_to_min : R e02 e03 → R e01 e02 := fun h ↦ by
    have hc1 : C8 0 2 = C8 0 3 := (h0123 e02 e03).mp h
    have hc2 : C8 0 3 = C8 0 4 := (htrans 0 1 3 4 (by decide) (by decide) (by decide) e02 e03).mp h
    exact (htrans 0 2 4 5 (by decide) (by decide) (by decide) e01 e02).mpr (hc1.trans hc2)
  have h01_03_to_min : R e01 e03 → R e01 e02 := fun h ↦ by
    have hc1 : C8 0 1 = C8 0 3 := (h0123 e01 e03).mp h
    have hc2 : C8 0 1 = C8 0 4 := (htrans 0 1 2 4 (by decide) (by decide) (by decide) e01 e03).mp h
    exact h02_03_to_min
      ((htrans 0 1 3 4 (by decide) (by decide) (by decide) e02 e03).mpr (hc1.symm.trans hc2))
  have h02_12_to_max : R e02 e12 → R e13 e23 := fun h ↦
    (h0123 e13 e23).mpr ((htrans 1 2 3 4 (by decide) (by decide) (by decide) e02 e12).mp h)
  have h03_13_to_max : R e03 e13 → R e13 e23 := fun h ↦ by
    have hc1 : C8 1 5 = C8 2 5 := (htrans 1 2 4 5 (by decide) (by decide) (by decide) e03 e13).mp h
    have hc2 : C8 2 5 = C8 3 5 := (htrans 2 3 4 5 (by decide) (by decide) (by decide) e03 e13).mp h
    exact (htrans 0 1 3 5 (by decide) (by decide) (by decide) e13 e23).mpr (hc1.trans hc2)
  have h03_23_to_max : R e03 e23 → R e13 e23 := fun h ↦ by
    have hc1 : C8 1 5 = C8 4 5 := (htrans 1 3 4 5 (by decide) (by decide) (by decide) e03 e23).mp h
    have hc2 : C8 2 5 = C8 4 5 := (htrans 2 3 4 5 (by decide) (by decide) (by decide) e03 e23).mp h
    exact h03_13_to_max
      ((htrans 1 2 4 5 (by decide) (by decide) (by decide) e03 e13).mpr (hc1.trans hc2.symm))
  have h01_12 : R e01 e12 → R e01 e02 ∧ R e13 e23 := fun h ↦ by
    have ha1 := (htrans 0 1 2 4 (by decide) (by decide) (by decide) e01 e12).mp h
    have ha2 := (htrans 0 1 3 4 (by decide) (by decide) (by decide) e01 e12).mp h
    have hb1 := (htrans 0 2 3 4 (by decide) (by decide) (by decide) e01 e12).mp h
    have hb2 := (htrans 1 2 3 4 (by decide) (by decide) (by decide) e01 e12).mp h
    exact ⟨h12_13_to_min ((h0123 e12 e13).mpr (ha1.symm.trans ha2)),
      h02_12_to_max ((h0123 e02 e12).mpr (hb1.trans hb2.symm))⟩
  have h01_13 : R e01 e13 → R e01 e02 ∧ R e13 e23 := fun h ↦ by
    have ha1 := (h0123 e01 e13).mp h
    have ha2 := (htrans 0 1 2 4 (by decide) (by decide) (by decide) e01 e13).mp h
    have hb1 := (htrans 0 2 3 4 (by decide) (by decide) (by decide) e01 e13).mp h
    have hb2 := (htrans 1 2 3 4 (by decide) (by decide) (by decide) e01 e13).mp h
    exact ⟨h02_03_to_min
        ((htrans 1 2 3 4 (by decide) (by decide) (by decide) e02 e03).mpr (ha1.symm.trans ha2)),
      h02_12_to_max ((h0123 e02 e12).mpr (hb1.trans hb2.symm))⟩
  have h02_23 : R e02 e23 → R e01 e02 ∧ R e13 e23 := fun h ↦ by
    have ha1 := (h0123 e02 e23).mp h
    have ha2 := (htrans 0 1 2 4 (by decide) (by decide) (by decide) e02 e23).mp h
    have hb1 := (htrans 0 1 3 4 (by decide) (by decide) (by decide) e02 e23).mp h
    have hb2 := (htrans 1 2 3 4 (by decide) (by decide) (by decide) e02 e23).mp h
    exact ⟨h12_13_to_min
        ((htrans 1 2 3 4 (by decide) (by decide) (by decide) e12 e13).mpr (ha1.symm.trans ha2)),
      h03_13_to_max ((h0123 e03 e13).mpr (hb1.trans hb2.symm))⟩
  have h12_23 : R e12 e23 → R e01 e02 ∧ R e13 e23 := fun h ↦ by
    have ha1 := (h0123 e12 e23).mp h
    have ha2 := (htrans 0 1 2 4 (by decide) (by decide) (by decide) e12 e23).mp h
    have hb1 := (htrans 0 1 3 4 (by decide) (by decide) (by decide) e12 e23).mp h
    have hb2 := (htrans 0 2 3 4 (by decide) (by decide) (by decide) e12 e23).mp h
    exact ⟨h12_13_to_min
        ((htrans 1 2 3 4 (by decide) (by decide) (by decide) e12 e13).mpr (ha1.symm.trans ha2)),
      (h0123 e13 e23).mpr (hb1.trans hb2.symm)⟩
  have h01_23 : R e01 e23 → R e01 e02 ∧ R e13 e23 := fun h ↦ by
    have ha1 := (h0123 e01 e23).mp h
    have ha2 := (htrans 0 1 2 4 (by decide) (by decide) (by decide) e01 e23).mp h
    have hb2 := (htrans 0 1 3 4 (by decide) (by decide) (by decide) e01 e23).mp h
    exact ⟨h12_13_to_min
        ((htrans 1 2 3 4 (by decide) (by decide) (by decide) e12 e13).mpr (ha1.symm.trans ha2)),
      (htrans 1 2 3 4 (by decide) (by decide) (by decide) e13 e23).mpr (ha2.symm.trans hb2)⟩
  have h02_13 : R e02 e13 → R e01 e02 ∧ R e13 e23 := fun h ↦ by
    have ha1 := (h0123 e02 e13).mp h
    have ha2 := (htrans 0 1 2 4 (by decide) (by decide) (by decide) e02 e13).mp h
    have hb1 := (htrans 0 2 3 4 (by decide) (by decide) (by decide) e02 e13).mp h
    have hb2 := (htrans 1 2 3 4 (by decide) (by decide) (by decide) e02 e13).mp h
    exact ⟨h02_03_to_min
        ((htrans 1 2 3 4 (by decide) (by decide) (by decide) e02 e03).mpr (ha1.symm.trans ha2)),
      h03_13_to_max ((h0123 e03 e13).mpr (hb1.trans hb2.symm))⟩
  have h03_12 : R e03 e12 → R e01 e02 ∧ R e13 e23 := fun h ↦ by
    have ha1 := (h0123 e03 e12).mp h
    have ha2 := (htrans 0 1 2 4 (by decide) (by decide) (by decide) e03 e12).mp h
    have hb1 := (htrans 0 2 3 4 (by decide) (by decide) (by decide) e03 e12).mp h
    have hb2 := (htrans 1 2 3 4 (by decide) (by decide) (by decide) e03 e12).mp h
    exact ⟨h02_03_to_min
        ((htrans 0 1 3 4 (by decide) (by decide) (by decide) e02 e03).mpr (ha1.trans ha2.symm)),
      h03_13_to_max
        ((htrans 0 1 2 4 (by decide) (by decide) (by decide) e03 e13).mpr (hb1.trans hb2.symm))⟩
  refine ⟨fun p₁ p₂ hr hne ↦ ?_, fun p₁ p₂ hr hne ↦ ?_⟩
  · rcases e4_cases p₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases e4_cases p₂ with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hne
      | exact (h01_12 hr).2 | exact (h01_12 (hsymm hr)).2
      | exact (h01_13 hr).2 | exact (h01_13 (hsymm hr)).2
      | exact (h01_23 hr).2 | exact (h01_23 (hsymm hr)).2
      | exact h02_12_to_max hr | exact h02_12_to_max (hsymm hr)
      | exact (h02_13 hr).2 | exact (h02_13 (hsymm hr)).2
      | exact (h02_23 hr).2 | exact (h02_23 (hsymm hr)).2
      | exact (h03_12 hr).2 | exact (h03_12 (hsymm hr)).2
      | exact h03_13_to_max hr | exact h03_13_to_max (hsymm hr)
      | exact h03_23_to_max hr | exact h03_23_to_max (hsymm hr)
      | exact (h12_23 hr).2 | exact (h12_23 (hsymm hr)).2
      | exact hr | exact hsymm hr
  · rcases e4_cases p₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases e4_cases p₂ with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hne
      | exact hr | exact hsymm hr
      | exact h01_03_to_min hr | exact h01_03_to_min (hsymm hr)
      | exact h02_03_to_min hr | exact h02_03_to_min (hsymm hr)
      | exact h12_13_to_min hr | exact h12_13_to_min (hsymm hr)
      | exact (h01_12 hr).1 | exact (h01_12 (hsymm hr)).1
      | exact (h01_13 hr).1 | exact (h01_13 (hsymm hr)).1
      | exact (h01_23 hr).1 | exact (h01_23 (hsymm hr)).1
      | exact (h02_13 hr).1 | exact (h02_13 (hsymm hr)).1
      | exact (h02_23 hr).1 | exact (h02_23 (hsymm hr)).1
      | exact (h03_12 hr).1 | exact (h03_12 (hsymm hr)).1
      | exact (h12_23 hr).1 | exact (h12_23 (hsymm hr)).1

private lemma classify_e4_pattern (R : E4 → E4 → Prop) (C8 : Fin 8 → Fin 8 → ℕ)
    (htrans : ∀ (i₀ i₁ i₂ i₃ : Fin 8), i₀ < i₁ → i₁ < i₂ → i₂ < i₃ → ∀ p₁ p₂ : E4,
      R p₁ p₂ ↔ C8 (vec4 i₀ i₁ i₂ i₃ p₁.val.1) (vec4 i₀ i₁ i₂ i₃ p₁.val.2) =
        C8 (vec4 i₀ i₁ i₂ i₃ p₂.val.1) (vec4 i₀ i₁ i₂ i₃ p₂.val.2)) :
    (∀ p₁ p₂ : E4, R p₁ p₂) ∨
    (∀ p₁ p₂ : E4, R p₁ p₂ ↔ p₁.val.1 = p₂.val.1) ∨
    (∀ p₁ p₂ : E4, R p₁ p₂ ↔ p₁.val.2 = p₂.val.2) ∨
    (∀ p₁ p₂ : E4, R p₁ p₂ ↔ p₁ = p₂) := by
  have h0123 := htrans 0 1 2 3 (by decide) (by decide) (by decide)
  have hrefl : ∀ p : E4, R p p := fun p ↦ (h0123 p p).mpr rfl
  have hsymm : ∀ {p₁ p₂ : E4}, R p₁ p₂ → R p₂ p₁ :=
    fun {p₁ p₂} h ↦ (h0123 p₂ p₁).mpr ((h0123 p₁ p₂).mp h).symm
  have htr : ∀ {p₁ p₂ p₃ : E4}, R p₁ p₂ → R p₂ p₃ → R p₁ p₃ :=
    fun {p₁ p₂ p₃} h₁ h₂ ↦ (h0123 p₁ p₃).mpr (((h0123 p₁ p₂).mp h₁).trans ((h0123 p₂ p₃).mp h₂))
  obtain ⟨hne_min_imp_max, hne_max_imp_min⟩ := e4_endpoint_imp R C8 htrans
  have hall_min : R e01 e02 → ∀ p₁ p₂ : E4, p₁.val.1 = p₂.val.1 → R p₁ p₂ := by
    intro hmin p₁ p₂ heq
    have hc1 := (h0123 e01 e02).mp hmin
    have hc2 := (htrans 0 2 3 4 (by decide) (by decide) (by decide) e01 e02).mp hmin
    have h01_03 : R e01 e03 := (h0123 e01 e03).mpr (hc1.trans hc2)
    have h02_03 : R e02 e03 := htr (hsymm hmin) h01_03
    have h12_13 : R e12 e13 :=
      (h0123 e12 e13).mpr ((htrans 1 2 3 4 (by decide) (by decide) (by decide) e01 e02).mp hmin)
    rcases e4_cases p₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases e4_cases p₂ with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd heq (by decide) | exact hrefl _
      | exact hmin | exact hsymm hmin
      | exact h01_03 | exact hsymm h01_03
      | exact h02_03 | exact hsymm h02_03
      | exact h12_13 | exact hsymm h12_13
  have hall_max : R e13 e23 → ∀ p₁ p₂ : E4, p₁.val.2 = p₂.val.2 → R p₁ p₂ := by
    intro hmax p₁ p₂ heq
    have hc1 := (htrans 0 1 2 4 (by decide) (by decide) (by decide) e13 e23).mp hmax
    have hc2 := (htrans 1 2 3 4 (by decide) (by decide) (by decide) e13 e23).mp hmax
    have h03_23 : R e03 e23 :=
      (htrans 1 2 3 4 (by decide) (by decide) (by decide) e03 e23).mpr (hc1.trans hc2)
    have h03_13 : R e03 e13 := htr h03_23 (hsymm hmax)
    have h02_12 : R e02 e12 :=
      (htrans 1 2 3 4 (by decide) (by decide) (by decide) e02 e12).mpr ((h0123 e13 e23).mp hmax)
    rcases e4_cases p₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases e4_cases p₂ with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd heq (by decide) | exact hrefl _
      | exact hmax | exact hsymm hmax
      | exact h02_12 | exact hsymm h02_12
      | exact h03_13 | exact hsymm h03_13
      | exact h03_23 | exact hsymm h03_23
  by_cases hmin : R e01 e02 <;> by_cases hmax : R e13 e23
  · refine Or.inl fun p₁ p₂ ↦ ?_
    have hto03 : ∀ p : E4, R p e03 := fun p ↦ by
      rcases e4_cases p with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hall_min hmin e01 e03 rfl
      · exact hall_min hmin e02 e03 rfl
      · exact hrefl e03
      · exact htr (hall_min hmin e12 e13 rfl) (hall_max hmax e13 e03 rfl)
      · exact hall_max hmax e13 e03 rfl
      · exact hall_max hmax e23 e03 rfl
    exact htr (hto03 p₁) (hsymm (hto03 p₂))
  · exact Or.inr <| Or.inl fun p₁ p₂ ↦
      ⟨fun hr ↦ by_contra fun hne ↦ hmax (hne_min_imp_max p₁ p₂ hr hne), hall_min hmin p₁ p₂⟩
  · exact Or.inr <| Or.inr <| Or.inl fun p₁ p₂ ↦
      ⟨fun hr ↦ by_contra fun hne ↦ hmin (hne_max_imp_min p₁ p₂ hr hne), hall_max hmax p₁ p₂⟩
  · refine Or.inr <| Or.inr <| Or.inr fun p₁ p₂ ↦ ⟨fun hr ↦ ?_, fun h ↦ h ▸ hrefl p₁⟩
    apply Subtype.ext; apply Prod.ext
    · exact by_contra fun hne ↦ hmax (hne_min_imp_max p₁ p₂ hr hne)
    · exact by_contra fun hne ↦ hmin (hne_max_imp_min p₁ p₂ hr hne)

private lemma orderEmbOfFin_map_eq {V : Type*} [LinearOrder V] {k : ℕ} (g : Fin k ↪o V) :
    (_root_.Finset.univ.map g.toEmbedding).orderEmbOfFin (by simp) = g := by
  ext x
  exact congrFun (_root_.Finset.orderEmbOfFin_unique (by simp)
    (fun i ↦ _root_.Finset.mem_map_of_mem g.toEmbedding (_root_.Finset.mem_univ i))
    g.strictMono).symm x

private lemma exists_four_superset_in {V : Type*} {S : Finset V}
    (hS : 4 ≤ S.card) {u₁ v₁ u₂ v₂ : V}
    (hu₁ : u₁ ∈ S) (hv₁ : v₁ ∈ S) (hu₂ : u₂ ∈ S) (hv₂ : v₂ ∈ S) :
    ∃ Q : Finset V, Q.card = 4 ∧ Q ⊆ S ∧ u₁ ∈ Q ∧ v₁ ∈ Q ∧ u₂ ∈ Q ∧ v₂ ∈ Q := by
  classical
  let T : Finset V := {u₁, v₁, u₂, v₂}
  have hTS : T ⊆ S :=
    _root_.Finset.insert_subset hu₁ (_root_.Finset.insert_subset hv₁
      (_root_.Finset.insert_subset hu₂ (_root_.Finset.singleton_subset_iff.mpr hv₂)))
  have hTcard : T.card ≤ 4 := by
    calc T.card
        ≤ ({v₁, u₂, v₂} : Finset V).card + 1 := _root_.Finset.card_insert_le _ _
      _ ≤ ({u₂, v₂} : Finset V).card + 1 + 1 := by
          gcongr; exact _root_.Finset.card_insert_le _ _
      _ ≤ ({v₂} : Finset V).card + 1 + 1 + 1 := by
          gcongr; exact _root_.Finset.card_insert_le _ _
      _ = 4 := by simp
  have hsdiff : 4 - T.card ≤ (S \ T).card := by
    have hadd := _root_.Finset.card_sdiff_add_card_eq_card hTS
    omega
  obtain ⟨U, hUS, hUcard⟩ := _root_.Finset.exists_subset_card_eq hsdiff
  have hdisj : Disjoint T U :=
    _root_.Finset.disjoint_left.mpr fun _ hxT hxU ↦ (_root_.Finset.mem_sdiff.mp (hUS hxU)).2 hxT
  refine ⟨T ∪ U, ?_, _root_.Finset.union_subset hTS (hUS.trans _root_.Finset.sdiff_subset), ?_⟩
  · rw [_root_.Finset.card_union_of_disjoint hdisj, hUcard]; omega
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> exact _root_.Finset.mem_union_left U (by simp [T])

/-- **The Erdős–Rado Canonization Theorem for Graphs.** For every target cardinality `m : ℕ`,
there exists a positive integer `n ≥ 1` such that `PaperLib.Nat.IsErdosRadoGraph n m` holds. -/
theorem exists_isErdosRadoGraph (m : ℕ) : ∃ n : ℕ, 1 ≤ n ∧ IsErdosRadoGraph n m := by
  let κ := E4 → E4 → Bool
  let k := max m 8
  obtain ⟨N₀, hN₀⟩ := _root_.Finset.exists_isHypergraphRamsey 4 (fun _ : κ ↦ k)
  let n := max N₀ 1
  have hn_pos : 1 ≤ n := le_max_right N₀ 1
  have hRamsey : _root_.Finset.IsHypergraphRamsey 4 (Fin n) (fun _ : κ ↦ k) :=
    hN₀.of_embedding (Fin.castLEEmb (le_max_left N₀ 1))
  refine ⟨n, hn_pos, fun Δ ↦ ?_⟩
  let pat : {Q : Finset (Fin n) // Q.card = 4} → κ := fun Q p₁ p₂ ↦
    let emb := Q.val.orderEmbOfFin Q.property
    decide (Δ (PaperLib.Finset.pairTwo (emb.strictMono p₁.property)) =
      Δ (PaperLib.Finset.pairTwo (emb.strictMono p₂.property)))
  obtain ⟨P, S, hScard, hSmono⟩ := _root_.Finset.isHypergraphRamsey_iff.mp hRamsey pat
  let R : E4 → E4 → Prop := fun p₁ p₂ ↦ P p₁ p₂ = true
  have hpat_emb : ∀ (g : Fin 4 ↪o Fin n), (∀ x, g x ∈ S) → ∀ p₁ p₂ : E4,
      R p₁ p₂ ↔ Δ (PaperLib.Finset.pairTwo (g.strictMono p₁.property)) =
        Δ (PaperLib.Finset.pairTwo (g.strictMono p₂.property)) := by
    intro g hg p₁ p₂
    let Q : Finset (Fin n) := _root_.Finset.univ.map g.toEmbedding
    have hQcard : Q.card = 4 := by simp [Q]
    have hQsub : Q ⊆ S := by
      intro y hy
      obtain ⟨x, -, rfl⟩ := _root_.Finset.mem_map.mp hy
      exact hg x
    have hPQ : pat ⟨Q, hQcard⟩ = P := _root_.Finset.isUniformMono_iff.mp hSmono Q hQcard hQsub
    have heq := congrFun (congrFun hPQ p₁) p₂
    have hemb : Q.orderEmbOfFin hQcard = g := orderEmbOfFin_map_eq g
    dsimp only [pat, R] at heq ⊢
    rw [← heq]
    simp only [hemb, decide_eq_true_eq]
  have hk8 : 8 ≤ S.card := (le_max_right m 8).trans_eq hScard.symm
  let f8 : Fin 8 ↪o Fin n := (Fin.castLEOrderEmb hk8).trans (S.orderEmbOfFin rfl)
  have hf8_mem : ∀ x : Fin 8, f8 x ∈ S := fun x ↦ _root_.Finset.orderEmbOfFin_mem S rfl _
  let C8 (a b : Fin 8) : ℕ :=
    if h : a < b then Δ (PaperLib.Finset.pairTwo (f8.strictMono h)) else 0
  have htrans : ∀ (i₀ i₁ i₂ i₃ : Fin 8), i₀ < i₁ → i₁ < i₂ → i₂ < i₃ → ∀ p₁ p₂ : E4,
      R p₁ p₂ ↔ C8 (vec4 i₀ i₁ i₂ i₃ p₁.val.1) (vec4 i₀ i₁ i₂ i₃ p₁.val.2) =
        C8 (vec4 i₀ i₁ i₂ i₃ p₂.val.1) (vec4 i₀ i₁ i₂ i₃ p₂.val.2) := by
    intro i₀ i₁ i₂ i₃ h01 h12 h23 p₁ p₂
    let g4 : Fin 4 ↪o Fin 8 := OrderEmbedding.ofStrictMono
      (vec4 i₀ i₁ i₂ i₃) (strictMono_vec4 h01 h12 h23)
    let gf8 : Fin 4 ↪o Fin n := g4.trans f8
    have hiff := hpat_emb gf8 (fun x ↦ hf8_mem (g4 x)) p₁ p₂
    have hc₁ : C8 (vec4 i₀ i₁ i₂ i₃ p₁.val.1) (vec4 i₀ i₁ i₂ i₃ p₁.val.2) =
        Δ (PaperLib.Finset.pairTwo (gf8.strictMono p₁.property)) := by
      change (if h : g4 p₁.val.1 < g4 p₁.val.2 then
        Δ (PaperLib.Finset.pairTwo (f8.strictMono h)) else 0) = _
      split_ifs with h
      · rfl
      · exact absurd (g4.strictMono p₁.property) h
    have hc₂ : C8 (vec4 i₀ i₁ i₂ i₃ p₂.val.1) (vec4 i₀ i₁ i₂ i₃ p₂.val.2) =
        Δ (PaperLib.Finset.pairTwo (gf8.strictMono p₂.property)) := by
      change (if h : g4 p₂.val.1 < g4 p₂.val.2 then
        Δ (PaperLib.Finset.pairTwo (f8.strictMono h)) else 0) = _
      split_ifs with h
      · rfl
      · exact absurd (g4.strictMono p₂.property) h
    rw [hc₁, hc₂]
    exact hiff
  -- Transfer the classified 4-vertex pattern to every pair of edges in `S`
  have hS_rel : ∀ ⦃u₁ v₁ u₂ v₂ : Fin n⦄, u₁ ∈ S → v₁ ∈ S → u₂ ∈ S → v₂ ∈ S →
      (h₁ : u₁ < v₁) → (h₂ : u₂ < v₂) →
      ∃ (p₁ p₂ : E4),
        (Δ (PaperLib.Finset.pairTwo h₁) = Δ (PaperLib.Finset.pairTwo h₂) ↔ R p₁ p₂) ∧
        (p₁.val.1 = p₂.val.1 ↔ u₁ = u₂) ∧ (p₁.val.2 = p₂.val.2 ↔ v₁ = v₂) := by
    intro u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ h₁ h₂
    obtain ⟨Q, hQcard, hQsub, hQu₁, hQv₁, hQu₂, hQv₂⟩ :=
      exists_four_superset_in (by omega) hu₁ hv₁ hu₂ hv₂
    let emb : Fin 4 ↪o Fin n := Q.orderEmbOfFin hQcard
    have hrange : Set.range emb = (Q : Set (Fin n)) :=
      _root_.Finset.range_orderEmbOfFin Q hQcard
    obtain ⟨i₁, hi₁⟩ := hrange.symm.subset hQu₁
    obtain ⟨j₁, hj₁⟩ := hrange.symm.subset hQv₁
    obtain ⟨i₂, hi₂⟩ := hrange.symm.subset hQu₂
    obtain ⟨j₂, hj₂⟩ := hrange.symm.subset hQv₂
    have hij₁ : i₁ < j₁ := emb.lt_iff_lt.mp (by simpa only [hi₁, hj₁] using h₁)
    have hij₂ : i₂ < j₂ := emb.lt_iff_lt.mp (by simpa only [hi₂, hj₂] using h₂)
    let p₁ : E4 := ⟨(i₁, j₁), hij₁⟩
    let p₂ : E4 := ⟨(i₂, j₂), hij₂⟩
    have hp₁ : PaperLib.Finset.pairTwo (emb.strictMono hij₁) = PaperLib.Finset.pairTwo h₁ :=
      (PaperLib.Finset.pairTwo_eq_iff _ _).mpr ⟨hi₁, hj₁⟩
    have hp₂ : PaperLib.Finset.pairTwo (emb.strictMono hij₂) = PaperLib.Finset.pairTwo h₂ :=
      (PaperLib.Finset.pairTwo_eq_iff _ _).mpr ⟨hi₂, hj₂⟩
    have hPQ := hpat_emb emb (fun x ↦ hQsub (_root_.Finset.orderEmbOfFin_mem Q hQcard x)) p₁ p₂
    refine ⟨p₁, p₂, ?_, ?_, ?_⟩
    · rw [← hp₁, ← hp₂]; exact hPQ.symm
    · simp only [p₁, p₂, ← hi₁, ← hi₂, emb.eq_iff_eq]
    · simp only [p₁, p₂, ← hj₁, ← hj₂, emb.eq_iff_eq]
  have hScan : PaperLib.Finset.IsCanonicalPairSet Δ S := by
    rcases classify_e4_pattern R C8 htrans with hmono | hmin | hmax | hrain
    · refine Or.inl fun u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ h₁ h₂ ↦ ?_
      obtain ⟨p₁, p₂, hR, -, -⟩ := hS_rel hu₁ hv₁ hu₂ hv₂ h₁ h₂
      exact hR.mpr (hmono p₁ p₂)
    · refine Or.inr <| Or.inl fun u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ h₁ h₂ ↦ ?_
      obtain ⟨p₁, p₂, hR, hfst, -⟩ := hS_rel hu₁ hv₁ hu₂ hv₂ h₁ h₂
      exact hR.trans ((hmin p₁ p₂).trans hfst)
    · refine Or.inr <| Or.inr <| Or.inl fun u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ h₁ h₂ ↦ ?_
      obtain ⟨p₁, p₂, hR, -, hsnd⟩ := hS_rel hu₁ hv₁ hu₂ hv₂ h₁ h₂
      exact hR.trans ((hmax p₁ p₂).trans hsnd)
    · refine Or.inr <| Or.inr <| Or.inr fun u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ h₁ h₂ ↦ ?_
      obtain ⟨p₁, p₂, hR, hfst, hsnd⟩ := hS_rel hu₁ hv₁ hu₂ hv₂ h₁ h₂
      refine hR.trans ((hrain p₁ p₂).trans ?_)
      rw [Subtype.ext_iff, Prod.ext_iff, hfst, hsnd]
  have hmS : m ≤ S.card := (le_max_left m 8).trans_eq hScard.symm
  obtain ⟨M, hMS, hMcard⟩ := _root_.Finset.exists_subset_card_eq hmS
  exact ⟨M, hMcard, hScan.subset hMS⟩

/-- The Erdős–Rado canonical graph Ramsey number $\mathrm{ER}(m)$, defined as the least `n : ℕ`
satisfying `PaperLib.Nat.IsErdosRadoGraph n m`. -/
noncomputable def erdosRadoGraph (m : ℕ) : ℕ :=
  sInf {n : ℕ | IsErdosRadoGraph n m}

/-- Definitional equality for `PaperLib.Nat.erdosRadoGraph`. -/
lemma erdosRadoGraph_def (m : ℕ) :
    erdosRadoGraph m = sInf {n : ℕ | IsErdosRadoGraph n m} := by rfl

/-- Attainment of `PaperLib.Nat.IsErdosRadoGraph` at `PaperLib.Nat.erdosRadoGraph m`. -/
theorem isErdosRadoGraph_erdosRadoGraph (m : ℕ) :
    IsErdosRadoGraph (erdosRadoGraph m) m := by
  obtain ⟨n, -, hn⟩ := exists_isErdosRadoGraph m
  exact _root_.Nat.sInf_mem (s := {n : ℕ | IsErdosRadoGraph n m}) ⟨n, hn⟩

/-- `PaperLib.Nat.erdosRadoGraph m` is the least natural number `n` satisfying
`PaperLib.Nat.IsErdosRadoGraph n m`. -/
theorem isLeast_erdosRadoGraph (m : ℕ) :
    IsLeast {n : ℕ | IsErdosRadoGraph n m} (erdosRadoGraph m) :=
  ⟨isErdosRadoGraph_erdosRadoGraph m, fun _ hn ↦ _root_.Nat.sInf_le hn⟩

/-- Threshold characterization of `PaperLib.Nat.erdosRadoGraph`: `erdosRadoGraph m ≤ n` holds if
and only if `PaperLib.Nat.IsErdosRadoGraph n m` holds. -/
@[simp, grind =]
theorem erdosRadoGraph_le_iff {n m : ℕ} :
    erdosRadoGraph m ≤ n ↔ IsErdosRadoGraph n m :=
  ⟨fun hle ↦ (isErdosRadoGraph_erdosRadoGraph m).mono_left hle, fun hn ↦ _root_.Nat.sInf_le hn⟩

/-- Trivial lower bound `m ≤ erdosRadoGraph m` for all `m : ℕ`. -/
theorem le_erdosRadoGraph (m : ℕ) : m ≤ erdosRadoGraph m :=
  (isErdosRadoGraph_erdosRadoGraph m).le

/-- For `2 ≤ m`, `PaperLib.Nat.erdosRadoGraph m` is the least positive integer `n ≥ 1` satisfying
`PaperLib.Nat.IsErdosRadoGraph n m`. -/
theorem isLeast_pos_erdosRadoGraph {m : ℕ} (hm : 2 ≤ m) :
    IsLeast {n : ℕ | 1 ≤ n ∧ IsErdosRadoGraph n m} (erdosRadoGraph m) := by
  have hle := le_erdosRadoGraph m
  exact ⟨⟨by omega, isErdosRadoGraph_erdosRadoGraph m⟩, fun _ hn ↦ _root_.Nat.sInf_le hn.2⟩

/-- Monotonicity of `PaperLib.Nat.erdosRadoGraph`: if `m₁ ≤ m₂`, then
`erdosRadoGraph m₁ ≤ erdosRadoGraph m₂`. -/
theorem erdosRadoGraph_mono {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    erdosRadoGraph m₁ ≤ erdosRadoGraph m₂ :=
  erdosRadoGraph_le_iff.mpr ((isErdosRadoGraph_erdosRadoGraph m₂).mono_right hle)

/-- Exact base value `PaperLib.Nat.erdosRadoGraph 2 = 2`. -/
@[simp, grind =]
theorem erdosRadoGraph_two : erdosRadoGraph 2 = 2 := by
  apply le_antisymm
  · rw [erdosRadoGraph_le_iff]
    intro Δ
    exact ⟨_root_.Finset.univ, by simp,
      PaperLib.Finset.isCanonicalPairSet_of_card_le_two Δ (by simp)⟩
  · exact le_erdosRadoGraph 2

end ErdosRadoTheorem

end PaperLib.Nat

/-! ### 3. Multicolor Ramsey Comparison and Abbott's Quadratic-Exponent Lower Bound -/

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section AbbottLowerBound

/-- **Multicolor clique Ramsey lower bound for `PaperLib.Nat.erdosRadoGraph`.** For every `3 ≤ m`,
the `(m - 2)`-color diagonal clique Ramsey number `R(m, ..., m)` is at most
`PaperLib.Nat.erdosRadoGraph m`, because any minimum-colored, maximum-colored, or rainbow
`m`-subset uses at least `m - 1 > m - 2` distinct edge colors. -/
theorem multicolorCliqueRamsey_le_erdosRadoGraph {m : ℕ} (hm : 3 ≤ m) :
    multicolorCliqueRamsey (fun _ : Fin (m - 2) ↦ m) ≤ PaperLib.Nat.erdosRadoGraph m := by
  set n := PaperLib.Nat.erdosRadoGraph m
  rw [multicolorCliqueRamsey_le_iff, isEdgeRamsey_iff]
  intro C
  let Δ : {e : Finset (Fin n) // e.card = 2} → ℕ :=
    fun e ↦ (C (PaperLib.Finset.pairTwoEquivTopEdgeSet e)).val
  have hΔ_pair : ∀ {u v : Fin n} (h : u < v),
      Δ (PaperLib.Finset.pairTwo h) = (C.get u v h.ne).val := by
    intro u v h
    simp [Δ, EdgeLabeling.get]
  obtain ⟨M, hMcard, hMcan⟩ := PaperLib.Nat.isErdosRadoGraph_erdosRadoGraph m Δ
  let emb : Fin m ↪o Fin n := M.orderEmbOfFin hMcard
  have hemb_mem : ∀ x : Fin m, emb x ∈ M := fun x ↦ _root_.Finset.orderEmbOfFin_mem M hMcard x
  have hno_star_max :
      ¬ (∀ x y : Fin (m - 1),
        Δ (PaperLib.Finset.pairTwo (emb.strictMono (Fin.mk_lt_mk.mpr (by omega) :
          (⟨x.val, by omega⟩ : Fin m) < ⟨m - 1, by omega⟩))) =
        Δ (PaperLib.Finset.pairTwo (emb.strictMono (Fin.mk_lt_mk.mpr (by omega) :
          (⟨y.val, by omega⟩ : Fin m) < ⟨m - 1, by omega⟩))) →
        emb ⟨x.val, by omega⟩ = emb ⟨y.val, by omega⟩) := by
    intro hstar
    let vmax : Fin n := emb ⟨m - 1, by omega⟩
    have hlt_max : ∀ x : Fin (m - 1), emb ⟨x.val, by omega⟩ < vmax :=
      fun x ↦ emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
    let f : Fin (m - 1) → Fin (m - 2) := fun x ↦ C.get (emb ⟨x.val, by omega⟩) vmax (hlt_max x).ne
    have hfinj : Function.Injective f := by
      intro x y hxy
      have hd : Δ (PaperLib.Finset.pairTwo (hlt_max x)) =
          Δ (PaperLib.Finset.pairTwo (hlt_max y)) := by
        rw [hΔ_pair, hΔ_pair]; exact congrArg Fin.val hxy
      exact Fin.ext (Fin.mk.inj (emb.injective (hstar x y hd)))
    have hcard := Fintype.card_le_of_injective f hfinj
    simp only [Fintype.card_fin] at hcard
    omega
  rcases hMcan with hmono | hmin | hmax | hrain
  · -- Monochromatic `m`-subset yields a monochromatic `K_m`
    let x₀ : Fin m := ⟨0, by omega⟩
    let x₁ : Fin m := ⟨1, by omega⟩
    have h01 : emb x₀ < emb x₁ := emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
    let i : Fin (m - 2) := C.get (emb x₀) (emb x₁) h01.ne
    have hadj_lt : ∀ {x y : Fin m}, x < y → (C.labelGraph i).Adj (emb x) (emb y) := by
      intro x y hxy
      have hlt : emb x < emb y := emb.strictMono hxy
      have heq := hmono (hemb_mem x) (hemb_mem y) (hemb_mem x₀) (hemb_mem x₁) hlt h01
      rw [hΔ_pair hlt, hΔ_pair h01] at heq
      exact (TopEdgeLabeling.labelGraph_adj (emb x) (emb y)).mpr ⟨hlt.ne, Fin.ext heq⟩
    refine ⟨i, ⟨⟨⟨emb, fun {x y} hxy ↦ ?_⟩, emb.injective⟩⟩⟩
    rcases lt_or_gt_of_ne (by simpa using hxy : x ≠ y) with hlt | hgt
    · exact hadj_lt hlt
    · exact (hadj_lt hgt).symm
  · exact (hno_star_max fun x y hd ↦
      (hmin (hemb_mem _) (hemb_mem _) (hemb_mem _) (hemb_mem _) _ _).mp hd).elim
  · -- Max-colored: `m - 1` edges from the minimum vertex have pairwise distinct colors
    let umin : Fin n := emb ⟨0, by omega⟩
    have hgt_min : ∀ x : Fin (m - 1), umin < emb ⟨x.val + 1, by omega⟩ :=
      fun x ↦ emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
    let f : Fin (m - 1) → Fin (m - 2) :=
      fun x ↦ C.get umin (emb ⟨x.val + 1, by omega⟩) (hgt_min x).ne
    have hfinj : Function.Injective f := by
      intro x y hxy
      have hd : Δ (PaperLib.Finset.pairTwo (hgt_min x)) =
          Δ (PaperLib.Finset.pairTwo (hgt_min y)) := by
        rw [hΔ_pair, hΔ_pair]; exact congrArg Fin.val hxy
      have heq := (hmax (hemb_mem _) (hemb_mem _) (hemb_mem _) (hemb_mem _)
        (hgt_min x) (hgt_min y)).mp hd
      have hsucc : x.val + 1 = y.val + 1 := Fin.mk.inj (emb.injective heq)
      exact Fin.ext (by omega)
    have hcard := Fintype.card_le_of_injective f hfinj
    simp only [Fintype.card_fin] at hcard
    omega
  · exact (hno_star_max fun x y hd ↦
      ((hrain (hemb_mem _) (hemb_mem _) (hemb_mem _) (hemb_mem _) _ _).mp hd).1).elim

/-- **Abbott's product coloring step for `SimpleGraph.multicolorCliqueRamsey`.** For finite color
palettes `κ₁` and `κ₂`, if `N₁ < multicolorCliqueRamsey k₁` and `N₂ < multicolorCliqueRamsey k₂`,
then `N₁ * N₂ < multicolorCliqueRamsey (Sum.elim k₁ k₂)`. -/
theorem mul_lt_multicolorCliqueRamsey_sumElim {κ₁ κ₂ : Type*} [Finite κ₁] [Finite κ₂]
    {k₁ : κ₁ → ℕ} {k₂ : κ₂ → ℕ} {N₁ N₂ : ℕ}
    (h₁ : N₁ < multicolorCliqueRamsey k₁) (h₂ : N₂ < multicolorCliqueRamsey k₂) :
    N₁ * N₂ < multicolorCliqueRamsey (Sum.elim k₁ k₂) := by
  rw [lt_multicolorCliqueRamsey_iff] at h₁ h₂ ⊢
  rw [isEdgeRamsey_iff] at h₁ h₂
  push Not at h₁ h₂
  obtain ⟨C₁, hC₁⟩ := h₁
  obtain ⟨C₂, hC₂⟩ := h₂
  suffices hprod : ¬ (⊤ : SimpleGraph (Fin N₁ × Fin N₂)).IsEdgeRamsey
      (fun c : κ₁ ⊕ κ₂ ↦ (⊤ : SimpleGraph (Fin (Sum.elim k₁ k₂ c)))) by
    intro hN
    exact hprod ((Iso.completeGraph finProdFinEquiv.symm).isEdgeRamsey_iff.mp hN)
  rw [isEdgeRamsey_iff]
  push Not
  let label (u v : Fin N₁ × Fin N₂) (huv : (⊤ : SimpleGraph (Fin N₁ × Fin N₂)).Adj u v) :
      κ₁ ⊕ κ₂ :=
    if hfst : u.1 = v.1 then
      Sum.inr (C₂.get u.2 v.2 fun hsnd ↦ huv (Prod.ext hfst hsnd))
    else
      Sum.inl (C₁.get u.1 v.1 hfst)
  have hsymm : ∀ u v huv, label v u huv.symm = label u v huv := by
    intro u v huv
    dsimp only [label]
    split_ifs with hvu huv₁ huv₂
    · exact congrArg Sum.inr (congrArg C₂ (Subtype.ext Sym2.eq_swap))
    · exact (huv₁ hvu.symm).elim
    · exact (hvu huv₂.symm).elim
    · exact congrArg Sum.inl (congrArg C₁ (Subtype.ext Sym2.eq_swap))
  refine ⟨EdgeLabeling.mk label hsymm, ?_⟩
  rintro (i | j)
  · refine ⟨fun g ↦ ?_⟩
    have hproj : ∀ {x y : Fin (k₁ i)}, x ≠ y → (g x).1 ≠ (g y).1 ∧
        (C₁.labelGraph i).Adj (g x).1 (g y).1 := by
      intro x y hxy
      have hadj := g.toHom.map_adj ((top_adj x y).mpr hxy)
      obtain ⟨hne, hget⟩ := (TopEdgeLabeling.labelGraph_adj (g x) (g y)).mp hadj
      rw [EdgeLabeling.get_mk] at hget
      dsimp only [label] at hget
      by_cases hfst : (g x).1 = (g y).1
      · simp only [hfst, ↓reduceDIte] at hget; cases hget
      · simp only [hfst, ↓reduceDIte] at hget
        exact ⟨hfst, (TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨hfst, Sum.inl.inj hget⟩⟩
    exact (hC₁ i).false ⟨⟨fun x ↦ (g x).1, fun {x y} hxy ↦ (hproj hxy).2⟩,
      fun x y hxy ↦ by_contra fun hne ↦ (hproj hne).1 hxy⟩
  · refine ⟨fun g ↦ ?_⟩
    have hproj : ∀ {x y : Fin (k₂ j)}, x ≠ y → (g x).2 ≠ (g y).2 ∧
        (C₂.labelGraph j).Adj (g x).2 (g y).2 := by
      intro x y hxy
      have hadj := g.toHom.map_adj ((top_adj x y).mpr hxy)
      obtain ⟨hne, hget⟩ := (TopEdgeLabeling.labelGraph_adj (g x) (g y)).mp hadj
      rw [EdgeLabeling.get_mk] at hget
      dsimp only [label] at hget
      by_cases hfst : (g x).1 = (g y).1
      · simp only [hfst, ↓reduceDIte] at hget
        have hsnd : (g x).2 ≠ (g y).2 := fun hs ↦ hne (Prod.ext hfst hs)
        exact ⟨hsnd, (TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨hsnd, Sum.inr.inj hget⟩⟩
      · simp only [hfst, ↓reduceDIte] at hget; cases hget
    exact (hC₂ j).false ⟨⟨fun x ↦ (g x).2, fun {x y} hxy ↦ (hproj hxy).2⟩,
      fun x y hxy ↦ by_contra fun hne ↦ (hproj hne).1 hxy⟩

/-- **Abbott's product step for diagonal `Fin q`-indexed clique Ramsey numbers.** If
`N₁ < multicolorCliqueRamsey (fun _ : Fin q₁ ↦ m)` and
`N₂ < multicolorCliqueRamsey (fun _ : Fin q₂ ↦ m)`, then
`N₁ * N₂ < multicolorCliqueRamsey (fun _ : Fin (q₁ + q₂) ↦ m)`. -/
theorem mul_lt_multicolorCliqueRamsey_add {q₁ q₂ m N₁ N₂ : ℕ}
    (h₁ : N₁ < multicolorCliqueRamsey (fun _ : Fin q₁ ↦ m))
    (h₂ : N₂ < multicolorCliqueRamsey (fun _ : Fin q₂ ↦ m)) :
    N₁ * N₂ < multicolorCliqueRamsey (fun _ : Fin (q₁ + q₂) ↦ m) := by
  have hsum := mul_lt_multicolorCliqueRamsey_sumElim h₁ h₂
  have hcomp := multicolorCliqueRamsey_comp_equiv finSumFinEquiv
    (fun _ : Fin (q₁ + q₂) ↦ m)
  have heq : ((fun _ : Fin (q₁ + q₂) ↦ m) ∘ finSumFinEquiv) =
      Sum.elim (fun _ : Fin q₁ ↦ m) (fun _ : Fin q₂ ↦ m) := by
    ext (i | j) <;> rfl
  rwa [← heq, hcomp] at hsum

/-- Palette monotonicity of `SimpleGraph.multicolorCliqueRamsey` along `Fin.castLE`: for `2 ≤ m`
and `q₁ ≤ q₂`, increasing the number of colors from `q₁` to `q₂` does not decrease the diagonal
clique Ramsey number. -/
theorem multicolorCliqueRamsey_mono_colors {q₁ q₂ m : ℕ} (hm : 2 ≤ m) (hq : q₁ ≤ q₂) :
    multicolorCliqueRamsey (fun _ : Fin q₁ ↦ m) ≤
      multicolorCliqueRamsey (fun _ : Fin q₂ ↦ m) := by
  rcases _root_.Nat.eq_zero_or_pos q₁ with rfl | _
  · rw [multicolorCliqueRamsey_isEmpty]
    by_contra! hlt
    have hle1 : multicolorCliqueRamsey (fun _ : Fin q₂ ↦ m) ≤ 1 := by omega
    rw [multicolorCliqueRamsey_le_iff, isEdgeRamsey_iff] at hle1
    have hempty : ∀ _ : (⊤ : SimpleGraph (Fin 1)).edgeSet, False := by
      rintro ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | mk x y => exact he (Subsingleton.elim x y)
    obtain ⟨j, ⟨g⟩⟩ := hle1 (fun e ↦ (hempty e).elim)
    have hcard := Fintype.card_le_of_injective g g.injective
    simp only [Fintype.card_fin] at hcard
    omega
  · rw [multicolorCliqueRamsey_le_iff, isEdgeRamsey_iff]
    intro C₁
    let emb : Fin q₁ → Fin q₂ := Fin.castLE hq
    obtain ⟨j, ⟨g⟩⟩ := isEdgeRamsey_iff.mp
      (isEdgeRamsey_top_multicolorCliqueRamsey (fun _ : Fin q₂ ↦ m)) (C₁.compRight emb)
    let x₀ : Fin m := ⟨0, by omega⟩
    let x₁ : Fin m := ⟨1, by omega⟩
    have hadj := g.toHom.map_adj (by simp [x₀, x₁] : (⊤ : SimpleGraph (Fin m)).Adj x₀ x₁)
    obtain ⟨hne, hget⟩ := (TopEdgeLabeling.labelGraph_adj (g x₀) (g x₁)).mp hadj
    change emb (C₁.get (g x₀) (g x₁) hne) = j at hget
    set i : Fin q₁ := C₁.get (g x₀) (g x₁) hne
    have hlg : (C₁.compRight emb).labelGraph j = C₁.labelGraph i := by
      rw [← hget]
      exact C₁.labelGraph_compRight_of_injective (Fin.castLE_injective hq) i
    exact ⟨i, hlg ▸ ⟨g⟩⟩

private lemma two_pow_lt_multicolorCliqueRamsey_two_mul {m : ℕ} (hm : 3 ≤ m) :
    ∀ t : ℕ, 2 ^ ((m / 2) * t) < multicolorCliqueRamsey (fun _ : Fin (2 * t) ↦ m)
  | 0 => by
    simp only [_root_.Nat.mul_zero, pow_zero]
    rw [multicolorCliqueRamsey_isEmpty]
    decide
  | t + 1 => by
    have ih := two_pow_lt_multicolorCliqueRamsey_two_mul hm t
    have hbase : 2 ^ (m / 2) < multicolorCliqueRamsey (fun _ : Fin 2 ↦ m) := by
      rw [multicolorCliqueRamsey_fin_two]
      exact two_pow_div_two_lt_cliqueRamsey hm
    have hprod := mul_lt_multicolorCliqueRamsey_add ih hbase
    have hexp : 2 ^ ((m / 2) * t) * 2 ^ (m / 2) = 2 ^ ((m / 2) * (t + 1)) := by
      rw [← pow_add, _root_.Nat.mul_succ]
    have hidx : 2 * t + 2 = 2 * (t + 1) := by ring
    rwa [hexp, hidx] at hprod

end AbbottLowerBound

end PaperLib.SimpleGraph

namespace PaperLib.Nat

/-- Explicit quadratic-exponent lower bound on `PaperLib.Nat.erdosRadoGraph`: for every `2 ≤ m`,
`(Real.log 2 / 25) * (m : ℝ) ^ 2 ≤ Real.log (PaperLib.Nat.erdosRadoGraph m : ℝ)`. -/
theorem log_two_div_twentyFive_mul_sq_le_log_erdosRadoGraph {m : ℕ} (hm : 2 ≤ m) :
    Real.log 2 / 25 * (m : ℝ) ^ 2 ≤ Real.log (erdosRadoGraph m : ℝ) := by
  by_cases hm6 : m < 6
  · have hm_sq : (m : ℝ) ^ 2 ≤ 25 := by
      have hm5 : (m : ℝ) ≤ 5 := by exact_mod_cast (by omega : m ≤ 5)
      nlinarith [ sq_nonneg (m : ℝ) ]
    have h2_le : (2 : ℝ) ≤ (erdosRadoGraph m : ℝ) := by
      exact_mod_cast hm.trans (le_erdosRadoGraph m)
    calc Real.log 2 / 25 * (m : ℝ) ^ 2
        ≤ Real.log 2 / 25 * 25 := by gcongr
      _ = Real.log 2 := by ring
      _ ≤ Real.log (erdosRadoGraph m : ℝ) := Real.log_le_log (by norm_num) h2_le
  · push Not at hm6
    set t := (m - 2) / 2
    set E := (m / 2) * t
    have hpow_le : 2 ^ E ≤ erdosRadoGraph m := by
      have h1 := PaperLib.SimpleGraph.two_pow_lt_multicolorCliqueRamsey_two_mul
        (by omega : 3 ≤ m) t
      have h2 := PaperLib.SimpleGraph.multicolorCliqueRamsey_mono_colors (by omega : 2 ≤ m)
        (by omega : 2 * t ≤ m - 2)
      have h3 := PaperLib.SimpleGraph.multicolorCliqueRamsey_le_erdosRadoGraph (by omega : 3 ≤ m)
      exact (h1.trans_le (h2.trans h3)).le
    have hsq_nat : m ^ 2 ≤ 25 * E := by
      have ha : m ≤ 3 * (m / 2) := by omega
      have hb : m ≤ 4 * t := by omega
      calc m ^ 2 = m * m := sq m
        _ ≤ (3 * (m / 2)) * (4 * t) := _root_.Nat.mul_le_mul ha hb
        _ = 12 * E := by ring
        _ ≤ 25 * E := _root_.Nat.mul_le_mul_right E (by decide)
    have hsq_real : (m : ℝ) ^ 2 ≤ 25 * (E : ℝ) := by exact_mod_cast hsq_nat
    have hpow_real : ((2 : ℝ) ^ E) ≤ (erdosRadoGraph m : ℝ) := by exact_mod_cast hpow_le
    calc Real.log 2 / 25 * (m : ℝ) ^ 2
        ≤ Real.log 2 / 25 * (25 * (E : ℝ)) := by gcongr
      _ = (E : ℝ) * Real.log 2 := by ring
      _ = Real.log ((2 : ℝ) ^ E) := (Real.log_pow 2 E).symm
      _ ≤ Real.log (erdosRadoGraph m : ℝ) := Real.log_le_log (by positivity) hpow_real

/-- **Abbott's quadratic-exponent lower bound for Erdős–Rado canonical graph Ramsey numbers.**
There exists an absolute constant `c > 0` such that `c * m^2 ≤ log (ER(m))` for every `2 ≤ m`. -/
theorem exists_quadratic_log_le_erdosRadoGraph :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 2 ≤ m → c * (m : ℝ) ^ 2 ≤ Real.log (erdosRadoGraph m : ℝ) :=
  ⟨Real.log 2 / 25, by positivity,
    fun _ hm ↦ log_two_div_twentyFive_mul_sq_le_log_erdosRadoGraph hm⟩

end PaperLib.Nat

end
