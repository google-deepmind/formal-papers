module

public import Mathlib.Combinatorics.SimpleGraph.VertexCover

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Cardinality-Indexed Vertex Covers and Kernel-Expansion Counting Bound

This module develops finitary counting and structural infrastructure for fixed-cardinality vertex
covers of simple graphs on top of `Mathlib.Combinatorics.SimpleGraph.VertexCover`:

1. **Cardinality-indexed vertex covers (`SimpleGraph.vertexCoversOfCard`)**: the `Finset` of all
   vertex covers of `G` of exact cardinality `m` on a `Fintype` vertex type `V`, together with
   membership characterization, emptiness below `G.vertexCoverNum` or above `Fintype.card V`,
   zero-size evaluation, edgeless-graph powerset evaluation, and graph-order antitonicity.
2. **Natural-valued vertex cover number (`SimpleGraph.vertexCoverNumNat`)**:
   `G.vertexCoverNum.toNat` together with `ℕ∞` coercion bridges (under `G.vertexCoverNum ≠ ⊤`
   or `[Finite V]`), zero characterization, `Finset` cover lower bound, existence of an optimal
   `Finset` cover, the upper bound `Fintype.card V - 1`, monotonicity, isomorphism invariance, and
   complete-graph evaluation.
3. **Neighborhood-expansion kernel (`SimpleGraph.vertexCoverKernel`) and counting upper bound**:
   for a fixed minimum vertex cover `S` of size `τ = G.vertexCoverNumNat` and subset `U ⊆ S`,
   the kernel `U ∪ N_G(S \ U)` is itself a vertex cover (hence of cardinality at least `τ`)
   contained in every vertex cover `C` satisfying `C ∩ S = U`. Summing over the `2 ^ τ` subsets
   `U ⊆ S` yields
   `#(G.vertexCoversOfCard m) ≤ 2 ^ τ * (Fintype.card V - τ).choose (m - τ)` for `τ ≤ m`
   (while `#(G.vertexCoversOfCard m) = 0` for `m < τ`).
4. **Power, minimum-cover, sum, and complete-graph corollaries**: the polynomial/exponential bound
   `2 ^ τ * (|V| - τ) ^ (m - τ)` for `τ ≤ m`, the bound `2 ^ τ` on minimum-size vertex covers,
   interval sums over `m ∈ [τ, k]`, and exact evaluations for `⊥` and `completeGraph V`.
5. **Nontrivial witnesses on `K₂` and `K₃`**: positive and negative vertex-cover witnesses,
   exact sharpness of the upper bound on `completeGraph (Fin 2)` at `m = 1` (`2 = 2 ^ 1 * 1`),
   and exact evaluations on `completeGraph (Fin 3)` (`3` covers of size `2`, `0` of size `1`).

## Main declarations

- `SimpleGraph.vertexCoversOfCard`, `SimpleGraph.vertexCoversOfCard_def`,
  `SimpleGraph.mem_vertexCoversOfCard`, `SimpleGraph.vertexCoversOfCard_eq_empty_of_lt`,
  `SimpleGraph.vertexCoversOfCard_eq_empty_of_card_lt`, `SimpleGraph.vertexCoversOfCard_bot`,
  `SimpleGraph.vertexCoversOfCard_bot_zero`, `SimpleGraph.vertexCoversOfCard_zero_of_ne_bot`,
  `SimpleGraph.vertexCoversOfCard_zero`, `SimpleGraph.vertexCoversOfCard_anti`,
  `SimpleGraph.card_vertexCoversOfCard_anti`, `SimpleGraph.card_vertexCoversOfCard_bot`.
- `SimpleGraph.vertexCoverNumNat`, `SimpleGraph.vertexCoverNumNat_def`,
  `SimpleGraph.coe_vertexCoverNumNat_of_ne_top`, `SimpleGraph.coe_vertexCoverNumNat`,
  `SimpleGraph.vertexCoverNumNat_bot`, `SimpleGraph.vertexCoverNumNat_eq_zero_of_ne_top`,
  `SimpleGraph.vertexCoverNumNat_eq_zero`, `SimpleGraph.vertexCoverNumNat_le_card`,
  `SimpleGraph.exists_finset_isVertexCover_card_eq_vertexCoverNumNat`,
  `SimpleGraph.vertexCoverNumNat_le_card_sub_one`, `SimpleGraph.vertexCoverNumNat_mono`,
  `SimpleGraph.vertexCoverNumNat_congr`, `SimpleGraph.vertexCoverNumNat_top`,
  `SimpleGraph.vertexCoversOfCard_eq_empty_of_lt_vertexCoverNumNat`,
  `SimpleGraph.card_vertexCoversOfCard_eq_zero_of_lt`.
- `SimpleGraph.vertexCoverKernel`, `SimpleGraph.vertexCoverKernel_def`,
  `SimpleGraph.mem_vertexCoverKernel`, `SimpleGraph.subset_vertexCoverKernel`,
  `SimpleGraph.isVertexCover_vertexCoverKernel`, `SimpleGraph.vertexCoverKernel_subset`,
  `SimpleGraph.vertexCoverNumNat_le_card_vertexCoverKernel`,
  `SimpleGraph.card_vertexCoversOfCard_le`.
- `SimpleGraph.card_vertexCoversOfCard_le_two_pow_mul_pow`,
  `SimpleGraph.card_vertexCoversOfCard_vertexCoverNumNat_le`,
  `SimpleGraph.sum_card_vertexCoversOfCard_Icc_le`,
  `SimpleGraph.vertexCoversOfCard_top_of_le`, `SimpleGraph.card_vertexCoversOfCard_top`.
- `SimpleGraph.isVertexCover_completeGraph_fin_two_singleton`,
  `SimpleGraph.not_isVertexCover_completeGraph_fin_two_empty`,
  `SimpleGraph.mem_vertexCoversOfCard_completeGraph_fin_two_singleton`,
  `SimpleGraph.not_mem_vertexCoversOfCard_completeGraph_fin_two_empty`,
  `SimpleGraph.card_vertexCoversOfCard_completeGraph_fin_two_one`,
  `SimpleGraph.card_vertexCoversOfCard_completeGraph_fin_three_two`,
  `SimpleGraph.card_vertexCoversOfCard_completeGraph_fin_three_one`,
  `SimpleGraph.vertexCoverKernel_completeGraph_fin_two_empty`.

## References

* Pat Devlin, Leo Douhovnikoff, *Diametric problem for permutations with the Ulam metric
  (optimal anticodes)*, arXiv:2403.02276 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

variable {V W : Type*}

/-! ### 1. Cardinality-Indexed Vertex Covers -/

section VertexCoversOfCard

variable [Fintype V]

/-- The `Finset` of all vertex covers of `G` having exact cardinality `m`, on a `Fintype` vertex
type `V`. -/
noncomputable def vertexCoversOfCard (G : SimpleGraph V) (m : ℕ) : Finset (Finset V) :=
  @Finset.filter (Finset V) (fun C ↦ G.IsVertexCover (C : Set V) ∧ C.card = m)
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `SimpleGraph.vertexCoversOfCard`. -/
lemma vertexCoversOfCard_def (G : SimpleGraph V) (m : ℕ) :
    G.vertexCoversOfCard m =
      @Finset.filter (Finset V) (fun C ↦ G.IsVertexCover (C : Set V) ∧ C.card = m)
        (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership in `G.vertexCoversOfCard m` holds iff `C` is a vertex cover of `G` of cardinality
`m`. -/
@[simp, grind =]
theorem mem_vertexCoversOfCard {G : SimpleGraph V} {m : ℕ} {C : Finset V} :
    C ∈ G.vertexCoversOfCard m ↔ G.IsVertexCover (C : Set V) ∧ C.card = m := by
  simp [vertexCoversOfCard_def, @Finset.mem_filter _ _ (Classical.decPred _)]

/-- There are no vertex covers of `G` of cardinality `m` strictly below `G.vertexCoverNum`. -/
theorem vertexCoversOfCard_eq_empty_of_lt {G : SimpleGraph V} {m : ℕ}
    (hm : (m : ℕ∞) < G.vertexCoverNum) : G.vertexCoversOfCard m = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro C hC
  rw [mem_vertexCoversOfCard] at hC
  have hle : G.vertexCoverNum ≤ (C : Set V).encard := hC.1.vertexCoverNum_le
  rw [Set.encard_coe_eq_coe_finsetCard, hC.2] at hle
  exact not_lt_of_ge hle hm

/-- There are no vertex covers of `G` of cardinality `m` exceeding `Fintype.card V`. -/
theorem vertexCoversOfCard_eq_empty_of_card_lt (G : SimpleGraph V) {m : ℕ}
    (hm : Fintype.card V < m) : G.vertexCoversOfCard m = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro C hC
  rw [mem_vertexCoversOfCard] at hC
  exact not_lt_of_ge (hC.2 ▸ Finset.card_le_univ C) hm

/-- Every `m`-element subset of `V` is a vertex cover of the edgeless graph `⊥`. -/
@[simp]
theorem vertexCoversOfCard_bot (m : ℕ) :
    (⊥ : SimpleGraph V).vertexCoversOfCard m = Finset.univ.powersetCard m := by
  ext C
  simp

/-- The unique `0`-element vertex cover of `⊥` is `∅`. -/
theorem vertexCoversOfCard_bot_zero : (⊥ : SimpleGraph V).vertexCoversOfCard 0 = {∅} := by
  simp

/-- A graph with at least one edge admits no `0`-element vertex cover. -/
theorem vertexCoversOfCard_zero_of_ne_bot {G : SimpleGraph V} (hG : G ≠ ⊥) :
    G.vertexCoversOfCard 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro C hC
  rw [mem_vertexCoversOfCard] at hC
  rw [Finset.card_eq_zero.mp hC.2, Finset.coe_empty, isVertexCover_empty] at hC
  exact hG hC.1

/-- Evaluation of `G.vertexCoversOfCard 0` as `{∅}` when `G = ⊥` and `∅` otherwise. -/
theorem vertexCoversOfCard_zero (G : SimpleGraph V) :
    G.vertexCoversOfCard 0 =
      @ite (Finset (Finset V)) (G = ⊥) (Classical.propDecidable _) {∅} ∅ := by
  classical
  split_ifs with hG
  · subst hG
    exact vertexCoversOfCard_bot_zero
  · exact vertexCoversOfCard_zero_of_ne_bot hG

/-- Passing to a supergraph `G ≤ G'` shrinks `vertexCoversOfCard m`. -/
theorem vertexCoversOfCard_anti {G G' : SimpleGraph V} (h : G ≤ G') (m : ℕ) :
    G'.vertexCoversOfCard m ⊆ G.vertexCoversOfCard m := by
  intro C hC
  rw [mem_vertexCoversOfCard] at hC ⊢
  exact ⟨fun u v huv ↦ hC.1 (h huv), hC.2⟩

/-- Passing to a supergraph `G ≤ G'` decreases `(G.vertexCoversOfCard m).card`. -/
theorem card_vertexCoversOfCard_anti {G G' : SimpleGraph V} (h : G ≤ G') (m : ℕ) :
    (G'.vertexCoversOfCard m).card ≤ (G.vertexCoversOfCard m).card :=
  Finset.card_le_card (vertexCoversOfCard_anti h m)

/-- The edgeless graph `⊥` on `V` has `(Fintype.card V).choose m` vertex covers of size `m`. -/
theorem card_vertexCoversOfCard_bot (m : ℕ) :
    ((⊥ : SimpleGraph V).vertexCoversOfCard m).card = (Fintype.card V).choose m := by
  simp

end VertexCoversOfCard

/-! ### 2. Natural-Valued Vertex Cover Number -/

section VertexCoverNumNat

/-- The natural-valued vertex cover number `G.vertexCoverNum.toNat` of a simple graph `G`. On
finite vertex types, `(G.vertexCoverNumNat : ℕ∞) = G.vertexCoverNum`. -/
noncomputable def vertexCoverNumNat (G : SimpleGraph V) : ℕ :=
  G.vertexCoverNum.toNat

/-- Definitional expansion of `SimpleGraph.vertexCoverNumNat`. -/
lemma vertexCoverNumNat_def (G : SimpleGraph V) :
    G.vertexCoverNumNat = G.vertexCoverNum.toNat :=
  rfl

/-- Casting `G.vertexCoverNumNat` to `ℕ∞` recovers `G.vertexCoverNum` whenever
`G.vertexCoverNum ≠ ⊤`. -/
theorem coe_vertexCoverNumNat_of_ne_top {G : SimpleGraph V} (h : G.vertexCoverNum ≠ ⊤) :
    (G.vertexCoverNumNat : ℕ∞) = G.vertexCoverNum :=
  ENat.natCast_toNat h

/-- On a finite vertex type `V`, casting `G.vertexCoverNumNat` to `ℕ∞` recovers
`G.vertexCoverNum`. -/
@[simp, grind =]
theorem coe_vertexCoverNumNat [Finite V] (G : SimpleGraph V) :
    (G.vertexCoverNumNat : ℕ∞) = G.vertexCoverNum :=
  coe_vertexCoverNumNat_of_ne_top vertexCoverNum_ne_top_of_finite

/-- The edgeless graph `⊥` has `vertexCoverNumNat` equal to `0`. -/
@[simp, grind =]
theorem vertexCoverNumNat_bot : (⊥ : SimpleGraph V).vertexCoverNumNat = 0 := by
  simp [vertexCoverNumNat_def]

/-- Whenever `G.vertexCoverNum ≠ ⊤`, `G.vertexCoverNumNat = 0` iff `G = ⊥`. -/
theorem vertexCoverNumNat_eq_zero_of_ne_top {G : SimpleGraph V} (h : G.vertexCoverNum ≠ ⊤) :
    G.vertexCoverNumNat = 0 ↔ G = ⊥ := by
  rw [← Nat.cast_eq_zero (R := ℕ∞), coe_vertexCoverNumNat_of_ne_top h, vertexCoverNum_eq_zero]

/-- On a finite vertex type `V`, `G.vertexCoverNumNat = 0` iff `G = ⊥`. -/
theorem vertexCoverNumNat_eq_zero [Finite V] {G : SimpleGraph V} :
    G.vertexCoverNumNat = 0 ↔ G = ⊥ :=
  vertexCoverNumNat_eq_zero_of_ne_top vertexCoverNum_ne_top_of_finite

/-- Every finite `Finset` vertex cover `C` of `G` has cardinality at least
`G.vertexCoverNumNat`. -/
theorem vertexCoverNumNat_le_card {G : SimpleGraph V} {C : Finset V}
    (hC : G.IsVertexCover (C : Set V)) : G.vertexCoverNumNat ≤ C.card := by
  have hle : G.vertexCoverNum ≤ (C.card : ℕ∞) := by
    simpa [Set.encard_coe_eq_coe_finsetCard] using hC.vertexCoverNum_le
  have hne : G.vertexCoverNum ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  exact_mod_cast (coe_vertexCoverNumNat_of_ne_top hne).trans_le hle

/-- Every graph on a finite vertex type `V` admits a `Finset` vertex cover of cardinality
`G.vertexCoverNumNat`. -/
theorem exists_finset_isVertexCover_card_eq_vertexCoverNumNat [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, G.IsVertexCover (S : Set V) ∧ S.card = G.vertexCoverNumNat := by
  obtain ⟨s, hs_card, hs_cov⟩ := G.vertexCoverNum_exists
  refine ⟨s.toFinite.toFinset, by simpa using hs_cov, ?_⟩
  rw [← Nat.cast_inj (R := ℕ∞), coe_vertexCoverNumNat, ← Set.encard_coe_eq_coe_finsetCard,
    Set.Finite.coe_toFinset, hs_card]

/-- On a `Fintype` vertex type `V`, `G.vertexCoverNumNat ≤ Fintype.card V - 1`. -/
theorem vertexCoverNumNat_le_card_sub_one [Fintype V] (G : SimpleGraph V) :
    G.vertexCoverNumNat ≤ Fintype.card V - 1 := by
  have hle : (G.vertexCoverNumNat : ℕ∞) ≤ ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
    rw [coe_vertexCoverNumNat]
    simpa [ENat.card_eq_coe_fintype_card, ENat.natCast_sub] using G.vertexCoverNum_le_card_sub_one
  exact_mod_cast hle

/-- On a finite vertex type `V`, `vertexCoverNumNat` is monotone with respect to subgraph
inclusion. -/
@[gcongr]
theorem vertexCoverNumNat_mono [Finite V] {G G' : SimpleGraph V} (h : G ≤ G') :
    G.vertexCoverNumNat ≤ G'.vertexCoverNumNat := by
  exact_mod_cast (by simpa only [coe_vertexCoverNumNat] using vertexCoverNum_mono h :
    (G.vertexCoverNumNat : ℕ∞) ≤ G'.vertexCoverNumNat)

/-- Graph isomorphisms preserve `vertexCoverNumNat`. -/
theorem vertexCoverNumNat_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.vertexCoverNumNat = H.vertexCoverNumNat :=
  congrArg ENat.toNat (vertexCoverNum_congr e)

/-- The complete graph on a `Fintype` vertex type `V` has `vertexCoverNumNat = Fintype.card V - 1`.
-/
@[simp]
theorem vertexCoverNumNat_top [Fintype V] :
    (completeGraph V).vertexCoverNumNat = Fintype.card V - 1 := by
  rw [← Nat.cast_inj (R := ℕ∞), coe_vertexCoverNumNat, vertexCoverNum_top,
    ENat.card_eq_coe_fintype_card, ENat.natCast_sub, Nat.cast_one]

/-- On a `Fintype` vertex type `V`, there are no vertex covers of `G` of cardinality `m` strictly
below `G.vertexCoverNumNat`. -/
theorem vertexCoversOfCard_eq_empty_of_lt_vertexCoverNumNat [Fintype V] {G : SimpleGraph V}
    {m : ℕ} (hm : m < G.vertexCoverNumNat) : G.vertexCoversOfCard m = ∅ :=
  vertexCoversOfCard_eq_empty_of_lt (by rw [← coe_vertexCoverNumNat]; exact_mod_cast hm)

/-- On a `Fintype` vertex type `V`, `(G.vertexCoversOfCard m).card = 0` whenever
`m < G.vertexCoverNumNat`. -/
theorem card_vertexCoversOfCard_eq_zero_of_lt [Fintype V] {G : SimpleGraph V} {m : ℕ}
    (hm : m < G.vertexCoverNumNat) : (G.vertexCoversOfCard m).card = 0 := by
  simp [vertexCoversOfCard_eq_empty_of_lt_vertexCoverNumNat hm]

end VertexCoverNumNat

/-! ### 3. Neighborhood-Expansion Kernel and Counting Upper Bound -/

section VertexCoverKernel

variable [Fintype V]

/-- Given a reference subset `S : Finset V` and a chosen trace `U : Finset V`, the
neighborhood-expansion kernel `G.vertexCoverKernel S U` consists of `U` together with all
neighbors in `G` of vertices in `S` outside `U`. -/
noncomputable def vertexCoverKernel (G : SimpleGraph V) (S U : Finset V) : Finset V :=
  @Finset.filter V (fun v ↦ v ∈ U ∨ ∃ x ∈ S, x ∉ U ∧ G.Adj x v)
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `SimpleGraph.vertexCoverKernel`. -/
lemma vertexCoverKernel_def (G : SimpleGraph V) (S U : Finset V) :
    G.vertexCoverKernel S U =
      @Finset.filter V (fun v ↦ v ∈ U ∨ ∃ x ∈ S, x ∉ U ∧ G.Adj x v)
        (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership characterization for `SimpleGraph.vertexCoverKernel`. -/
@[simp, grind =]
theorem mem_vertexCoverKernel {G : SimpleGraph V} {S U : Finset V} {v : V} :
    v ∈ G.vertexCoverKernel S U ↔ v ∈ U ∨ ∃ x ∈ S, x ∉ U ∧ G.Adj x v := by
  simp [vertexCoverKernel_def, @Finset.mem_filter _ _ (Classical.decPred _)]

/-- The trace `U` is always contained in `G.vertexCoverKernel S U`. -/
theorem subset_vertexCoverKernel (G : SimpleGraph V) (S U : Finset V) :
    U ⊆ G.vertexCoverKernel S U := by
  intro v hv
  exact mem_vertexCoverKernel.mpr (Or.inl hv)

/-- Whenever `S` is a vertex cover of `G`, `G.vertexCoverKernel S U` is also a vertex cover of
`G` for every `U : Finset V`. -/
theorem isVertexCover_vertexCoverKernel {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsVertexCover (S : Set V)) (U : Finset V) :
    G.IsVertexCover (G.vertexCoverKernel S U : Set V) := by
  classical
  intro u v huv
  rcases hS huv with hu | hv
  · by_cases huU : u ∈ U
    · exact Or.inl (Finset.mem_coe.mpr (mem_vertexCoverKernel.mpr (Or.inl huU)))
    · exact Or.inr (Finset.mem_coe.mpr (mem_vertexCoverKernel.mpr
        (Or.inr ⟨u, Finset.mem_coe.mp hu, huU, huv⟩)))
  · by_cases hvU : v ∈ U
    · exact Or.inr (Finset.mem_coe.mpr (mem_vertexCoverKernel.mpr (Or.inl hvU)))
    · exact Or.inl (Finset.mem_coe.mpr (mem_vertexCoverKernel.mpr
        (Or.inr ⟨v, Finset.mem_coe.mp hv, hvU, huv.symm⟩)))

/-- If `C` is a vertex cover of `G` with `U ⊆ C` and `S ∩ C ⊆ U` (expressed as
`∀ x ∈ S, x ∈ C → x ∈ U`), then `G.vertexCoverKernel S U ⊆ C`. -/
theorem vertexCoverKernel_subset {G : SimpleGraph V} {S U C : Finset V}
    (hC : G.IsVertexCover (C : Set V)) (hUC : U ⊆ C) (hCU : ∀ x ∈ S, x ∈ C → x ∈ U) :
    G.vertexCoverKernel S U ⊆ C := by
  intro v hv
  rcases mem_vertexCoverKernel.mp hv with hvU | ⟨x, hxS, hxU, hxv⟩
  · exact hUC hvU
  · rcases hC hxv with hxC | hvC
    · exact absurd (hCU x hxS hxC) hxU
    · exact Finset.mem_coe.mp hvC

/-- Whenever `S` is a vertex cover of `G`, the kernel `G.vertexCoverKernel S U` has cardinality at
least `G.vertexCoverNumNat`. -/
theorem vertexCoverNumNat_le_card_vertexCoverKernel {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsVertexCover (S : Set V)) (U : Finset V) :
    G.vertexCoverNumNat ≤ (G.vertexCoverKernel S U).card :=
  vertexCoverNumNat_le_card (isVertexCover_vertexCoverKernel hS U)

private lemma choose_le_choose_add (a b d : ℕ) :
    a.choose b ≤ (a + d).choose (b + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    exact ih.trans (Nat.choose_succ_succ (a + d) (b + d) ▸ Nat.le_add_right _ _)

/-- **Vertex-cover counting bound**: on a finite graph `G` with `τ = G.vertexCoverNumNat` and
`n = Fintype.card V`, for every `m ≥ τ` the number of vertex covers of `G` of cardinality `m`
satisfies `#(G.vertexCoversOfCard m) ≤ 2 ^ τ * (n - τ).choose (m - τ)`. -/
theorem card_vertexCoversOfCard_le {G : SimpleGraph V} {m : ℕ} (hm : G.vertexCoverNumNat ≤ m) :
    (G.vertexCoversOfCard m).card ≤
      2 ^ G.vertexCoverNumNat *
        (Fintype.card V - G.vertexCoverNumNat).choose (m - G.vertexCoverNumNat) := by
  classical
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  set τ := G.vertexCoverNumNat
  rw [Nat.add_sub_cancel_left]
  by_cases hm_gt : Fintype.card V < τ + j
  · simp [vertexCoversOfCard_eq_empty_of_card_lt G hm_gt]
  have hmn : τ + j ≤ Fintype.card V := le_of_not_gt hm_gt
  obtain ⟨S, hS_cov, hS_card⟩ := G.exists_finset_isVertexCover_card_eq_vertexCoverNumNat
  have hfib : (G.vertexCoversOfCard (τ + j)).card =
      ∑ U ∈ S.powerset, ({C ∈ G.vertexCoversOfCard (τ + j) | C ∩ S = U}).card := by
    refine Finset.card_eq_sum_card_fiberwise (fun C _ ↦ ?_)
    exact Finset.mem_powerset.mpr Finset.inter_subset_right
  rw [hfib]
  have hbound : ∀ U ∈ S.powerset,
      ({C ∈ G.vertexCoversOfCard (τ + j) | C ∩ S = U}).card ≤ (Fintype.card V - τ).choose j := by
    intro U _
    set K := G.vertexCoverKernel S U
    have hτK : τ ≤ K.card := vertexCoverNumNat_le_card_vertexCoverKernel hS_cov U
    by_cases hKm : τ + j < K.card
    · have hempty : ({C ∈ G.vertexCoversOfCard (τ + j) | C ∩ S = U}).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro C hC
        rw [Finset.mem_filter, mem_vertexCoversOfCard] at hC
        have hKC : K ⊆ C := vertexCoverKernel_subset hC.1.1
          (hC.2 ▸ Finset.inter_subset_left)
          (fun x hxS hxC ↦ hC.2 ▸ Finset.mem_inter.mpr ⟨hxC, hxS⟩)
        exact not_lt_of_ge (hC.1.2 ▸ Finset.card_le_card hKC) hKm
      rw [hempty]
      exact Nat.zero_le _
    · have hKm' : K.card ≤ τ + j := le_of_not_gt hKm
      have hsub : {C ∈ G.vertexCoversOfCard (τ + j) | C ∩ S = U} ⊆
          (Finset.univ.powersetCard (τ + j)).filter (K ⊆ ·) := by
        intro C hC
        rw [Finset.mem_filter, mem_vertexCoversOfCard] at hC
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ C, hC.1.2⟩, ?_⟩
        exact vertexCoverKernel_subset hC.1.1
          (hC.2 ▸ Finset.inter_subset_left)
          (fun x hxS hxC ↦ hC.2 ▸ Finset.mem_inter.mpr ⟨hxC, hxS⟩)
      calc
        ({C ∈ G.vertexCoversOfCard (τ + j) | C ∩ S = U}).card
          ≤ ((Finset.univ.powersetCard (τ + j)).filter (K ⊆ ·)).card := Finset.card_le_card hsub
        _ = (Fintype.card V - K.card).choose (τ + j - K.card) := by
            rw [Finset.card_filter_powersetCard_subset K Finset.univ (τ + j)
              (Finset.subset_univ K) hKm', Finset.card_univ]
        _ ≤ ((Fintype.card V - K.card) + (K.card - τ)).choose
              ((τ + j - K.card) + (K.card - τ)) := choose_le_choose_add _ _ _
        _ = (Fintype.card V - τ).choose j := by
            rw [show Fintype.card V - K.card + (K.card - τ) = Fintype.card V - τ by omega,
              show τ + j - K.card + (K.card - τ) = j by omega]
  calc
    ∑ U ∈ S.powerset, ({C ∈ G.vertexCoversOfCard (τ + j) | C ∩ S = U}).card
      ≤ ∑ _U ∈ S.powerset, (Fintype.card V - τ).choose j :=
        Finset.sum_le_sum hbound
    _ = S.powerset.card * (Fintype.card V - τ).choose j := by simp
    _ = 2 ^ τ * (Fintype.card V - τ).choose j := by rw [Finset.card_powerset, hS_card]

end VertexCoverKernel

/-! ### 4. Power, Minimum-Cover, Sum, and Complete-Graph Corollaries -/

section Corollaries

variable [Fintype V]

/-- Exponential-polynomial vertex-cover counting bound: for `m ≥ G.vertexCoverNumNat`,
`#(G.vertexCoversOfCard m)` is at most
`2 ^ G.vertexCoverNumNat * (Fintype.card V - G.vertexCoverNumNat) ^ (m - G.vertexCoverNumNat)`.
-/
theorem card_vertexCoversOfCard_le_two_pow_mul_pow {G : SimpleGraph V} {m : ℕ}
    (hm : G.vertexCoverNumNat ≤ m) :
    (G.vertexCoversOfCard m).card ≤
      2 ^ G.vertexCoverNumNat *
        (Fintype.card V - G.vertexCoverNumNat) ^ (m - G.vertexCoverNumNat) :=
  (G.card_vertexCoversOfCard_le hm).trans (Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _))

/-- Every finite graph `G` has at most `2 ^ G.vertexCoverNumNat` minimum-cardinality vertex
covers. -/
theorem card_vertexCoversOfCard_vertexCoverNumNat_le (G : SimpleGraph V) :
    (G.vertexCoversOfCard G.vertexCoverNumNat).card ≤ 2 ^ G.vertexCoverNumNat := by
  simpa using G.card_vertexCoversOfCard_le le_rfl

/-- Total count of vertex covers of `G` with cardinality in `[G.vertexCoverNumNat, k]`, bounded
by `2 ^ τ` times the partial binomial sum `∑ j < k + 1 - τ, (|V| - τ).choose j`. -/
theorem sum_card_vertexCoversOfCard_Icc_le (G : SimpleGraph V) (k : ℕ) :
    ∑ m ∈ Finset.Icc G.vertexCoverNumNat k, (G.vertexCoversOfCard m).card ≤
      2 ^ G.vertexCoverNumNat *
        ∑ j ∈ Finset.range (k + 1 - G.vertexCoverNumNat),
          (Fintype.card V - G.vertexCoverNumNat).choose j := by
  set τ := G.vertexCoverNumNat
  by_cases hk : k < τ
  · have hIcc : Finset.Icc τ k = ∅ := Finset.Icc_eq_empty (not_le_of_gt hk)
    rw [hIcc, Finset.sum_empty]
    exact Nat.zero_le _
  · have hk' : τ ≤ k := le_of_not_gt hk
    calc
      ∑ m ∈ Finset.Icc τ k, (G.vertexCoversOfCard m).card
        ≤ ∑ m ∈ Finset.Icc τ k,
            2 ^ τ * (Fintype.card V - τ).choose (m - τ) :=
          Finset.sum_le_sum fun m hm ↦ G.card_vertexCoversOfCard_le (Finset.mem_Icc.mp hm).1
      _ = 2 ^ τ * ∑ m ∈ Finset.Icc τ k, (Fintype.card V - τ).choose (m - τ) := by
          rw [Finset.mul_sum]
      _ = 2 ^ τ * ∑ j ∈ Finset.range (k + 1 - τ), (Fintype.card V - τ).choose j := by
          congr 1
          refine Finset.sum_bij (fun m _ ↦ m - τ) ?_ ?_ ?_ ?_
          · intro m hm
            rw [Finset.mem_Icc] at hm
            rw [Finset.mem_range]
            omega
          · intro m₁ hm₁ m₂ hm₂ h
            rw [Finset.mem_Icc] at hm₁ hm₂
            omega
          · intro j hj
            rw [Finset.mem_range] at hj
            exact ⟨τ + j, Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, by omega⟩, by omega⟩
          · intro m _
            rfl

/-- For `m ≥ Fintype.card V - 1`, every `m`-element subset of `V` is a vertex cover of
`completeGraph V`. -/
theorem vertexCoversOfCard_top_of_le {m : ℕ} (hm : Fintype.card V - 1 ≤ m) :
    (completeGraph V).vertexCoversOfCard m = Finset.univ.powersetCard m := by
  classical
  ext C
  simp only [mem_vertexCoversOfCard, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  refine ⟨fun h ↦ h.2, fun hcard ↦ ⟨fun u v huv ↦ ?_, hcard⟩⟩
  by_contra hnot
  push Not at hnot
  have hsub : {u, v} ⊆ Finset.univ \ C := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_sdiff]
    rcases hx with rfl | rfl
    · exact ⟨Finset.mem_univ _, by simpa using hnot.1⟩
    · exact ⟨Finset.mem_univ _, by simpa using hnot.2⟩
  have h2 : 2 ≤ (Finset.univ \ C).card := by
    calc
      2 = ({u, v} : Finset V).card := (Finset.card_pair huv).symm
      _ ≤ (Finset.univ \ C).card := Finset.card_le_card hsub
  have hcomp : C.card + (Finset.univ \ C).card = Fintype.card V := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ]
    have hCcard := Finset.card_le_univ C
    omega
  omega

/-- Exact count of `m`-element vertex covers of `completeGraph V`. -/
theorem card_vertexCoversOfCard_top (m : ℕ) :
    ((completeGraph V).vertexCoversOfCard m).card =
      if Fintype.card V - 1 ≤ m then (Fintype.card V).choose m else 0 := by
  split_ifs with hm
  · rw [vertexCoversOfCard_top_of_le hm, Finset.card_powersetCard, Finset.card_univ]
  · have hlt : (m : ℕ∞) < (completeGraph V).vertexCoverNum := by
      rw [← coe_vertexCoverNumNat, vertexCoverNumNat_top]
      exact_mod_cast lt_of_not_ge hm
    simp [vertexCoversOfCard_eq_empty_of_lt hlt]

end Corollaries

/-! ### 5. Concrete Nontrivial Witnesses on `K₂` and `K₃` -/

section Witnesses

/-- Positive witness: `{0}` is a vertex cover of `completeGraph (Fin 2)`. -/
theorem isVertexCover_completeGraph_fin_two_singleton :
    (completeGraph (Fin 2)).IsVertexCover ({0} : Set (Fin 2)) := by
  intro u v huv
  by_cases hu : u = 0
  · exact Or.inl hu
  · by_cases hv : v = 0
    · exact Or.inr hv
    · exfalso
      apply huv
      ext
      have huLt := u.isLt
      have hvLt := v.isLt
      have hu0 : u.val ≠ 0 := fun h ↦ hu (Fin.ext h)
      have hv0 : v.val ≠ 0 := fun h ↦ hv (Fin.ext h)
      omega

/-- Negative witness: `∅` is not a vertex cover of `completeGraph (Fin 2)`. -/
theorem not_isVertexCover_completeGraph_fin_two_empty :
    ¬ (completeGraph (Fin 2)).IsVertexCover (∅ : Set (Fin 2)) := by
  intro h
  have h01 : (0 : Fin 2) ∈ (∅ : Set (Fin 2)) ∨ (1 : Fin 2) ∈ (∅ : Set (Fin 2)) :=
    h (by simp : (completeGraph (Fin 2)).Adj 0 1)
  simp at h01

/-- Positive membership witness: `{0}` lies in `(completeGraph (Fin 2)).vertexCoversOfCard 1`. -/
theorem mem_vertexCoversOfCard_completeGraph_fin_two_singleton :
    ({0} : Finset (Fin 2)) ∈ (completeGraph (Fin 2)).vertexCoversOfCard 1 :=
  mem_vertexCoversOfCard.mpr
    ⟨by simpa using isVertexCover_completeGraph_fin_two_singleton, Finset.card_singleton 0⟩

/-- Negative membership witness: `∅` does not lie in
`(completeGraph (Fin 2)).vertexCoversOfCard 0`. -/
theorem not_mem_vertexCoversOfCard_completeGraph_fin_two_empty :
    (∅ : Finset (Fin 2)) ∉ (completeGraph (Fin 2)).vertexCoversOfCard 0 := by
  rw [mem_vertexCoversOfCard]
  intro h
  exact not_isVertexCover_completeGraph_fin_two_empty (Finset.coe_empty ▸ h.1)

/-- Sharpness witness on `K₂`: `(completeGraph (Fin 2)).vertexCoversOfCard 1` has cardinality
`2`, matching the upper bound `2 ^ 1 * (2 - 1).choose (1 - 1) = 2` in
`SimpleGraph.card_vertexCoversOfCard_le`. -/
theorem card_vertexCoversOfCard_completeGraph_fin_two_one :
    ((completeGraph (Fin 2)).vertexCoversOfCard 1).card = 2 := by
  simp [card_vertexCoversOfCard_top]

/-- Exact witness on `K₃`: `(completeGraph (Fin 3)).vertexCoversOfCard 2` has cardinality `3`
(strictly below the upper bound `2 ^ 2 * 1 = 4`). -/
theorem card_vertexCoversOfCard_completeGraph_fin_three_two :
    ((completeGraph (Fin 3)).vertexCoversOfCard 2).card = 3 := by
  simp [card_vertexCoversOfCard_top]

/-- Below-threshold witness on `K₃`: `(completeGraph (Fin 3)).vertexCoversOfCard 1` is empty, of
cardinality `0`. -/
theorem card_vertexCoversOfCard_completeGraph_fin_three_one :
    ((completeGraph (Fin 3)).vertexCoversOfCard 1).card = 0 := by
  simp [card_vertexCoversOfCard_top]

/-- Kernel witness on `K₂`: expanding `S = {0}` along `U = ∅` produces the complementary minimum
vertex cover `{1}`. -/
theorem vertexCoverKernel_completeGraph_fin_two_empty :
    (completeGraph (Fin 2)).vertexCoverKernel {0} ∅ = {1} := by
  ext v
  simp only [mem_vertexCoverKernel, Finset.notMem_empty, Finset.mem_singleton,
    exists_eq_left, not_false_eq_true, completeGraph_eq_top, top_adj, ne_eq, true_and, false_or]
  constructor
  · intro h
    ext
    have hlt := v.isLt
    have h0 : v.val ≠ 0 := fun hv ↦ h (Fin.ext hv).symm
    omega
  · intro hv
    subst hv
    decide

end Witnesses

end SimpleGraph
