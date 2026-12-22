module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Data.Set.Card

import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graph `2`-Density and Random-Graph Copy-Scale Divergence

This module develops the **`2`-density** `SimpleGraph.twoDensity` ($m_2(L)$) of a simple graph
`L`, the edge-rooted maximum subgraph density parameter governing random-graph threshold phenomena
in $G(n, p)$, proved completely under standard Lean axioms:

1. **Definition and edge-cardinality regimes**: `SimpleGraph.twoDensity` defined across all three
   regimes (`2 ≤ L.edgeSet.ncard`, `L.edgeSet.ncard = 1`, and `L.edgeSet.ncard = 0`), regime
   unfolding lemmas, and vanishing on `⊥`, `emptyGraph`, and subsingleton vertex types.
2. **Subgraph order bounds, attainment, and positivity on finite vertex types**: the three-vertex
   lower bound `3 ≤ K.verts.ncard` for every subgraph `K : L.Subgraph` with `2 ≤ K.edgeSet.ncard`,
   subgraph ratio lower bounds `le_twoDensity_of_subgraph` and `le_twoDensity_self`, upper-bound
   characterizations `twoDensity_le_of_forall` and `twoDensity_le_iff`, attainment of `twoDensity`
   by a concrete subgraph `exists_subgraph_eq_twoDensity`, nonnegativity `twoDensity_nonneg`, and
   the sharp lower bound `1 / 2 ≤ L.twoDensity` (hence `0 < L.twoDensity`) whenever `L.edgeSet` is
   nonempty.
3. **Isomorphism invariance and subgraph monotonicity**: universe-polymorphic invariance
   `Iso.twoDensity_eq` across arbitrary vertex types without finiteness assumptions, together with
   monotonicity along injective homomorphisms `Hom.twoDensity_le_of_injective`, graph embeddings
   `Embedding.twoDensity_le`, and spanning-subgraph inclusions `twoDensity_mono` on finite
   targets.
4. **Complete-graph evaluations and superthreshold copy-scale divergence**: exact evaluations
   `twoDensity_top_fin_two` ($m_2(K_2) = 1/2$) and `twoDensity_top_fin_three` ($m_2(K_3) = 2$),
   and divergence `(n : ℝ) ^ K.verts.ncard * (p n) ^ K.edgeSet.ncard / (p n * (n : ℝ) ^ 2) → +∞`
   whenever `p n * (n : ℝ) ^ (1 / L.twoDensity) → +∞`.

## Main declarations

- **Definition and regimes**: `SimpleGraph.twoDensity`, `SimpleGraph.twoDensity_def`,
  `SimpleGraph.twoDensity_of_two_le_ncard`, `SimpleGraph.twoDensity_of_ncard_eq_one`,
  `SimpleGraph.twoDensity_of_ncard_eq_zero`, `SimpleGraph.twoDensity_bot`,
  `SimpleGraph.twoDensity_emptyGraph`, `SimpleGraph.twoDensity_eq_zero_of_subsingleton`.
- **Subgraph bounds and positivity**:
  `SimpleGraph.Subgraph.three_le_ncard_verts_of_two_le_ncard_edgeSet`,
  `SimpleGraph.le_twoDensity_of_subgraph`, `SimpleGraph.le_twoDensity_self`,
  `SimpleGraph.twoDensity_le_of_forall`, `SimpleGraph.twoDensity_le_iff`,
  `SimpleGraph.exists_subgraph_eq_twoDensity`, `SimpleGraph.twoDensity_nonneg`,
  `SimpleGraph.one_half_le_twoDensity_of_edgeSet_nonempty`,
  `SimpleGraph.twoDensity_pos_of_edgeSet_nonempty`, `SimpleGraph.twoDensity_eq_zero_iff`,
  `SimpleGraph.twoDensity_pos_iff`.
- **Invariance and monotonicity**: `SimpleGraph.Iso.twoDensity_eq`,
  `SimpleGraph.Hom.twoDensity_le_of_injective`, `SimpleGraph.Embedding.twoDensity_le`,
  `SimpleGraph.twoDensity_mono`.
- **Concrete evaluations and threshold divergence**: `SimpleGraph.twoDensity_top_fin_two`,
  `SimpleGraph.twoDensity_top_fin_three`,
  `SimpleGraph.tendsto_expected_copy_scale_of_tendsto_twoDensity`.

## References

* Noga Alon, Michael Krivelevich, Wojciech Samotij, *Largest subgraph from a hereditary property
  in a random graph*, arXiv:2210.12754 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Definition and Edge-Cardinality Regimes -/

/-- The **`2`-density** $m_2(L)$ of a simple graph `L`:
- when `2 ≤ L.edgeSet.ncard`, the supremum of `((K.edgeSet.ncard : ℝ) - 1) / ((K.verts.ncard : ℝ)
  - 2)` over all subgraphs `K : L.Subgraph` with `2 ≤ K.edgeSet.ncard`;
- when `L.edgeSet.ncard = 1`, `1 / 2`;
- otherwise (`L.edgeSet.ncard = 0`), `0`. -/
noncomputable def twoDensity {W : Type*} (L : SimpleGraph W) : ℝ :=
  if 2 ≤ L.edgeSet.ncard then
    sSup ((fun K : L.Subgraph ↦ ((K.edgeSet.ncard : ℝ) - 1) / ((K.verts.ncard : ℝ) - 2)) ''
      {K : L.Subgraph | 2 ≤ K.edgeSet.ncard})
  else if L.edgeSet.ncard = 1 then
    1 / 2
  else
    0

/-- Definitional unfolding of `SimpleGraph.twoDensity` across its three edge-cardinality
regimes. -/
theorem twoDensity_def {W : Type*} (L : SimpleGraph W) :
    L.twoDensity =
      if 2 ≤ L.edgeSet.ncard then
        sSup ((fun K : L.Subgraph ↦ ((K.edgeSet.ncard : ℝ) - 1) / ((K.verts.ncard : ℝ) - 2)) ''
          {K : L.Subgraph | 2 ≤ K.edgeSet.ncard})
      else if L.edgeSet.ncard = 1 then
        1 / 2
      else
        0 := by
  rfl

/-- When `L` has at least two edges (`2 ≤ L.edgeSet.ncard`), `L.twoDensity` is the supremum of
`((K.edgeSet.ncard : ℝ) - 1) / ((K.verts.ncard : ℝ) - 2)` over subgraphs with at least two
edges. -/
theorem twoDensity_of_two_le_ncard {W : Type*} {L : SimpleGraph W} (hL : 2 ≤ L.edgeSet.ncard) :
    L.twoDensity =
      sSup ((fun K : L.Subgraph ↦ ((K.edgeSet.ncard : ℝ) - 1) / ((K.verts.ncard : ℝ) - 2)) ''
        {K : L.Subgraph | 2 ≤ K.edgeSet.ncard}) := by
  rw [twoDensity_def, ite_eq_left hL]

/-- When `L` has `L.edgeSet.ncard = 1`, its `2`-density equals `1 / 2`. -/
theorem twoDensity_of_ncard_eq_one {W : Type*} {L : SimpleGraph W} (hL : L.edgeSet.ncard = 1) :
    L.twoDensity = 1 / 2 := by
  rw [twoDensity_def, ite_eq_right (by lia), ite_eq_left hL]

/-- When `L.edgeSet.ncard = 0`, its `2`-density equals `0`. -/
theorem twoDensity_of_ncard_eq_zero {W : Type*} {L : SimpleGraph W} (hL : L.edgeSet.ncard = 0) :
    L.twoDensity = 0 := by
  rw [twoDensity_def, ite_eq_right (by lia), ite_eq_right (by lia)]

/-- The edgeless graph `⊥` on any vertex type has `2`-density `0`. -/
@[simp]
theorem twoDensity_bot (W : Type*) : (⊥ : SimpleGraph W).twoDensity = 0 :=
  twoDensity_of_ncard_eq_zero (by simp)

/-- `emptyGraph W` has `2`-density `0`. -/
theorem twoDensity_emptyGraph (W : Type*) : (emptyGraph W).twoDensity = 0 :=
  twoDensity_bot W

/-- Any simple graph on a subsingleton vertex type has `2`-density `0`. -/
theorem twoDensity_eq_zero_of_subsingleton {W : Type*} [Subsingleton W] (L : SimpleGraph W) :
    L.twoDensity = 0 := by
  rw [Subsingleton.elim L ⊥, twoDensity_bot]

/-! ### 2. Subgraph Bounds, Attainment, and Positivity on Finite Vertex Types -/

/-- On a finite vertex type, any subgraph `K : L.Subgraph` with at least two edges covers at least
three vertices (`3 ≤ K.verts.ncard`). -/
theorem Subgraph.three_le_ncard_verts_of_two_le_ncard_edgeSet {W : Type*} [Finite W]
    {L : SimpleGraph W} (K : L.Subgraph) (hK : 2 ≤ K.edgeSet.ncard) :
    3 ≤ K.verts.ncard := by
  have hlt : 1 < K.edgeSet.ncard := by lia
  obtain ⟨e₁, e₂, he₁, he₂, hne⟩ := (Set.one_lt_ncard_iff).mp hlt
  induction e₁ using Sym2.ind with | _ u₁ v₁ =>
  induction e₂ using Sym2.ind with | _ u₂ v₂ =>
  rw [Subgraph.mem_edgeSet] at he₁ he₂
  have hu₁ : u₁ ∈ K.verts := he₁.fst_mem
  have hv₁ : v₁ ∈ K.verts := he₁.snd_mem
  have hu₂ : u₂ ∈ K.verts := he₂.fst_mem
  have hv₂ : v₂ ∈ K.verts := he₂.snd_mem
  have hne₁ : u₁ ≠ v₁ := he₁.ne
  have hne₂ : u₂ ≠ v₂ := he₂.ne
  suffices 2 < K.verts.ncard by lia
  rw [Set.two_lt_ncard_iff]
  by_cases hu₂_pair : u₂ = u₁ ∨ u₂ = v₁
  · have hv₂_not : v₂ ≠ u₁ ∧ v₂ ≠ v₁ := by
      refine ⟨fun hvu₁ ↦ ?_, fun hvu₂ ↦ ?_⟩
      · rcases hu₂_pair with rfl | rfl
        · exact hne₂ hvu₁.symm
        · exact hne (by rw [hvu₁, Sym2.eq_swap])
      · rcases hu₂_pair with rfl | rfl
        · exact hne (by rw [hvu₂])
        · exact hne₂ hvu₂.symm
    exact ⟨u₁, v₁, v₂, hu₁, hv₁, hv₂, hne₁, hv₂_not.1.symm, hv₂_not.2.symm⟩
  · push Not at hu₂_pair
    exact ⟨u₁, v₁, u₂, hu₁, hv₁, hu₂, hne₁, hu₂_pair.1.symm, hu₂_pair.2.symm⟩

/-- Every subgraph `K : L.Subgraph` with at least two edges on a finite vertex type has
`2`-density ratio bounded above by `L.twoDensity`. -/
theorem le_twoDensity_of_subgraph {W : Type*} [Finite W] {L : SimpleGraph W} (K : L.Subgraph)
    (hK : 2 ≤ K.edgeSet.ncard) :
    ((K.edgeSet.ncard : ℝ) - 1) / ((K.verts.ncard : ℝ) - 2) ≤ L.twoDensity := by
  have hL : 2 ≤ L.edgeSet.ncard := hK.trans (Set.ncard_le_ncard K.edgeSet_subset)
  rw [twoDensity_of_two_le_ncard hL]
  exact le_csSup ((Set.toFinite _).image _).bddAbove ⟨K, hK, rfl⟩

/-- On a finite vertex type, if `2 ≤ L.edgeSet.ncard`, the ambient ratio
`((L.edgeSet.ncard : ℝ) - 1) / ((Nat.card W : ℝ) - 2)` is at most `L.twoDensity`. -/
theorem le_twoDensity_self {W : Type*} [Finite W] {L : SimpleGraph W}
    (hL : 2 ≤ L.edgeSet.ncard) :
    ((L.edgeSet.ncard : ℝ) - 1) / ((Nat.card W : ℝ) - 2) ≤ L.twoDensity := by
  simpa using le_twoDensity_of_subgraph (⊤ : L.Subgraph) (by simpa using hL)

/-- Upper bound criterion for `L.twoDensity` when `2 ≤ L.edgeSet.ncard` and `0 ≤ c`. -/
theorem twoDensity_le_of_forall {W : Type*} {L : SimpleGraph W}
    (hL : 2 ≤ L.edgeSet.ncard) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ K : L.Subgraph, 2 ≤ K.edgeSet.ncard →
      ((K.edgeSet.ncard : ℝ) - 1) / ((K.verts.ncard : ℝ) - 2) ≤ c) :
    L.twoDensity ≤ c := by
  rw [twoDensity_of_two_le_ncard hL]
  refine Real.sSup_le ?_ hc
  rintro _ ⟨K, hK, rfl⟩
  exact h K hK

/-- Exact upper-bound characterization of `L.twoDensity` when `2 ≤ L.edgeSet.ncard`. -/
theorem twoDensity_le_iff {W : Type*} [Finite W] {L : SimpleGraph W}
    (hL : 2 ≤ L.edgeSet.ncard) {c : ℝ} :
    L.twoDensity ≤ c ↔
      ∀ K : L.Subgraph, 2 ≤ K.edgeSet.ncard →
        ((K.edgeSet.ncard : ℝ) - 1) / ((K.verts.ncard : ℝ) - 2) ≤ c := by
  refine ⟨fun hle K hK ↦ (le_twoDensity_of_subgraph K hK).trans hle, fun h ↦ ?_⟩
  rw [twoDensity_of_two_le_ncard hL]
  refine csSup_le ⟨_, ⟨⊤, by simpa using hL, rfl⟩⟩ ?_
  rintro _ ⟨K, hK, rfl⟩
  exact h K hK

/-- On a finite vertex type, whenever `2 ≤ L.edgeSet.ncard`, the supremum defining `L.twoDensity`
is attained by some subgraph `K : L.Subgraph` with `2 ≤ K.edgeSet.ncard`. -/
theorem exists_subgraph_eq_twoDensity {W : Type*} [Finite W] {L : SimpleGraph W}
    (hL : 2 ≤ L.edgeSet.ncard) :
    ∃ K : L.Subgraph, 2 ≤ K.edgeSet.ncard ∧
      ((K.edgeSet.ncard : ℝ) - 1) / ((K.verts.ncard : ℝ) - 2) = L.twoDensity := by
  rw [twoDensity_of_two_le_ncard hL]
  have hfin :
      ((fun K : L.Subgraph ↦ ((K.edgeSet.ncard : ℝ) - 1) / ((K.verts.ncard : ℝ) - 2)) ''
        {K : L.Subgraph | 2 ≤ K.edgeSet.ncard}).Finite :=
    (Set.toFinite _).image _
  have hne :
      ((fun K : L.Subgraph ↦ ((K.edgeSet.ncard : ℝ) - 1) / ((K.verts.ncard : ℝ) - 2)) ''
        {K : L.Subgraph | 2 ≤ K.edgeSet.ncard}).Nonempty :=
    ⟨_, ⟨⊤, by simpa using hL, rfl⟩⟩
  obtain ⟨K, hK, hEq⟩ := hne.csSup_mem hfin
  exact ⟨K, hK, hEq⟩

/-- On a finite vertex type, `L.twoDensity` is always nonnegative. -/
theorem twoDensity_nonneg {W : Type*} [Finite W] (L : SimpleGraph W) : 0 ≤ L.twoDensity := by
  by_cases h2 : 2 ≤ L.edgeSet.ncard
  · have hK : 2 ≤ (⊤ : L.Subgraph).edgeSet.ncard := by simpa using h2
    have hv : 3 ≤ (⊤ : L.Subgraph).verts.ncard :=
      Subgraph.three_le_ncard_verts_of_two_le_ncard_edgeSet ⊤ hK
    have hnum : (0 : ℝ) ≤ (((⊤ : L.Subgraph).edgeSet.ncard : ℝ) - 1) := by
      have : (2 : ℝ) ≤ ((⊤ : L.Subgraph).edgeSet.ncard : ℝ) := by exact_mod_cast hK
      linarith
    have hden : (0 : ℝ) ≤ (((⊤ : L.Subgraph).verts.ncard : ℝ) - 2) := by
      have : (3 : ℝ) ≤ ((⊤ : L.Subgraph).verts.ncard : ℝ) := by exact_mod_cast hv
      linarith
    exact (div_nonneg hnum hden).trans (le_twoDensity_of_subgraph ⊤ hK)
  · by_cases h1 : L.edgeSet.ncard = 1
    · rw [twoDensity_of_ncard_eq_one h1]
      norm_num
    · rw [twoDensity_of_ncard_eq_zero (by lia)]

/-- Every simple graph on a finite vertex type with at least one edge satisfies
`1 / 2 ≤ L.twoDensity`. -/
theorem one_half_le_twoDensity_of_edgeSet_nonempty {W : Type*} [Finite W] {L : SimpleGraph W}
    (hL : L.edgeSet.Nonempty) : 1 / 2 ≤ L.twoDensity := by
  have hpos : 0 < L.edgeSet.ncard := (Set.ncard_pos).mpr hL
  by_cases h1 : L.edgeSet.ncard = 1
  · rw [twoDensity_of_ncard_eq_one h1]
  · have hlt : 1 < L.edgeSet.ncard := by lia
    obtain ⟨e₁, e₂, he₁, he₂, hne⟩ := (Set.one_lt_ncard_iff).mp hlt
    induction e₁ using Sym2.ind with | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with | _ u₂ v₂ =>
    rw [mem_edgeSet] at he₁ he₂
    let K : L.Subgraph := L.subgraphOfAdj he₁ ⊔ L.subgraphOfAdj he₂
    have hedge : K.edgeSet = {s(u₁, v₁), s(u₂, v₂)} := by
      simp [K, Set.pair_comm]
    have hKe : K.edgeSet.ncard = 2 := by
      rw [hedge, Set.ncard_pair hne]
    have hKv_ge : 3 ≤ K.verts.ncard :=
      Subgraph.three_le_ncard_verts_of_two_le_ncard_edgeSet K (by lia)
    have hKv_le : K.verts.ncard ≤ 4 := by
      have hverts : K.verts = {u₁, v₁} ∪ {u₂, v₂} := by simp [K]
      rw [hverts]
      have hpair₁ : ({u₁, v₁} : Set W).ncard ≤ 2 := by
        simpa using Set.ncard_insert_le u₁ ({v₁} : Set W)
      have hpair₂ : ({u₂, v₂} : Set W).ncard ≤ 2 := by
        simpa using Set.ncard_insert_le u₂ ({v₂} : Set W)
      exact (Set.ncard_union_le _ _).trans (by lia)
    have hden_pos : (0 : ℝ) < (K.verts.ncard : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (K.verts.ncard : ℝ) := by exact_mod_cast hKv_ge
      linarith
    have hden_le : (K.verts.ncard : ℝ) - 2 ≤ 2 := by
      have : (K.verts.ncard : ℝ) ≤ 4 := by exact_mod_cast hKv_le
      linarith
    have hratio : (1 : ℝ) / 2 ≤ ((K.edgeSet.ncard : ℝ) - 1) / ((K.verts.ncard : ℝ) - 2) := by
      rw [hKe, show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num]
      exact one_div_le_one_div_of_le hden_pos hden_le
    exact hratio.trans (le_twoDensity_of_subgraph K (by lia))

/-- Every simple graph on a finite vertex type with at least one edge has strictly positive
`2`-density. -/
theorem twoDensity_pos_of_edgeSet_nonempty {W : Type*} [Finite W] {L : SimpleGraph W}
    (hL : L.edgeSet.Nonempty) : 0 < L.twoDensity :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (one_half_le_twoDensity_of_edgeSet_nonempty hL)

/-- On a finite vertex type, `L.twoDensity = 0` iff `L = ⊥`. -/
theorem twoDensity_eq_zero_iff {W : Type*} [Finite W] {L : SimpleGraph W} :
    L.twoDensity = 0 ↔ L = ⊥ := by
  refine ⟨fun h0 ↦ ?_, fun hbot ↦ hbot ▸ twoDensity_bot W⟩
  by_contra hne
  have hedge : L.edgeSet.Nonempty := edgeSet_nonempty.mpr hne
  exact (twoDensity_pos_of_edgeSet_nonempty hedge).ne' h0

/-- On a finite vertex type, `0 < L.twoDensity` iff `L ≠ ⊥`. -/
theorem twoDensity_pos_iff {W : Type*} [Finite W] {L : SimpleGraph W} :
    0 < L.twoDensity ↔ L ≠ ⊥ := by
  refine ⟨fun hpos hbot ↦ by simp [hbot] at hpos, fun hne ↦ ?_⟩
  exact twoDensity_pos_of_edgeSet_nonempty (edgeSet_nonempty.mpr hne)

/-! ### 3. Isomorphism Invariance and Subgraph Monotonicity -/

/-- Graph isomorphisms preserve `twoDensity` across arbitrary universes without finiteness
assumptions. -/
theorem Iso.twoDensity_eq {W₁ W₂ : Type*} {L₁ : SimpleGraph W₁} {L₂ : SimpleGraph W₂}
    (e : L₁ ≃g L₂) : L₁.twoDensity = L₂.twoDensity := by
  have hcard : L₁.edgeSet.ncard = L₂.edgeSet.ncard := Set.ncard_congr' e.mapEdgeSet
  have himg :
      ((fun K : L₁.Subgraph ↦ ((K.edgeSet.ncard : ℝ) - 1) / ((K.verts.ncard : ℝ) - 2)) ''
        {K : L₁.Subgraph | 2 ≤ K.edgeSet.ncard}) =
      ((fun K : L₂.Subgraph ↦ ((K.edgeSet.ncard : ℝ) - 1) / ((K.verts.ncard : ℝ) - 2)) ''
        {K : L₂.Subgraph | 2 ≤ K.edgeSet.ncard}) := by
    ext x
    constructor
    · rintro ⟨K, hK, rfl⟩
      refine ⟨K.map e.toHom, ?_, ?_⟩
      · simpa [Subgraph.edgeSet_map,
          Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)] using hK
      · simp [Subgraph.edgeSet_map,
          Set.ncard_image_of_injective _ (Sym2.map.injective e.injective),
          Set.ncard_image_of_injective _ e.injective]
    · rintro ⟨K, hK, rfl⟩
      refine ⟨K.map e.symm.toHom, ?_, ?_⟩
      · simpa [Subgraph.edgeSet_map,
          Set.ncard_image_of_injective _ (Sym2.map.injective e.symm.injective)] using hK
      · simp [Subgraph.edgeSet_map,
          Set.ncard_image_of_injective _ (Sym2.map.injective e.symm.injective),
          Set.ncard_image_of_injective _ e.symm.injective]
  simp only [twoDensity_def, hcard, himg]

/-- An injective graph homomorphism into a graph on a finite vertex type does not decrease
`twoDensity`. -/
theorem Hom.twoDensity_le_of_injective {W₁ W₂ : Type*} [Finite W₂] {L₁ : SimpleGraph W₁}
    {L₂ : SimpleGraph W₂} (f : L₁ →g L₂) (hf : Function.Injective f) :
    L₁.twoDensity ≤ L₂.twoDensity := by
  have : Finite W₁ := Finite.of_injective f hf
  by_cases h2 : 2 ≤ L₁.edgeSet.ncard
  · refine twoDensity_le_of_forall h2 (twoDensity_nonneg L₂) fun K hK ↦ ?_
    have hK' : 2 ≤ (K.map f).edgeSet.ncard := by
      simpa [Subgraph.edgeSet_map,
        Set.ncard_image_of_injective _ (Sym2.map.injective hf)] using hK
    have hle := le_twoDensity_of_subgraph (K.map f) hK'
    simpa [Subgraph.edgeSet_map,
      Set.ncard_image_of_injective _ (Sym2.map.injective hf),
      Set.ncard_image_of_injective _ hf] using hle
  · by_cases h1 : L₁.edgeSet.ncard = 1
    · rw [twoDensity_of_ncard_eq_one h1]
      obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (by lia : L₁.edgeSet.ncard ≠ 0)
      induction e using Sym2.ind with | _ u v =>
      rw [L₁.mem_edgeSet] at he
      exact one_half_le_twoDensity_of_edgeSet_nonempty
        ⟨s(f u, f v), (L₂.mem_edgeSet).mpr (f.map_adj he)⟩
    · rw [twoDensity_of_ncard_eq_zero (by lia)]
      exact twoDensity_nonneg L₂

/-- A graph embedding into a graph on a finite vertex type preserves `≤` on `twoDensity`. -/
theorem Embedding.twoDensity_le {W₁ W₂ : Type*} [Finite W₂] {L₁ : SimpleGraph W₁}
    {L₂ : SimpleGraph W₂} (f : L₁ ↪g L₂) : L₁.twoDensity ≤ L₂.twoDensity :=
  f.toHom.twoDensity_le_of_injective f.injective

/-- On a finite vertex type, `twoDensity` is monotone with respect to subgraph inclusion
`L₁ ≤ L₂`. -/
theorem twoDensity_mono {W : Type*} [Finite W] {L₁ L₂ : SimpleGraph W} (h : L₁ ≤ L₂) :
    L₁.twoDensity ≤ L₂.twoDensity :=
  (Hom.ofLE h).twoDensity_le_of_injective Function.injective_id

/-! ### 4. Complete-Graph Evaluations and Superthreshold Copy-Scale Divergence -/

/-- The complete graph `⊤` on `Fin 2` ($K_2$) has `2`-density `1 / 2`. -/
theorem twoDensity_top_fin_two : (⊤ : SimpleGraph (Fin 2)).twoDensity = 1 / 2 := by
  have hedge : (⊤ : SimpleGraph (Fin 2)).edgeSet = {s(0, 1)} := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    fin_cases a <;> fin_cases b <;> decide
  have hcard : (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard = 1 := by
    rw [hedge, Set.ncard_singleton]
  exact twoDensity_of_ncard_eq_one hcard

/-- The complete graph `⊤` on `Fin 3` ($K_3$) has `2`-density `2`. -/
theorem twoDensity_top_fin_three : (⊤ : SimpleGraph (Fin 3)).twoDensity = 2 := by
  have hedge : (⊤ : SimpleGraph (Fin 3)).edgeSet = {s(0, 1), s(0, 2), s(1, 2)} := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    fin_cases a <;> fin_cases b <;> decide
  have hcard : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := by
    rw [Set.ncard_eq_three]
    exact ⟨s(0, 1), s(0, 2), s(1, 2), by decide, by decide, by decide, hedge⟩
  apply le_antisymm
  · refine twoDensity_le_of_forall (by lia) (by norm_num) fun K hK ↦ ?_
    have hv_ge : 3 ≤ K.verts.ncard :=
      Subgraph.three_le_ncard_verts_of_two_le_ncard_edgeSet K hK
    have hv_le : K.verts.ncard ≤ 3 := by
      simpa using K.verts.ncard_le_card
    have hv_eq : K.verts.ncard = 3 := by lia
    have he_le : K.edgeSet.ncard ≤ 3 :=
      (Set.ncard_le_ncard K.edgeSet_subset).trans_eq hcard
    have he_real : (K.edgeSet.ncard : ℝ) ≤ 3 := by exact_mod_cast he_le
    rw [hv_eq]
    linarith
  · have htop := le_twoDensity_self (L := (⊤ : SimpleGraph (Fin 3))) (by lia)
    rw [hcard, Nat.card_fin] at htop
    norm_num at htop ⊢
    exact htop

/-- In the superthreshold regime `p n * (n : ℝ) ^ (1 / L.twoDensity) → +∞` with `p n > 0`
eventually, the expected copy-per-edge scale
`(n : ℝ) ^ K.verts.ncard * (p n) ^ K.edgeSet.ncard / (p n * (n : ℝ) ^ 2)` diverges to `+∞` for
every subgraph `K : L.Subgraph` with at least two edges. -/
theorem tendsto_expected_copy_scale_of_tendsto_twoDensity {W : Type*} [Finite W]
    {L : SimpleGraph W} (K : L.Subgraph) (hK : 2 ≤ K.edgeSet.ncard) {p : ℕ → ℝ}
    (hp_pos : ∀ᶠ n in Filter.atTop, 0 < p n)
    (hp_thr : Filter.Tendsto (fun n : ℕ ↦ p n * (n : ℝ) ^ (1 / L.twoDensity))
      Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ K.verts.ncard * (p n) ^ K.edgeSet.ncard / (p n * (n : ℝ) ^ 2))
      Filter.atTop Filter.atTop := by
  set v : ℕ := K.verts.ncard
  set e : ℕ := K.edgeSet.ncard
  have hv : 3 ≤ v := Subgraph.three_le_ncard_verts_of_two_le_ncard_edgeSet K hK
  have he1_pos : (0 : ℝ) < (e : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (e : ℝ) := by exact_mod_cast hK
    linarith
  have hv2_pos : (0 : ℝ) < (v : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
    linarith
  have hratio_pos : 0 < ((e : ℝ) - 1) / ((v : ℝ) - 2) := div_pos he1_pos hv2_pos
  have hratio_le : ((e : ℝ) - 1) / ((v : ℝ) - 2) ≤ L.twoDensity :=
    le_twoDensity_of_subgraph K hK
  have hexp_le : 1 / L.twoDensity ≤ ((v : ℝ) - 2) / ((e : ℝ) - 1) := by
    simpa [one_div_div] using one_div_le_one_div_of_le hratio_pos hratio_le
  have hpow_atTop :
      Filter.Tendsto (fun n : ℕ ↦ (p n * (n : ℝ) ^ (1 / L.twoDensity)) ^ (e - 1))
        Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by lia : e - 1 ≠ 0)).comp hp_thr
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hpow_atTop
  filter_upwards [hp_pos, Filter.eventually_ge_atTop 1] with n hpn hn1
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set α : ℝ := ((v : ℝ) - 2) / ((e : ℝ) - 1)
  have hrpow_le : (n : ℝ) ^ (1 / L.twoDensity) ≤ (n : ℝ) ^ α :=
    Real.rpow_le_rpow_of_exponent_le hn_one hexp_le
  have hbase_nonneg : 0 ≤ p n * (n : ℝ) ^ (1 / L.twoDensity) := by positivity
  have hbase_le : p n * (n : ℝ) ^ (1 / L.twoDensity) ≤ p n * (n : ℝ) ^ α :=
    mul_le_mul_of_nonneg_left hrpow_le hpn.le
  have hpow_le :
      (p n * (n : ℝ) ^ (1 / L.twoDensity)) ^ (e - 1) ≤ (p n * (n : ℝ) ^ α) ^ (e - 1) :=
    pow_le_pow_left₀ hbase_nonneg hbase_le (e - 1)
  have he_cast : ((e - 1 : ℕ) : ℝ) = (e : ℝ) - 1 := by
    rw [Nat.cast_sub (by lia : 1 ≤ e), Nat.cast_one]
  have hv_cast : ((v - 2 : ℕ) : ℝ) = (v : ℝ) - 2 := by
    rw [Nat.cast_sub (by lia : 2 ≤ v), Nat.cast_ofNat]
  have hα_mul : α * ((e - 1 : ℕ) : ℝ) = ((v - 2 : ℕ) : ℝ) := by
    rw [he_cast, hv_cast]
    exact div_mul_cancel₀ ((v : ℝ) - 2) he1_pos.ne'
  have hrpow_pow : ((n : ℝ) ^ α) ^ (e - 1) = (n : ℝ) ^ (v - 2) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ α) (e - 1), ← Real.rpow_mul hn_pos.le, hα_mul,
      Real.rpow_natCast]
  have hv_pow : (n : ℝ) ^ v = (n : ℝ) ^ (v - 2) * (n : ℝ) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel (by lia : 2 ≤ v)]
  have he_pow : (p n) ^ e = (p n) ^ (e - 1) * p n := by
    rw [← pow_succ, Nat.sub_add_cancel (by lia : 1 ≤ e)]
  have hident :
      (p n * (n : ℝ) ^ α) ^ (e - 1) = (n : ℝ) ^ v * (p n) ^ e / (p n * (n : ℝ) ^ 2) := by
    have hdenom_ne : p n * (n : ℝ) ^ 2 ≠ 0 := by positivity
    rw [mul_pow, hrpow_pow, hv_pow, he_pow, eq_div_iff hdenom_ne]
    ring
  exact hpow_le.trans_eq hident

end SimpleGraph
