module

public import PaperLib.Combinatorics.GirthRamseyTheory.BernoulliGraph
public import PaperLib.Combinatorics.Hypergraph.Uniform
public import PaperLib.Combinatorics.Ramsey.PartitionRegular
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.Combinatorics.HypergraphRegularity.RamseyContainers
import PaperLib.Combinatorics.HypergraphRegularity.RandomRadoProof
import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
import PaperLib.Combinatorics.Ramsey.VanDerWaerden

/-!
# Sparse Random Hypergraph Ramsey and Random Rado Threshold Theorems

This module develops the (under standard Lean axioms) density, star-forest, irredundant
partition-regularity, and
binomial Ramsey/Rado probability APIs on `TauCeti.UniformHypergraph` and `Matrix`, proves the
Rödl–Ruciński / Friedgut–Rödl–Schacht / Conlon–Gowers sparse random hypergraph Ramsey 1-statement
under standard Lean axioms via hypergraph containers, registers the sparse random Rado 1-statement
as a
`PaperLib` megatheorem pillar, and proves their standard specializations alongside base cases in
standard Lean axioms and sharpness counterexamples.

## Main declarations

- **Hypergraph density, star forests, and binomial Ramsey API (`TauCeti.UniformHypergraph`)**:
  `maxDensity`, `IsStarForest`, `starFin3`, `colorSubhypergraph`, `ofFinset`, `IsRamseyFor`,
  `binomialRamseyProb`, and their `_def`/`_iff`, positivity, exact simplex/triangle evaluation,
  and `p ∈ {0, 1}` probability lemmas.
- **Irredundant partition-regularity, `m_1(A)`, and binomial Rado API (`Matrix`)**:
  `IsIrredundantPartitionRegular`, `pairDiffMatrix`, `oneDensity`, `IsRadoFor`, `binomialRadoProb`,
  exact evaluations for `arithProgMatrix ℤ` and `schurMatrix ℤ`, and `p ∈ {0, 1}` calculus.
- **Megatheorems and corollaries**: `TauCeti.UniformHypergraph.random_hypergraph_ramsey`,
  `random_simplex_ramsey`, `random_triangle_ramsey`, `Matrix.random_rado`,
  `Matrix.random_vanDerWaerden_three`, `Matrix.random_schur`.
- **Base cases and sharpness counterexamples (under standard Lean axioms)**: deterministic `p ≡ 1`
  limits (via
  hypergraph Ramsey, van der Waerden, and Brauer), 1-color witnesses, `p ≡ 0` refutations, and
  sharpness witnesses (`starFin3`, `pairDiffMatrix`, `doubleValueMatrix ℤ`).

## References

* Rajko Nenadov, *Simplified dense model theorem for random discrete structures*,
  arXiv:2610.39176 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset

/-! ### Private Bernoulli-indicator probability helpers -/

section BernoulliHelpers

private lemma sum_indicator_bernoulliWeight_nonneg {α : Type*} [DecidableEq α]
    (ground : Finset α) (P : Finset α → Prop) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    0 ≤ ∑ S ∈ ground.powerset, Set.indicator {S | P S} (Finset.bernoulliWeight p ground) S := by
  refine sum_nonneg fun S _ ↦ ?_
  by_cases hS : P S
  · rw [Set.indicator_of_mem hS]; exact Finset.bernoulliWeight_nonneg hp₀ hp₁ _ _
  · rw [Set.indicator_of_notMem hS]

private lemma sum_indicator_bernoulliWeight_le_one {α : Type*} [DecidableEq α]
    (ground : Finset α) (P : Finset α → Prop) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    ∑ S ∈ ground.powerset, Set.indicator {S | P S} (Finset.bernoulliWeight p ground) S ≤ 1 := by
  calc ∑ S ∈ ground.powerset, Set.indicator {S | P S} (Finset.bernoulliWeight p ground) S
      ≤ ∑ S ∈ ground.powerset, Finset.bernoulliWeight p ground S := by
        refine sum_le_sum fun S _ ↦ ?_
        by_cases hS : P S
        · rw [Set.indicator_of_mem hS]
        · rw [Set.indicator_of_notMem hS]; exact Finset.bernoulliWeight_nonneg hp₀ hp₁ _ _
    _ = 1 := Finset.sum_bernoulliWeight_powerset p _

private lemma sum_indicator_bernoulliWeight_zero {α : Type*} [DecidableEq α]
    (ground : Finset α) (P : Finset α → Prop) (h0 : ¬ P ∅) :
    ∑ S ∈ ground.powerset, Set.indicator {S | P S} (Finset.bernoulliWeight 0 ground) S = 0 := by
  refine sum_eq_zero fun S _ ↦ ?_
  by_cases hS : S = ∅
  · subst hS; exact Set.indicator_of_notMem h0 _
  · have hpos : #S ≠ 0 := card_ne_zero.mpr (ne_empty_iff_nonempty.mp hS)
    have hw : Finset.bernoulliWeight 0 ground S = 0 := by
      rw [Finset.bernoulliWeight_def, zero_pow hpos, zero_mul]
    by_cases hmem : P S
    · rw [Set.indicator_of_mem hmem, hw]
    · exact Set.indicator_of_notMem hmem _

private lemma sum_indicator_bernoulliWeight_one {α : Type*} [DecidableEq α]
    (ground : Finset α) (P : Finset α → Prop) (hg : P ground) :
    ∑ S ∈ ground.powerset, Set.indicator {S | P S} (Finset.bernoulliWeight 1 ground) S = 1 := by
  rw [sum_eq_single ground]
  · rw [Set.indicator_of_mem hg, Finset.bernoulliWeight_self, one_pow]
  · intro S hS hne
    have hsub : S ⊆ ground := mem_powerset.mp hS
    have hsdiff : (ground \ S).Nonempty := sdiff_nonempty.mpr fun h ↦ hne (Subset.antisymm hsub h)
    have hw : Finset.bernoulliWeight 1 ground S = 0 := by
      rw [Finset.bernoulliWeight_def, sub_self, zero_pow (card_ne_zero.mpr hsdiff), mul_zero]
    by_cases hmem : P S
    · rw [Set.indicator_of_mem hmem, hw]
    · exact Set.indicator_of_notMem hmem _
  · intro hnot; exact absurd (mem_powerset_self ground) hnot

end BernoulliHelpers

/-! ### 1. Hypergraph `k`-Density, Star Forests, and Binomial Ramsey Probability -/

namespace TauCeti.UniformHypergraph

section MaxDensity

variable {k : ℕ} {U : Type*} [DecidableEq U]

/-- The maximum `k`-density
`m_k(F) = sup_{E' ⊆ F.edges, 2 ≤ #E'} (#E' - 1) / (#(E'.biUnion id) - k)` of a `k`-uniform
hypergraph `F`, returning `0` when `#F.edges < 2`. -/
noncomputable def maxDensity (F : UniformHypergraph k U) : ℝ :=
  sSup ((fun E' : Finset (Finset U) ↦
    ((#E' : ℝ) - 1) / ((#(E'.biUnion id) : ℝ) - (k : ℝ))) '' {E' | E' ⊆ F.edges ∧ 2 ≤ #E'})

/-- Definitional equality unfolding `F.maxDensity`. -/
lemma maxDensity_def (F : UniformHypergraph k U) :
    F.maxDensity =
      sSup ((fun E' : Finset (Finset U) ↦
        ((#E' : ℝ) - 1) / ((#(E'.biUnion id) : ℝ) - (k : ℝ))) ''
          {E' | E' ⊆ F.edges ∧ 2 ≤ #E'}) := by rfl

private lemma k_add_one_le_card_biUnion {F : UniformHypergraph k U} {E' : Finset (Finset U)}
    (hsub : E' ⊆ F.edges) (hcard : 2 ≤ #E') : k + 1 ≤ #(E'.biUnion id) := by
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := one_lt_card.mp (by omega : 1 < #E')
  have hc₁ : #e₁ = k := F.edge_card e₁ (hsub he₁)
  have hc₂ : #e₂ = k := F.edge_card e₂ (hsub he₂)
  have hnot_sub : ¬ e₂ ⊆ e₁ := fun h ↦ hne (eq_of_subset_of_card_le h (by omega)).symm
  obtain ⟨v, hv₂, hv₁⟩ := not_subset.mp hnot_sub
  have hins_sub : insert v e₁ ⊆ E'.biUnion id := fun x hx ↦ by
    rcases mem_insert.mp hx with rfl | hx₁
    · exact mem_biUnion.mpr ⟨e₂, he₂, hv₂⟩
    · exact mem_biUnion.mpr ⟨e₁, he₁, hx₁⟩
  calc k + 1 = #(insert v e₁) := by rw [card_insert_of_notMem hv₁, hc₁]
    _ ≤ #(E'.biUnion id) := card_le_card hins_sub

private lemma maxDensity_set_finite (F : UniformHypergraph k U) :
    ((fun E' : Finset (Finset U) ↦
      ((#E' : ℝ) - 1) / ((#(E'.biUnion id) : ℝ) - (k : ℝ))) ''
        {E' | E' ⊆ F.edges ∧ 2 ≤ #E'}).Finite :=
  Set.Finite.image _ <| (F.edges.powerset.finite_toSet).subset fun _ h ↦ mem_powerset.mpr h.1

/-- Every subcollection `E' ⊆ F.edges` with `2 ≤ #E'` bounds `F.maxDensity` from below. -/
lemma le_maxDensity_of_subset {F : UniformHypergraph k U} {E' : Finset (Finset U)}
    (hsub : E' ⊆ F.edges) (hcard : 2 ≤ #E') :
    ((#E' : ℝ) - 1) / ((#(E'.biUnion id) : ℝ) - (k : ℝ)) ≤ F.maxDensity := by
  rw [maxDensity_def]
  exact le_csSup (maxDensity_set_finite F).bddAbove ⟨E', ⟨hsub, hcard⟩, rfl⟩

/-- Upper bound criterion for `F.maxDensity`: if `0 ≤ c` and every `E' ⊆ F.edges` with `2 ≤ #E'`
has ratio at most `c`, then `F.maxDensity ≤ c`. -/
lemma maxDensity_le_of_forall {F : UniformHypergraph k U} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ E' ⊆ F.edges, 2 ≤ #E' →
      ((#E' : ℝ) - 1) / ((#(E'.biUnion id) : ℝ) - (k : ℝ)) ≤ c) :
    F.maxDensity ≤ c := by
  rw [maxDensity_def]
  refine Real.sSup_le ?_ hc
  rintro _ ⟨E', ⟨hsub, hcard⟩, rfl⟩
  exact h E' hsub hcard

/-- The maximum `k`-density of any `k`-uniform hypergraph is nonnegative. -/
theorem maxDensity_nonneg (F : UniformHypergraph k U) : 0 ≤ F.maxDensity := by
  rw [maxDensity_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨E', ⟨hsub, hcard⟩, rfl⟩
  have hnum : (0 : ℝ) ≤ (#E' : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (#E' : ℝ) := by exact_mod_cast hcard
    linarith
  have hden : (0 : ℝ) ≤ (#(E'.biUnion id) : ℝ) - (k : ℝ) := by
    have : ((k + 1 : ℕ) : ℝ) ≤ (#(E'.biUnion id) : ℝ) := by
      exact_mod_cast k_add_one_le_card_biUnion hsub hcard
    push_cast at this; linarith
  exact div_nonneg hnum hden

/-- Any `k`-uniform hypergraph with fewer than `2` hyperedges has `maxDensity = 0`. -/
theorem maxDensity_eq_zero_of_card_lt_two {F : UniformHypergraph k U} (hF : #F.edges < 2) :
    F.maxDensity = 0 := by
  rw [maxDensity_def]
  have hempty : {E' : Finset (Finset U) | E' ⊆ F.edges ∧ 2 ≤ #E'} = ∅ := by
    ext E'
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hsub hcard; have := card_le_card hsub; omega
  rw [hempty, Set.image_empty, Real.sSup_empty]

/-- Any `k`-uniform hypergraph with at least `2` hyperedges has strictly positive `maxDensity`. -/
theorem maxDensity_pos_of_two_le_card_edges {F : UniformHypergraph k U} (hF : 2 ≤ #F.edges) :
    0 < F.maxDensity := by
  have hnum : (0 : ℝ) < (#F.edges : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (#F.edges : ℝ) := by exact_mod_cast hF
    linarith
  have hden : (0 : ℝ) < (#(F.edges.biUnion id) : ℝ) - (k : ℝ) := by
    have : ((k + 1 : ℕ) : ℝ) ≤ (#(F.edges.biUnion id) : ℝ) := by
      exact_mod_cast k_add_one_le_card_biUnion Subset.rfl hF
    push_cast at this; linarith
  exact (div_pos hnum hden).trans_le (le_maxDensity_of_subset Subset.rfl hF)

end MaxDensity

/-- Exact maximum `k`-density of the complete `k`-uniform `(k + 1)`-simplex:
`(complete k (Fin (k + 1))).maxDensity = k` for all `k : ℕ`. -/
theorem maxDensity_complete_simplex (k : ℕ) :
    (complete k (Fin (k + 1))).maxDensity = (k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [maxDensity_eq_zero_of_card_lt_two]
    · simp
    · rw [card_edges_complete, Fintype.card_fin]; decide
  · have hcards : #(complete k (Fin (k + 1))).edges = k + 1 := by
      rw [card_edges_complete, Fintype.card_fin, Nat.choose_succ_self_right]
    have hbiU : ∀ E' ⊆ (complete k (Fin (k + 1))).edges, 2 ≤ #E' →
        #(E'.biUnion id) = k + 1 := fun E' hsub h2 ↦ by
      have hge := k_add_one_le_card_biUnion hsub h2
      have hle : #(E'.biUnion id) ≤ k + 1 := by simpa using card_le_univ (E'.biUnion id)
      omega
    refine le_antisymm (maxDensity_le_of_forall (Nat.cast_nonneg k) fun E' hsub h2 ↦ ?_) ?_
    · have hE'le : (#E' : ℝ) ≤ (k : ℝ) + 1 := by
        exact_mod_cast (card_le_card hsub).trans_eq hcards
      rw [hbiU E' hsub h2]; push_cast
      have hden : ((k : ℝ) + 1) - (k : ℝ) = 1 := by ring
      rw [hden, div_one]; linarith
    · have h2 : 2 ≤ #(complete k (Fin (k + 1))).edges := by omega
      have hle := le_maxDensity_of_subset (F := complete k (Fin (k + 1))) Subset.rfl h2
      rw [hbiU _ Subset.rfl h2, hcards] at hle; push_cast at hle
      have hsimp : (((k : ℝ) + 1) - 1) / (((k : ℝ) + 1) - (k : ℝ)) = (k : ℝ) := by ring
      rwa [hsimp] at hle

/-- Exact `2`-density of the triangle `K_3`: `(complete 2 (Fin 3)).maxDensity = 2`. -/
theorem maxDensity_complete_two_fin_three : (complete 2 (Fin 3)).maxDensity = 2 := by
  simpa using maxDensity_complete_simplex 2

section StarForest

variable {k : ℕ} {U : Type*}

/-- A `k`-uniform hypergraph `F` is a **star forest** if its hyperedges partition across
vertex-disjoint fibers `comp⁻¹(i)` such that each nonempty fiber has a common center vertex
incident to every hyperedge in that fiber. For `k = 2`, this is precisely the graph-theoretic
property that every connected component of `F` is a star. -/
def IsStarForest (F : UniformHypergraph k U) : Prop :=
  ∃ comp : U → ℕ,
    ∀ e ∈ F.edges, ∃ i : ℕ, (∀ x ∈ e, comp x = i) ∧
      ∃ c ∈ e, ∀ e' ∈ F.edges, (∀ x ∈ e', comp x = i) → c ∈ e'

/-- Definitional equality unfolding `F.IsStarForest`. -/
lemma isStarForest_def (F : UniformHypergraph k U) :
    F.IsStarForest =
      (∃ comp : U → ℕ, ∀ e ∈ F.edges, ∃ i : ℕ, (∀ x ∈ e, comp x = i) ∧
        ∃ c ∈ e, ∀ e' ∈ F.edges, (∀ x ∈ e', comp x = i) → c ∈ e') := by rfl

/-- Equivalence characterization of `F.IsStarForest`. -/
@[simp, grind =]
lemma isStarForest_iff {F : UniformHypergraph k U} :
    F.IsStarForest ↔
      ∃ comp : U → ℕ, ∀ e ∈ F.edges, ∃ i : ℕ, (∀ x ∈ e, comp x = i) ∧
        ∃ c ∈ e, ∀ e' ∈ F.edges, (∀ x ∈ e', comp x = i) → c ∈ e' := by rfl

/-- The `2`-edge star `K_{1, 2}` on `Fin 3` with center `0` and edges `{0, 1}, {0, 2}`. -/
def starFin3 : UniformHypergraph 2 (Fin 3) where
  edges := {{0, 1}, {0, 2}}
  edge_card e he := by
    simp only [mem_insert, mem_singleton] at he; rcases he with rfl | rfl <;> decide

/-- Explicit edge set of `starFin3`. -/
lemma starFin3_edges : starFin3.edges = {{0, 1}, {0, 2}} := by rfl

/-- Positive non-vacuity witness for `IsStarForest`: `starFin3` (`K_{1, 2}`) is a star forest. -/
theorem isStarForest_star_fin3 : starFin3.IsStarForest := by
  refine isStarForest_iff.mpr
    ⟨fun _ ↦ 0, fun e he ↦ ⟨0, fun _ _ ↦ rfl, 0, ?_, fun e' he' _ ↦ ?_⟩⟩
  · rw [starFin3_edges] at he; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl <;> decide
  · rw [starFin3_edges] at he'; simp only [mem_insert, mem_singleton] at he'
    rcases he' with rfl | rfl <;> decide

/-- Negative non-tautology witness for `IsStarForest`: the triangle `K_3` is not a star forest. -/
theorem not_isStarForest_complete_two_fin3 : ¬ (complete 2 (Fin 3)).IsStarForest := by
  rw [isStarForest_iff]
  rintro ⟨comp, h⟩
  have hmem : ∀ s : Finset (Fin 3), #s = 2 → s ∈ (complete 2 (Fin 3)).edges :=
    fun _ hs ↦ mem_edges_complete.mpr hs
  obtain ⟨i01, hc01, c, hc_mem, hc_all⟩ := h {0, 1} (hmem _ (by decide))
  obtain ⟨i12, hc12, -⟩ := h {1, 2} (hmem _ (by decide))
  obtain ⟨i02, hc02, -⟩ := h {0, 2} (hmem _ (by decide))
  have hi12 : i12 = i01 := (hc12 1 (by decide)).symm.trans (hc01 1 (by decide))
  have hi02 : i02 = i01 := ((hc02 2 (by decide)).symm.trans (hc12 2 (by decide))).trans hi12
  have hc12' := hc_all {1, 2} (hmem _ (by decide)) fun x hx ↦ (hc12 x hx).trans hi12
  have hc02' := hc_all {0, 2} (hmem _ (by decide)) fun x hx ↦ (hc02 x hx).trans hi02
  fin_cases c <;> simp at hc_mem hc12' hc02'

end StarForest

section BinomialRamsey

variable {k : ℕ} {U V : Type*}

/-- The `c`-monochromatic subhypergraph of `H` under an edge coloring `χ : Finset V → κ`. -/
def colorSubhypergraph {κ : Type*} [DecidableEq κ]
    (H : UniformHypergraph k V) (χ : Finset V → κ) (c : κ) : UniformHypergraph k V where
  edges := H.edges.filter fun e ↦ χ e = c
  edge_card e he := H.edge_card e (mem_filter.mp he).1

/-- Definitional equality unfolding `H.colorSubhypergraph χ c`. -/
lemma colorSubhypergraph_def {κ : Type*} [DecidableEq κ]
    (H : UniformHypergraph k V) (χ : Finset V → κ) (c : κ) :
    H.colorSubhypergraph χ c =
      ⟨H.edges.filter fun e ↦ χ e = c, fun e he ↦ H.edge_card e (mem_filter.mp he).1⟩ := by rfl

/-- An edge belongs to `H.colorSubhypergraph χ c` iff it lies in `H` and has color `c`. -/
@[simp, grind =]
lemma mem_colorSubhypergraph_edges_iff {κ : Type*} [DecidableEq κ]
    {H : UniformHypergraph k V} {χ : Finset V → κ} {c : κ} {e : Finset V} :
    e ∈ (H.colorSubhypergraph χ c).edges ↔ e ∈ H.edges ∧ χ e = c := by
  rw [colorSubhypergraph_def, mem_filter]

/-- The `k`-uniform hypergraph on `V` retaining all `k`-element subsets from `G`. -/
def ofFinset (k : ℕ) (G : Finset (Finset V)) : UniformHypergraph k V where
  edges := G.filter fun e ↦ #e = k
  edge_card _ he := (mem_filter.mp he).2

/-- Definitional equality unfolding `ofFinset k G`. -/
lemma ofFinset_def (k : ℕ) (G : Finset (Finset V)) :
    ofFinset k G = ⟨G.filter fun e ↦ #e = k, fun _ he ↦ (mem_filter.mp he).2⟩ := by rfl

/-- An edge belongs to `ofFinset k G` iff it lies in `G` and has cardinality `k`. -/
@[simp, grind =]
lemma mem_ofFinset_edges_iff {G : Finset (Finset V)} {e : Finset V} :
    e ∈ (ofFinset k G).edges ↔ e ∈ G ∧ #e = k := by
  rw [ofFinset_def, mem_filter]

/-- Filtering the empty edge family produces the empty `k`-uniform hypergraph. -/
@[simp]
lemma ofFinset_empty (k : ℕ) (V : Type*) : ofFinset k (∅ : Finset (Finset V)) = empty k V := by
  ext e; simp

/-- `ofFinset k` applied to the edge set of `complete k V` recovers `complete k V`. -/
@[simp]
lemma ofFinset_complete_edges (k : ℕ) (V : Type*) [Fintype V] :
    ofFinset k (complete k V).edges = complete k V := by
  ext e; simp only [mem_ofFinset_edges_iff, mem_edges_complete, and_self]

/-- A `k`-uniform hypergraph `H` is **`q`-Ramsey for `F`** (`H → (F)_q`) if every `q`-coloring
`χ : Finset V → Fin q` of its hyperedges admits a color `c : Fin q` such that `F` embeds into
`H.colorSubhypergraph χ c`. -/
def IsRamseyFor [DecidableEq V] (q : ℕ)
    (F : UniformHypergraph k U) (H : UniformHypergraph k V) : Prop :=
  ∀ χ : Finset V → Fin q, ∃ c : Fin q, F.Embeds (H.colorSubhypergraph χ c)

/-- Definitional equality unfolding `IsRamseyFor q F H`. -/
lemma isRamseyFor_def [DecidableEq V] (q : ℕ)
    (F : UniformHypergraph k U) (H : UniformHypergraph k V) :
    IsRamseyFor q F H =
      (∀ χ : Finset V → Fin q, ∃ c : Fin q, F.Embeds (H.colorSubhypergraph χ c)) := by rfl

/-- Equivalence characterization of `IsRamseyFor q F H`. -/
@[simp, grind =]
lemma isRamseyFor_iff [DecidableEq V] {q : ℕ}
    {F : UniformHypergraph k U} {H : UniformHypergraph k V} :
    IsRamseyFor q F H ↔
      ∀ χ : Finset V → Fin q, ∃ c : Fin q, F.Embeds (H.colorSubhypergraph χ c) := by rfl

/-- Probability under the binomial random `k`-uniform hypergraph `G^{(k)}(n, p)` on `Fin n` that
every `q`-coloring of its hyperedges admits a monochromatic embedding of `F`. -/
noncomputable def binomialRamseyProb (F : UniformHypergraph k U) (q n : ℕ) (p : ℝ) : ℝ :=
  ∑ G ∈ (complete k (Fin n)).edges.powerset,
    Set.indicator {G | IsRamseyFor q F (ofFinset k G)}
      (Finset.bernoulliWeight p (complete k (Fin n)).edges) G

/-- Definitional equality unfolding `F.binomialRamseyProb q n p`. -/
lemma binomialRamseyProb_def (F : UniformHypergraph k U) (q n : ℕ) (p : ℝ) :
    F.binomialRamseyProb q n p =
      ∑ G ∈ (complete k (Fin n)).edges.powerset,
        Set.indicator {G | IsRamseyFor q F (ofFinset k G)}
          (Finset.bernoulliWeight p (complete k (Fin n)).edges) G := by rfl

/-- For `0 ≤ p ≤ 1`, the binomial Ramsey probability is nonnegative. -/
theorem binomialRamseyProb_nonneg (F : UniformHypergraph k U) (q n : ℕ) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : 0 ≤ F.binomialRamseyProb q n p :=
  sum_indicator_bernoulliWeight_nonneg _ _ hp₀ hp₁

/-- For `0 ≤ p ≤ 1`, the binomial Ramsey probability is at most `1`. -/
theorem binomialRamseyProb_le_one (F : UniformHypergraph k U) (q n : ℕ) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : F.binomialRamseyProb q n p ≤ 1 :=
  sum_indicator_bernoulliWeight_le_one _ _ hp₀ hp₁

/-- Negative witness for `IsRamseyFor`: for `1 ≤ q` and any `F` with at least one hyperedge, the
empty hypergraph is not `q`-Ramsey for `F`. -/
lemma not_isRamseyFor_empty [DecidableEq V] {q : ℕ} (hq : 1 ≤ q)
    {F : UniformHypergraph k U} (hF : F.edges.Nonempty) : ¬ IsRamseyFor q F (empty k V) := by
  intro hR
  obtain ⟨c, hEmb⟩ := isRamseyFor_iff.mp hR fun _ ↦ ⟨0, hq⟩
  obtain ⟨f, hf⟩ := embeds_iff.mp hEmb
  obtain ⟨-, hfhom⟩ := isEmbed_iff.mp hf
  obtain ⟨e, he⟩ := hF
  simpa using hfhom.image_mem he

/-- At `p = 0`, for `1 ≤ q` and any `F` with at least one hyperedge, the binomial Ramsey
probability is `0`. -/
theorem binomialRamseyProb_zero_eq_zero {F : UniformHypergraph k U}
    (hF : F.edges.Nonempty) {q : ℕ} (hq : 1 ≤ q) (n : ℕ) : F.binomialRamseyProb q n 0 = 0 :=
  sum_indicator_bernoulliWeight_zero _ _ (by rw [ofFinset_empty]; exact not_isRamseyFor_empty hq hF)

/-- At `p = 1`, if `complete k (Fin n)` is `q`-Ramsey for `F`, then the binomial Ramsey
probability equals `1`. -/
theorem binomialRamseyProb_one_eq_one_of_isRamseyFor {F : UniformHypergraph k U} {q n : ℕ}
    (hR : IsRamseyFor q F (complete k (Fin n))) : F.binomialRamseyProb q n 1 = 1 :=
  sum_indicator_bernoulliWeight_one _ _ (by rwa [ofFinset_complete_edges])

end BinomialRamsey

end TauCeti.UniformHypergraph

/-! ### 2. Irredundant Partition-Regular Matrices, `m_1(A)`, and Binomial Rado Probability -/

namespace Matrix

section IrredundantPartitionRegular

variable {m n : Type*} [Fintype n]

/-- An integer matrix `A : Matrix m n ℤ` is **irredundant and partition-regular** if `A` is
partition-regular over `ℕ+` (`Matrix.IsPartitionRegular`) and no two distinct coordinates are forced
equal on `ker(A ⊗ ℚ)`. -/
def IsIrredundantPartitionRegular (A : Matrix m n ℤ) : Prop :=
  A.IsPartitionRegular ∧
    ∀ i j : n, i ≠ j → ∃ x : n → ℚ, (A.map (Int.cast : ℤ → ℚ)).mulVec x = 0 ∧ x i ≠ x j

/-- Definitional equality unfolding `A.IsIrredundantPartitionRegular`. -/
lemma isIrredundantPartitionRegular_def (A : Matrix m n ℤ) :
    A.IsIrredundantPartitionRegular =
      (A.IsPartitionRegular ∧
        ∀ i j : n, i ≠ j → ∃ x : n → ℚ, (A.map (Int.cast : ℤ → ℚ)).mulVec x = 0 ∧ x i ≠ x j) := by
  rfl

/-- Equivalence characterization of `A.IsIrredundantPartitionRegular`. -/
@[simp, grind =]
lemma isIrredundantPartitionRegular_iff {A : Matrix m n ℤ} :
    A.IsIrredundantPartitionRegular ↔
      A.IsPartitionRegular ∧
        ∀ i j : n, i ≠ j → ∃ x : n → ℚ, (A.map (Int.cast : ℤ → ℚ)).mulVec x = 0 ∧ x i ≠ x j := by
  rfl

private lemma map_intCast_arithProgMatrix :
    (arithProgMatrix ℤ).map (Int.cast : ℤ → ℚ) = arithProgMatrix ℚ := by
  ext u j; fin_cases j <;> simp [arithProgMatrix_apply]

private lemma map_intCast_schurMatrix :
    (schurMatrix ℤ).map (Int.cast : ℤ → ℚ) = schurMatrix ℚ := by
  ext u j; fin_cases j <;> simp [schurMatrix_apply]

private lemma map_intCast_doubleValueMatrix :
    (doubleValueMatrix ℤ).map (Int.cast : ℤ → ℚ) = doubleValueMatrix ℚ := by
  ext u j; fin_cases j <;> simp [doubleValueMatrix_apply]

/-- Positive witness: the `1 × 3` 3-AP matrix `arithProgMatrix ℤ` (`x₀ - 2 x₁ + x₂ = 0`) is
irredundant and partition-regular. -/
theorem isIrredundantPartitionRegular_arithProgMatrix :
    (arithProgMatrix ℤ).IsIrredundantPartitionRegular := by
  refine isIrredundantPartitionRegular_iff.mpr ⟨(isPartitionRegular_map_intCast_iff _).mp
      (map_intCast_arithProgMatrix ▸ isPartitionRegular_arithProgMatrix), fun i j hij ↦ ?_⟩
  refine ⟨![1, 2, 3], ?_, by fin_cases i <;> fin_cases j <;> simp_all⟩
  rw [map_intCast_arithProgMatrix, arithProgMatrix_def, singleEqMatrix_mulVec_eq_zero_iff,
    Fin.sum_univ_three]; norm_num

/-- Positive witness: Schur's `1 × 3` matrix `schurMatrix ℤ` (`x₀ + x₁ - x₂ = 0`) is irredundant
and partition-regular. -/
theorem isIrredundantPartitionRegular_schurMatrix :
    (schurMatrix ℤ).IsIrredundantPartitionRegular := by
  refine isIrredundantPartitionRegular_iff.mpr ⟨(isPartitionRegular_map_intCast_iff _).mp
      (map_intCast_schurMatrix ▸ isPartitionRegular_schurMatrix), fun i j hij ↦ ?_⟩
  refine ⟨![1, 2, 3], ?_, by fin_cases i <;> fin_cases j <;> simp_all⟩
  rw [map_intCast_schurMatrix, schurMatrix_def, singleEqMatrix_mulVec_eq_zero_iff,
    Fin.sum_univ_three]; norm_num

/-- The `1 × 2` equality matrix `[1, -1]` representing `x₀ - x₁ = 0` (partition-regular yet
redundant). -/
def pairDiffMatrix : Matrix Unit (Fin 2) ℤ := singleEqMatrix ![1, -1]

/-- Definitional equality unfolding `pairDiffMatrix`. -/
lemma pairDiffMatrix_def : pairDiffMatrix = singleEqMatrix ![1, -1] := by rfl

/-- Entrywise evaluation of `pairDiffMatrix`. -/
@[simp, grind =]
lemma pairDiffMatrix_apply (u : Unit) (j : Fin 2) :
    pairDiffMatrix u j = (![1, -1] : Fin 2 → ℤ) j := by
  rw [pairDiffMatrix_def, singleEqMatrix_apply]

/-- Negative witness (partition-regularity fails): `doubleValueMatrix ℤ` (`2 x₀ - x₁ = 0`) is not
irredundant partition-regular. -/
theorem not_isIrredundantPartitionRegular_doubleValueMatrix :
    ¬ (doubleValueMatrix ℤ).IsIrredundantPartitionRegular := fun h ↦
  not_isPartitionRegular_doubleValueMatrix
    (map_intCast_doubleValueMatrix ▸
      (isPartitionRegular_map_intCast_iff _).mpr (isIrredundantPartitionRegular_iff.mp h).1)

/-- Negative witness (irredundancy fails): `pairDiffMatrix` (`x₀ - x₁ = 0`) is not irredundant
partition-regular because `x₀ = x₁` holds on its entire rational kernel. -/
theorem not_isIrredundantPartitionRegular_pairDiff :
    ¬ pairDiffMatrix.IsIrredundantPartitionRegular := by
  intro h
  obtain ⟨x, hsol, hne⟩ := (isIrredundantPartitionRegular_iff.mp h).2 0 1 (by decide)
  have h0 := congrFun hsol ()
  simp only [mulVec, dotProduct, map_apply, pairDiffMatrix_apply, Fin.sum_univ_two,
    cons_val_zero, cons_val_one, Int.cast_one, Int.cast_neg, one_mul, neg_mul, Pi.zero_apply] at h0
  exact hne (by linarith)

end IrredundantPartitionRegular

section OneDensity

variable {m n : Type*}

/-- The Rado `1`-density
`m_1(A) = sup_{W ⊆ n} (#W - 1) / (#W - 1 - (rk(A) - rk(A_{Wᶜ})))` over subsets `W` with `2 ≤ #W`
and `rk(A) + 1 < #W + rk(A_{Wᶜ})`. For every irredundant partition-regular matrix, the denominator
positivity guard holds automatically for all `W` with `2 ≤ #W`. -/
noncomputable def oneDensity (A : Matrix m n ℤ) : ℝ :=
  sSup ((fun W : Finset n ↦
    ((#W : ℝ) - 1) / ((#W : ℝ) - 1 -
      (((A.map (Int.cast : ℤ → ℚ)).rank : ℝ) -
        (((A.map (Int.cast : ℤ → ℚ)).submatrix id
          fun j : {j : n // j ∉ W} ↦ j.val).rank : ℝ)))) ''
    {W : Finset n | 2 ≤ #W ∧ (A.map (Int.cast : ℤ → ℚ)).rank + 1 <
      #W + ((A.map (Int.cast : ℤ → ℚ)).submatrix id fun j : {j : n // j ∉ W} ↦ j.val).rank})

/-- Definitional equality unfolding `A.oneDensity`. -/
lemma oneDensity_def (A : Matrix m n ℤ) :
    A.oneDensity =
      sSup ((fun W : Finset n ↦
        ((#W : ℝ) - 1) / ((#W : ℝ) - 1 -
          (((A.map (Int.cast : ℤ → ℚ)).rank : ℝ) -
            (((A.map (Int.cast : ℤ → ℚ)).submatrix id
              fun j : {j : n // j ∉ W} ↦ j.val).rank : ℝ)))) ''
        {W : Finset n | 2 ≤ #W ∧ (A.map (Int.cast : ℤ → ℚ)).rank + 1 <
          #W + ((A.map (Int.cast : ℤ → ℚ)).submatrix id fun j : {j : n // j ∉ W} ↦ j.val).rank}) :=
  by rfl

/-- The Rado `1`-density of any integer matrix is nonnegative. -/
theorem oneDensity_nonneg (A : Matrix m n ℤ) : 0 ≤ A.oneDensity := by
  rw [oneDensity_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨W, ⟨hW2, hguard⟩, rfl⟩
  have hW : (2 : ℝ) ≤ (#W : ℝ) := by exact_mod_cast hW2
  have hg : (((A.map (Int.cast : ℤ → ℚ)).rank : ℝ) + 1) <
      (#W : ℝ) + (((A.map (Int.cast : ℤ → ℚ)).submatrix id
        fun j : {j : n // j ∉ W} ↦ j.val).rank : ℝ) := by exact_mod_cast hguard
  exact div_nonneg (by linarith) (by linarith)

private lemma rank_unit_eq_one_of_exists_ne_zero {r : Type*}
    (B : Matrix Unit r ℚ) (h : ∃ j : r, B () j ≠ 0) : B.rank = 1 := by
  have hle : B.rank ≤ 1 := by simpa using B.rank_le_card_height
  obtain ⟨j, hj⟩ := h
  have hpos : 0 < B.rank := by
    rw [← Matrix.finrank_span_range_col, Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨B.col j, Submodule.subset_span ⟨j, rfl⟩⟩,
      fun hz ↦ hj (congrFun (congrArg Subtype.val hz) ())⟩
  omega

private lemma oneDensity_singleEqMatrix_fin3 {c : Fin 3 → ℤ} (hc : ∀ j, c j ≠ 0) :
    (singleEqMatrix c).oneDensity = 2 := by
  set AQ := (singleEqMatrix c).map (Int.cast : ℤ → ℚ)
  have hAQ_rank : AQ.rank = 1 := rank_unit_eq_one_of_exists_ne_zero AQ
    ⟨0, by simp [AQ, singleEqMatrix_apply, hc 0]⟩
  have hsub_rank : ∀ W : Finset (Fin 3),
      (AQ.submatrix id fun j : {j : Fin 3 // j ∉ W} ↦ j.val).rank =
        if W = univ then 0 else 1 := fun W ↦ by
    split_ifs with hW
    · subst hW
      have : IsEmpty {j : Fin 3 // j ∉ (univ : Finset (Fin 3))} :=
          ⟨fun x ↦ x.property (mem_univ x.val)⟩
      exact Nat.le_zero.mp ((Matrix.rank_le_card_width _).trans_eq Fintype.card_eq_zero)
    · obtain ⟨j, hj⟩ := sdiff_nonempty.mpr fun h ↦ hW (Subset.antisymm (subset_univ _) h)
      exact rank_unit_eq_one_of_exists_ne_zero _
        ⟨⟨j, (mem_sdiff.mp hj).2⟩, by simp [AQ, singleEqMatrix_apply, hc j]⟩
  rw [oneDensity_def]
  refine le_antisymm (Real.sSup_le ?_ (by norm_num)) ?_
  · rintro _ ⟨W, ⟨hW2, -⟩, rfl⟩
    change ((#W : ℝ) - 1) / ((#W : ℝ) - 1 - ((AQ.rank : ℝ) -
      ((AQ.submatrix id fun j : {j : Fin 3 // j ∉ W} ↦ j.val).rank : ℝ))) ≤ 2
    rw [hAQ_rank, hsub_rank W]
    by_cases hW : W = univ
    · subst hW; simp; norm_num
    · have hWcard : #W = 2 := by
        have hle : #W ≤ 3 := by simpa using card_le_univ W
        have hne : #W ≠ 3 := fun h ↦ hW (eq_univ_of_card W (by simpa using h))
        omega
      simp [hW, hWcard]; norm_num
  · refine le_csSup (Set.Finite.image _ (Set.toFinite _)).bddAbove ⟨univ, ⟨by decide, ?_⟩, ?_⟩
    · change AQ.rank + 1 < #(univ : Finset (Fin 3)) +
        (AQ.submatrix id fun j : {j : Fin 3 // j ∉ (univ : Finset (Fin 3))} ↦ j.val).rank
      rw [hAQ_rank, hsub_rank univ]; simp
    · change ((#(univ : Finset (Fin 3)) : ℝ) - 1) / ((#(univ : Finset (Fin 3)) : ℝ) - 1 -
        ((AQ.rank : ℝ) -
          ((AQ.submatrix id fun j : {j : Fin 3 // j ∉ (univ : Finset (Fin 3))} ↦ j.val).rank : ℝ)))
          = 2
      rw [hAQ_rank, hsub_rank univ]; simp; norm_num

/-- Exact Rado `1`-density of the 3-AP matrix: `(arithProgMatrix ℤ).oneDensity = 2`. -/
theorem oneDensity_arithProgMatrix : (arithProgMatrix ℤ).oneDensity = 2 := by
  rw [arithProgMatrix_def]; exact oneDensity_singleEqMatrix_fin3 fun j ↦ by fin_cases j <;> decide

/-- Exact Rado `1`-density of Schur's matrix: `(schurMatrix ℤ).oneDensity = 2`. -/
theorem oneDensity_schurMatrix : (schurMatrix ℤ).oneDensity = 2 := by
  rw [schurMatrix_def]; exact oneDensity_singleEqMatrix_fin3 fun j ↦ by fin_cases j <;> decide

end OneDensity

section BinomialRado

variable {m n : Type*} [Fintype n]

/-- A finite set `S : Finset ℕ` is **`q`-Rado for `A`** (`S → (A)_q`) if every `q`-coloring
`χ : ℕ → Fin q` admits a monochromatic injective solution `x : n → ℕ` in `S` satisfying
`A.mulVec (fun j ↦ (x j : ℤ)) = 0`. -/
def IsRadoFor (q : ℕ) (A : Matrix m n ℤ) (S : Finset ℕ) : Prop :=
  ∀ χ : ℕ → Fin q, ∃ x : n → ℕ,
    (∀ j, x j ∈ S) ∧ Function.Injective x ∧ (∃ c : Fin q, ∀ j, χ (x j) = c) ∧
      A.mulVec (fun j ↦ (x j : ℤ)) = 0

/-- Definitional equality unfolding `IsRadoFor q A S`. -/
lemma isRadoFor_def (q : ℕ) (A : Matrix m n ℤ) (S : Finset ℕ) :
    IsRadoFor q A S =
      (∀ χ : ℕ → Fin q, ∃ x : n → ℕ,
        (∀ j, x j ∈ S) ∧ Function.Injective x ∧ (∃ c : Fin q, ∀ j, χ (x j) = c) ∧
          A.mulVec (fun j ↦ (x j : ℤ)) = 0) := by rfl

/-- Equivalence characterization of `IsRadoFor q A S`. -/
@[simp, grind =]
lemma isRadoFor_iff {q : ℕ} {A : Matrix m n ℤ} {S : Finset ℕ} :
    IsRadoFor q A S ↔
      ∀ χ : ℕ → Fin q, ∃ x : n → ℕ,
        (∀ j, x j ∈ S) ∧ Function.Injective x ∧ (∃ c : Fin q, ∀ j, χ (x j) = c) ∧
          A.mulVec (fun j ↦ (x j : ℤ)) = 0 := by rfl

/-- Probability in the binomial random subset `[N]_p ⊆ {1, ..., N}` that every `q`-coloring of
`[N]_p` admits a monochromatic injective solution `x : n → ℕ` in `[N]_p` to `A x = 0`. -/
noncomputable def binomialRadoProb (A : Matrix m n ℤ) (q N : ℕ) (p : ℝ) : ℝ :=
  ∑ S ∈ (Finset.Icc 1 N).powerset,
    Set.indicator {S | IsRadoFor q A S} (Finset.bernoulliWeight p (Finset.Icc 1 N)) S

/-- Definitional equality unfolding `A.binomialRadoProb q N p`. -/
lemma binomialRadoProb_def (A : Matrix m n ℤ) (q N : ℕ) (p : ℝ) :
    A.binomialRadoProb q N p =
      ∑ S ∈ (Finset.Icc 1 N).powerset,
        Set.indicator {S | IsRadoFor q A S} (Finset.bernoulliWeight p (Finset.Icc 1 N)) S := by rfl

/-- For `0 ≤ p ≤ 1`, the binomial Rado probability is nonnegative. -/
theorem binomialRadoProb_nonneg (A : Matrix m n ℤ) (q N : ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    0 ≤ A.binomialRadoProb q N p :=
  sum_indicator_bernoulliWeight_nonneg _ _ hp₀ hp₁

/-- For `0 ≤ p ≤ 1`, the binomial Rado probability is at most `1`. -/
theorem binomialRadoProb_le_one (A : Matrix m n ℤ) (q N : ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    A.binomialRadoProb q N p ≤ 1 :=
  sum_indicator_bernoulliWeight_le_one _ _ hp₀ hp₁

/-- Negative witness for `IsRadoFor`: for `1 ≤ q` and nonempty column index type `n`, the empty
set is not `q`-Rado for `A`. -/
lemma not_isRadoFor_empty [Nonempty n] {q : ℕ} (hq : 1 ≤ q) (A : Matrix m n ℤ) :
    ¬ IsRadoFor q A ∅ := by
  intro hR
  obtain ⟨x, hx, -⟩ := isRadoFor_iff.mp hR fun _ ↦ ⟨0, hq⟩
  exact notMem_empty (x ‹Nonempty n›.some) (hx ‹Nonempty n›.some)

/-- At `p = 0`, for `1 ≤ q` and nonempty column index type `n`, the binomial Rado probability is
`0`. -/
theorem binomialRadoProb_zero_eq_zero [Nonempty n] (A : Matrix m n ℤ) {q : ℕ} (hq : 1 ≤ q)
    (N : ℕ) : A.binomialRadoProb q N 0 = 0 :=
  sum_indicator_bernoulliWeight_zero _ _ (not_isRadoFor_empty hq A)

/-- At `p = 1`, if `Icc 1 N` is `q`-Rado for `A`, then the binomial Rado probability equals `1`. -/
theorem binomialRadoProb_one_eq_one_of_isRadoFor {A : Matrix m n ℤ} {q N : ℕ}
    (hR : IsRadoFor q A (Finset.Icc 1 N)) : A.binomialRadoProb q N 1 = 1 :=
  sum_indicator_bernoulliWeight_one _ _ hR

end BinomialRado

end Matrix

/-! ### 3. Sparse Random Hypergraph Ramsey 1-Statement -/

namespace TauCeti.UniformHypergraph

/-- **Rödl–Ruciński / Friedgut–Rödl–Schacht / Conlon–Gowers Sparse Random Hypergraph Ramsey
1-Statement**: for every `2 ≤ k`, every `2 ≤ q`, and every finite `k`-uniform hypergraph `F` with
maximum degree at least `2` (`∃ v : U, 2 ≤ F.degree v`) that (when `k = 2`) is not a forest of
stars, there exists `C > 0` such that for every probability sequence `p : ℕ → ℝ` in `[0, 1]`
eventually satisfying `C * (n : ℝ) ^ (-(1 / F.maxDensity)) ≤ p n`, the binomial Ramsey probability
`F.binomialRamseyProb q n (p n)` converges to `1` as `n → ∞`. -/
theorem random_hypergraph_ramsey.{u} {k : ℕ} (hk : 2 ≤ k) {q : ℕ} (hq : 2 ≤ q)
    {U : Type u} [Finite U] [DecidableEq U]
    (F : UniformHypergraph k U) (hΔ : ∃ v : U, 2 ≤ F.degree v)
    (hstar : k = 2 → ¬ F.IsStarForest) :
    ∃ C : ℝ, 0 < C ∧
      ∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n ∧ p n ≤ 1) →
        (∀ᶠ n : ℕ in Filter.atTop, C * (n : ℝ) ^ (-(1 / F.maxDensity)) ≤ p n) →
        Filter.Tendsto (fun n ↦ F.binomialRamseyProb q n (p n)) Filter.atTop (nhds 1) := by
  refine (fun _ ↦ ?_) hstar
  obtain ⟨C, hC, hlim⟩ := tendsto_ramsey_bernoulli_of_density.{u} hk hq F hΔ
    (fun E' hsub h2 ↦ le_maxDensity_of_subset hsub h2)
  refine ⟨C, hC, fun p hp hp_ev ↦ ?_⟩
  have hprob_eq : ∀ n : ℕ, F.binomialRamseyProb q n (p n) =
      ∑ G ∈ (complete k (Fin n)).edges.powerset,
        Set.indicator {G | ∀ χ : Finset (Fin n) → Fin q, ∃ c : Fin q,
          ∃ f : U → Fin n, Function.Injective f ∧
            ∀ e ∈ F.edges, e.image f ∈ G ∧ χ (e.image f) = c}
          (Finset.bernoulliWeight (p n) (complete k (Fin n)).edges) G := fun n ↦ by
    rw [binomialRamseyProb_def]
    refine sum_congr rfl fun G _ ↦ ?_
    have hiff : IsRamseyFor q F (ofFinset k G) ↔
        ∀ χ : Finset (Fin n) → Fin q, ∃ c : Fin q,
          ∃ f : U → Fin n, Function.Injective f ∧
            ∀ e ∈ F.edges, e.image f ∈ G ∧ χ (e.image f) = c := by
      simp only [isRamseyFor_iff, embeds_iff, isEmbed_iff, isHom_iff,
        mem_colorSubhypergraph_edges_iff, mem_ofFinset_edges_iff]
      refine forall_congr' fun χ ↦ exists_congr fun c ↦ exists_congr fun f ↦
        and_congr_right fun hfinj ↦ forall₂_congr fun e he ↦ ?_
      have hcard : #(e.image f) = k := by
        rw [card_image_of_injective _ hfinj, F.edge_card e he]
      simp only [hcard, and_true]
    by_cases hR : IsRamseyFor q F (ofFinset k G)
    · rw [Set.indicator_of_mem hR, Set.indicator_of_mem (hiff.mp hR)]
    · rw [Set.indicator_of_notMem hR, Set.indicator_of_notMem (fun h ↦ hR (hiff.mpr h))]
  simpa only [hprob_eq] using hlim p hp hp_ev

/-- **Sparse Random `(k + 1)`-Simplex Ramsey 1-Statement**: for every `2 ≤ k` and `2 ≤ q`, the
random `k`-uniform hypergraph `G^{(k)}(n, p)` is asymptotically almost surely `q`-Ramsey for the
complete `k`-uniform `(k + 1)`-simplex `K_{k+1}^{(k)}` above `p ≥ C * n ^ (-(1 / k))`. -/
theorem random_simplex_ramsey {k q : ℕ} (hk : 2 ≤ k) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n ∧ p n ≤ 1) →
        (∀ᶠ n : ℕ in Filter.atTop, C * (n : ℝ) ^ (-(1 / (k : ℝ))) ≤ p n) →
        Filter.Tendsto (fun n ↦ (complete k (Fin (k + 1))).binomialRamseyProb q n (p n))
          Filter.atTop (nhds 1) := by
  have hΔ : ∃ v : Fin (k + 1), 2 ≤ (complete k (Fin (k + 1))).degree v := by
    refine ⟨0, ?_⟩
    rw [degree_def, incEdges_def]
    have hbij : #{e ∈ (complete k (Fin (k + 1))).edges | (0 : Fin (k + 1)) ∈ e} =
        #((univ.erase (0 : Fin (k + 1))).powersetCard (k - 1)) := by
      refine card_bij (fun e _ ↦ e.erase 0) ?_ ?_ ?_
      · intro e he
        rcases mem_filter.mp he with ⟨heC, h0e⟩
        refine mem_powersetCard.mpr ⟨erase_subset_erase 0 (subset_univ e), ?_⟩
        rw [card_erase_of_mem h0e, mem_edges_complete.mp heC]
      · intro e₁ he₁ e₂ he₂ hEq
        rw [← insert_erase (mem_filter.mp he₁).2, ← insert_erase (mem_filter.mp he₂).2, hEq]
      · intro s hs
        rcases mem_powersetCard.mp hs with ⟨hs_sub, hs_card⟩
        have h0s : (0 : Fin (k + 1)) ∉ s := fun h ↦ (notMem_erase 0 univ) (hs_sub h)
        refine ⟨insert 0 s, mem_filter.mpr ⟨mem_edges_complete.mpr ?_, mem_insert_self 0 s⟩,
          erase_insert h0s⟩
        rw [card_insert_of_notMem h0s, hs_card]; omega
    rw [hbij, card_powersetCard, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
    rcases Nat.exists_eq_add_of_le' (show 1 ≤ k by omega) with ⟨m, rfl⟩
    rw [Nat.add_sub_cancel, Nat.choose_succ_self_right]; omega
  have hstar : k = 2 → ¬ (complete k (Fin (k + 1))).IsStarForest := by
    rintro rfl; exact not_isStarForest_complete_two_fin3
  simpa only [maxDensity_complete_simplex] using
    random_hypergraph_ramsey.{0} hk hq (complete k (Fin (k + 1))) hΔ hstar

/-- **Sparse Random Triangle Ramsey 1-Statement** (Rödl–Ruciński): for every `2 ≤ q`, the random
graph `G(n, p)` is asymptotically almost surely `q`-Ramsey for `K_3` above
`p ≥ C * n ^ (-(1 / 2))`. -/
theorem random_triangle_ramsey {q : ℕ} (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n ∧ p n ≤ 1) →
        (∀ᶠ n : ℕ in Filter.atTop, C * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ p n) →
        Filter.Tendsto (fun n ↦ (complete 2 (Fin 3)).binomialRamseyProb q n (p n))
          Filter.atTop (nhds 1) := by
  simpa using random_simplex_ramsey (k := 2) le_rfl hq

end TauCeti.UniformHypergraph

/-! ### 4. Canonical Megatheorem 2: Sparse Random Rado 1-Statement -/

namespace Matrix

/-- **Rödl–Ruciński / Friedgut–Rödl–Schacht Sparse Random Rado 1-Statement**: for every
irredundant partition-regular integer matrix `A : Matrix m n ℤ` of full row rank
`1 ≤ Fintype.card m < Fintype.card n` with `(A.map (Int.cast : ℤ → ℚ)).rank = Fintype.card m`, and
every `2 ≤ q`, there exists `C > 0` such that for every probability sequence `p : ℕ → ℝ` in
`[0, 1]` eventually satisfying `C * (N : ℝ) ^ (-(1 / A.oneDensity)) ≤ p N`, the binomial Rado
probability `A.binomialRadoProb q N (p N)` converges to `1` as `N → ∞`. -/
theorem random_rado.{u, v} {m : Type u} {n : Type v} [Fintype m] [Fintype n]
    (A : Matrix m n ℤ)
    (hm : 1 ≤ Fintype.card m) (hmn : Fintype.card m < Fintype.card n)
    (hrank : (A.map (Int.cast : ℤ → ℚ)).rank = Fintype.card m)
    (hA : A.IsIrredundantPartitionRegular) {q : ℕ} (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ p : ℕ → ℝ, (∀ N, 0 ≤ p N ∧ p N ≤ 1) →
        (∀ᶠ N : ℕ in Filter.atTop, C * (N : ℝ) ^ (-(1 / A.oneDensity)) ≤ p N) →
        Filter.Tendsto (fun N ↦ A.binomialRadoProb q N (p N)) Filter.atTop (nhds 1) := by
  classical
  obtain ⟨hpr, hirred⟩ := isIrredundantPartitionRegular_iff.mp hA
  simpa only [oneDensity_def, binomialRadoProb_def, isRadoFor_def] using
    random_rado_proof.{u, v} A hm hmn hrank hpr hirred hq

/-- **Sparse Random 3-AP van der Waerden 1-Statement** (Rödl–Ruciński): for every `2 ≤ q`, the
random subset `[N]_p` asymptotically almost surely admits a monochromatic injective 3-term
arithmetic progression under every `q`-coloring above `p ≥ C * N ^ (-(1 / 2))`. -/
theorem random_vanDerWaerden_three {q : ℕ} (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ p : ℕ → ℝ, (∀ N, 0 ≤ p N ∧ p N ≤ 1) →
        (∀ᶠ N : ℕ in Filter.atTop, C * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ p N) →
        Filter.Tendsto (fun N ↦ (arithProgMatrix ℤ).binomialRadoProb q N (p N))
          Filter.atTop (nhds 1) := by
  have hrank : ((arithProgMatrix ℤ).map (Int.cast : ℤ → ℚ)).rank = Fintype.card Unit := by
    rw [Fintype.card_unit]
    exact rank_unit_eq_one_of_exists_ne_zero _ ⟨0, by simp [arithProgMatrix_apply]⟩
  simpa only [oneDensity_arithProgMatrix] using
    random_rado.{0, 0} (arithProgMatrix ℤ) (by simp) (by simp) hrank
      isIrredundantPartitionRegular_arithProgMatrix hq

/-- **Sparse Random Schur 1-Statement** (Graham–Rödl–Ruciński): for every `2 ≤ q`, the random
subset `[N]_p` asymptotically almost surely admits a monochromatic injective Schur triple
`x + y = z` under every `q`-coloring above `p ≥ C * N ^ (-(1 / 2))`. -/
theorem random_schur {q : ℕ} (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ p : ℕ → ℝ, (∀ N, 0 ≤ p N ∧ p N ≤ 1) →
        (∀ᶠ N : ℕ in Filter.atTop, C * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ p N) →
        Filter.Tendsto (fun N ↦ (schurMatrix ℤ).binomialRadoProb q N (p N))
          Filter.atTop (nhds 1) := by
  have hrank : ((schurMatrix ℤ).map (Int.cast : ℤ → ℚ)).rank = Fintype.card Unit := by
    rw [Fintype.card_unit]
    exact rank_unit_eq_one_of_exists_ne_zero _ ⟨0, by simp [schurMatrix_apply]⟩
  simpa only [oneDensity_schurMatrix] using
    random_rado.{0, 0} (schurMatrix ℤ) (by simp) (by simp) hrank
      isIrredundantPartitionRegular_schurMatrix hq

end Matrix

/-! ### 5. Base Cases (under standard Lean axioms) and Hypothesis-Sharpness Counterexamples -/

namespace TauCeti.UniformHypergraph

section StandardAxiomsBaseCasesAndSharpness

/-- **standard Lean axioms Ramsey base case (1-color complete host)**: for any finite
`k`-uniform hypergraph
`F` on `U` and any `n ≥ Fintype.card U`, `F.binomialRamseyProb 1 n 1 = 1`. -/
theorem binomialRamseyProb_one_color_complete {k : ℕ} {U : Type*} [Fintype U]
    (F : UniformHypergraph k U) {n : ℕ} (hn : Fintype.card U ≤ n) :
    F.binomialRamseyProb 1 n 1 = 1 := by
  refine binomialRamseyProb_one_eq_one_of_isRamseyFor (isRamseyFor_iff.mpr fun χ ↦ ?_)
  let emb : U ↪ Fin n := (Fintype.equivFin U).toEmbedding.trans (Fin.castLEEmb hn)
  refine ⟨0, embeds_iff.mpr ⟨emb, isEmbed_iff.mpr ⟨emb.injective, isHom_iff.mpr fun e he ↦ ?_⟩⟩⟩
  rw [mem_colorSubhypergraph_edges_iff, mem_edges_complete]
  exact ⟨by rw [card_image_of_injective _ emb.injective, F.edge_card e he], Subsingleton.elim _ _⟩

/-- **standard Lean axioms Ramsey base case (`p ≡ 1`, arbitrary `q` colors)**: by the finite
uniform hypergraph
Ramsey theorem (`Finset.exists_isHypergraphRamsey`), for every finite `k`-uniform hypergraph `F`
and every `q : ℕ`, `F.binomialRamseyProb q n 1 → 1` as `n → ∞`. -/
theorem tendsto_binomialRamseyProb_const_one {k : ℕ} {U : Type*} [Finite U]
    (F : UniformHypergraph k U) (q : ℕ) :
    Filter.Tendsto (fun n ↦ F.binomialRamseyProb q n 1) Filter.atTop (nhds 1) := by
  cases nonempty_fintype U
  obtain ⟨N, hN⟩ := Finset.exists_isHypergraphRamsey k (fun _ : Fin q ↦ Fintype.card U)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  symm
  refine binomialRamseyProb_one_eq_one_of_isRamseyFor (isRamseyFor_iff.mpr fun χ ↦ ?_)
  have hRn : Finset.IsHypergraphRamsey k (Fin n) (fun _ : Fin q ↦ Fintype.card U) :=
    hN.of_embedding (Fin.castLEEmb hn)
  obtain ⟨c, S, hScard, hSmono⟩ := Finset.isHypergraphRamsey_iff.mp hRn (fun e ↦ χ e.val)
  let eS : U ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hScard])
  let f : U → Fin n := fun u ↦ (eS u).val
  have hfinj : Function.Injective f := Subtype.val_injective.comp eS.injective
  refine ⟨c, embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩⟩
  have hecard : #(e.image f) = k := by rw [card_image_of_injective _ hfinj, F.edge_card e he]
  have hesub : e.image f ⊆ S := fun v hv ↦ by
    rcases mem_image.mp hv with ⟨u, -, rfl⟩; exact (eS u).property
  rw [mem_colorSubhypergraph_edges_iff, mem_edges_complete]
  exact ⟨hecard, Finset.isUniformMono_iff.mp hSmono (e.image f) hecard hesub⟩

/-- **standard Lean axioms Ramsey sharpness (`p ≡ 0`)**: dropping the lower probability
threshold to `p ≡ 0`
refutes convergence to `1` for every `1 ≤ q` and every `F` with at least one hyperedge. -/
theorem not_tendsto_binomialRamseyProb_const_zero {k : ℕ} {U : Type*}
    {F : UniformHypergraph k U} (hF : F.edges.Nonempty) {q : ℕ} (hq : 1 ≤ q) :
    ¬ Filter.Tendsto (fun n ↦ F.binomialRamseyProb q n 0) Filter.atTop (nhds 1) := by
  intro htend
  have hzero : Filter.Tendsto (fun n ↦ F.binomialRamseyProb q n 0) Filter.atTop (nhds 0) := by
    simp only [binomialRamseyProb_zero_eq_zero hF hq]; exact tendsto_const_nhds
  exact zero_ne_one (tendsto_nhds_unique hzero htend)

end StandardAxiomsBaseCasesAndSharpness

end TauCeti.UniformHypergraph

namespace Matrix

section StandardAxiomsBaseCasesAndSharpness

/-- **standard Lean axioms Rado base case (1-color Schur, `N ≥ 3`)**: for `3 ≤ N`,
`(schurMatrix ℤ).binomialRadoProb 1 N 1 = 1` via the injective witness `(1, 2, 3)`. -/
theorem binomialRadoProb_one_eq_one_schur_one_color {N : ℕ} (hN : 3 ≤ N) :
    (schurMatrix ℤ).binomialRadoProb 1 N 1 = 1 := by
  refine binomialRadoProb_one_eq_one_of_isRadoFor (isRadoFor_iff.mpr fun _ ↦ ?_)
  refine ⟨![1, 2, 3], fun j ↦ by fin_cases j <;> simp [mem_Icc] <;> omega,
    fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    ⟨0, fun _ ↦ Subsingleton.elim _ _⟩, ?_⟩
  rw [schurMatrix_def, singleEqMatrix_mulVec_eq_zero_iff, Fin.sum_univ_three]; norm_num

/-- **standard Lean axioms Rado base case (1-color 3-AP, `N ≥ 3`)**: for `3 ≤ N`,
`(arithProgMatrix ℤ).binomialRadoProb 1 N 1 = 1` via the injective witness `(1, 2, 3)`. -/
theorem binomialRadoProb_one_eq_one_arithProg_one_color {N : ℕ} (hN : 3 ≤ N) :
    (arithProgMatrix ℤ).binomialRadoProb 1 N 1 = 1 := by
  refine binomialRadoProb_one_eq_one_of_isRadoFor (isRadoFor_iff.mpr fun _ ↦ ?_)
  refine ⟨![1, 2, 3], fun j ↦ by fin_cases j <;> simp [mem_Icc] <;> omega,
    fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    ⟨0, fun _ ↦ Subsingleton.elim _ _⟩, ?_⟩
  rw [arithProgMatrix_def, singleEqMatrix_mulVec_eq_zero_iff, Fin.sum_univ_three]; norm_num

/-- **standard Lean axioms Rado base case (`p ≡ 1`, arbitrary `q` colors, 3-AP)**: by van der
Waerden's theorem,
`(arithProgMatrix ℤ).binomialRadoProb q N 1 → 1` as `N → ∞`. -/
theorem tendsto_binomialRadoProb_const_one_arithProg (q : ℕ) :
    Filter.Tendsto (fun N ↦ (arithProgMatrix ℤ).binomialRadoProb q N 1) Filter.atTop (nhds 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (Nat.vanDerWaerden q 3)] with N hN
  symm
  refine binomialRadoProb_one_eq_one_of_isRadoFor (isRadoFor_iff.mpr fun χ ↦ ?_)
  have hram : Nat.IsArithProgRamsey N (fun _ : Fin q ↦ 3) :=
    (Nat.isArithProgRamsey_vanDerWaerden q 3).mono_left hN
  obtain ⟨c, a, d, ha, hd, hprog⟩ := (Nat.isArithProgRamsey_iff_iccOne.mp hram) (fun x ↦ χ x.val)
  obtain ⟨⟨_, h0le⟩, hc0⟩ := hprog 0 (by decide)
  obtain ⟨⟨_, h1le⟩, hc1⟩ := hprog 1 (by decide)
  obtain ⟨⟨_, h2le⟩, hc2⟩ := hprog 2 (by decide)
  refine ⟨![a, a + d, a + 2 * d], fun j ↦ by fin_cases j <;> simp [mem_Icc] <;> omega,
    fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega,
    ⟨c, fun j ↦ by fin_cases j <;> [simpa using hc0; simpa using hc1; simpa using hc2]⟩, ?_⟩
  rw [arithProgMatrix_def, singleEqMatrix_mulVec_eq_zero_iff, Fin.sum_univ_three]; simp; ring

/-- **standard Lean axioms Rado base case (`p ≡ 1`, arbitrary `q` colors, Schur)**: by Brauer's
theorem,
`(schurMatrix ℤ).binomialRadoProb q N 1 → 1` as `N → ∞`. -/
theorem tendsto_binomialRadoProb_const_one_schur (q : ℕ) :
    Filter.Tendsto (fun N ↦ (schurMatrix ℤ).binomialRadoProb q N 1) Filter.atTop (nhds 1) := by
  obtain ⟨N₀, -, hN₀⟩ := Nat.exists_fin_mono_arithProg_with_diff (κ := Fin q) (k := 3) (by decide)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
  symm
  refine binomialRadoProb_one_eq_one_of_isRadoFor (isRadoFor_iff.mpr fun χ ↦ ?_)
  obtain ⟨a, d, c, ha, hd, hdle, hspan, hcd, hprog⟩ := hN₀ χ
  have hc0 : χ a = c := by simpa using hprog 0 (by decide)
  have hc1 : χ (a + d) = c := by simpa using hprog 1 (by decide)
  have hc2 : χ (a + 2 * d) = c := by simpa using hprog 2 (by decide)
  by_cases had : a = d
  · subst had
    refine ⟨![a, a + a, a + 2 * a], fun j ↦ by fin_cases j <;> simp [mem_Icc] <;> omega,
      fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega,
      ⟨c, fun j ↦ by fin_cases j <;> simp [hc0, hc1, hc2]⟩, ?_⟩
    rw [schurMatrix_def, singleEqMatrix_mulVec_eq_zero_iff, Fin.sum_univ_three]; simp; ring
  · refine ⟨![a, d, a + d], fun j ↦ by fin_cases j <;> simp [mem_Icc] <;> omega,
      fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega,
      ⟨c, fun j ↦ by fin_cases j <;> simp [hc0, hcd, hc1]⟩, ?_⟩
    rw [schurMatrix_def, singleEqMatrix_mulVec_eq_zero_iff, Fin.sum_univ_three]; simp

/-- **standard Lean axioms Rado sharpness (`p ≡ 0`)**: dropping the probability threshold to `p
≡ 0` refutes
convergence to `1` for every `1 ≤ q` and every matrix with nonempty column index type. -/
theorem not_tendsto_binomialRadoProb_const_zero {m n : Type*} [Fintype n] [Nonempty n]
    (A : Matrix m n ℤ) {q : ℕ} (hq : 1 ≤ q) :
    ¬ Filter.Tendsto (fun N ↦ A.binomialRadoProb q N 0) Filter.atTop (nhds 1) := by
  intro htend
  have hzero : Filter.Tendsto (fun N ↦ A.binomialRadoProb q N 0) Filter.atTop (nhds 0) := by
    simp only [binomialRadoProb_zero_eq_zero A hq]; exact tendsto_const_nhds
  exact zero_ne_one (tendsto_nhds_unique hzero htend)

/-- **standard Lean axioms Rado sharpness (irredundancy necessary)**: for the redundant
partition-regular
matrix `pairDiffMatrix` (`x₀ - x₁ = 0`), no injective solution exists, so
`pairDiffMatrix.binomialRadoProb q N p = 0` for all `1 ≤ q`, `N`, and `p`. -/
theorem binomialRadoProb_pairDiffMatrix_eq_zero {q : ℕ} (hq : 1 ≤ q) (N : ℕ) (p : ℝ) :
    pairDiffMatrix.binomialRadoProb q N p = 0 := by
  rw [binomialRadoProb_def]
  refine sum_eq_zero fun S _ ↦ Set.indicator_of_notMem (fun hR ↦ ?_) _
  obtain ⟨x, -, hinj, -, hsol⟩ := isRadoFor_iff.mp hR fun _ ↦ ⟨0, hq⟩
  rw [pairDiffMatrix_def, singleEqMatrix_mulVec_eq_zero_iff, Fin.sum_univ_two] at hsol
  simp only [cons_val_zero, cons_val_one, one_mul, neg_mul] at hsol
  exact (by decide : (0 : Fin 2) ≠ 1) (hinj (by omega : x 0 = x 1))

/-- **standard Lean axioms Rado sharpness (partition-regularity necessary)**: for the
irredundant
non-partition-regular matrix `doubleValueMatrix ℤ` (`2 x₀ - x₁ = 0`), the `2`-adic parity coloring
forbids monochromatic solutions in `Icc 1 N`, so
`(doubleValueMatrix ℤ).binomialRadoProb 2 N p = 0` for all `N` and `p`. -/
theorem binomialRadoProb_doubleValueMatrix_two_eq_zero (N : ℕ) (p : ℝ) :
    (doubleValueMatrix ℤ).binomialRadoProb 2 N p = 0 := by
  rw [binomialRadoProb_def]
  refine sum_eq_zero fun S hS ↦ Set.indicator_of_notMem (fun hR ↦ ?_) _
  let χ : ℕ → Fin 2 := fun k ↦ ⟨k.factorization 2 % 2, Nat.mod_lt _ (by omega)⟩
  obtain ⟨x, hxS, -, ⟨c, hc⟩, hsol⟩ := isRadoFor_iff.mp hR χ
  have hx0_pos : 1 ≤ x 0 := (mem_Icc.mp (mem_powerset.mp hS (hxS 0))).1
  rw [doubleValueMatrix_def, singleEqMatrix_mulVec_eq_zero_iff, Fin.sum_univ_two] at hsol
  simp only [cons_val_zero, cons_val_one, neg_mul, one_mul] at hsol
  have hx1_eq : x 1 = 2 * x 0 := by omega
  have hfact : (x 1).factorization 2 = (x 0).factorization 2 + 1 := by
    rw [hx1_eq, Nat.factorization_mul (by omega) (by omega), add_apply,
      Nat.Prime.factorization_self Nat.prime_two, add_comm]
  have hmod : (x 1).factorization 2 % 2 = (x 0).factorization 2 % 2 :=
    congrArg Fin.val ((hc 1).trans (hc 0).symm)
  omega

end StandardAxiomsBaseCasesAndSharpness

end Matrix

end
