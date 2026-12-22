module

public import PaperLib.Combinatorics.HypergraphRegularity.SparseRegularityKlr
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps

import PaperLib.Combinatorics.SimpleGraph.LowerRegularityFingerprint
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Sided Sparse Lower-Regularity, `(λ, p)`-Uniformity, and GKRS Inheritance

This module develops one-sided sparse `(ε, α, p)`-lower-regular pairs
(`SimpleGraph.IsLowerDensePair`) and general/bipartite sparse `(λ, p)`-uniformity
(`SimpleGraph.IsSparseUniform`, `SimpleGraph.IsBipartiteSparseUniform`) on `SimpleGraph`,
establishes monotonicity, slicing, two-sided sparse-regularity bridges, minimum-degree exception
bounds, graph-embedding/isomorphism invariance, minimum average degree bounds, and induced
upper-uniformity under standard Lean axioms, proves base-case and hypothesis-sharpness theorems
under standard Lean axioms, and proves the Gerke–Kohayakawa–Rödl–Steger (2007) one-sided and
two-sided sparse lower-regularity inheritance theorems together with their equal-cardinality and
existence corollaries under standard Lean axioms.

## Main declarations

- One-sided sparse lower-regular pairs (`namespace SimpleGraph`, standard Lean axioms):
  `SimpleGraph.IsLowerDensePair`, `SimpleGraph.isLowerDensePair_def`,
  `SimpleGraph.isLowerDensePair_iff`, `SimpleGraph.isLowerDensePair_comm`,
  `SimpleGraph.IsLowerDensePair.symm`, `SimpleGraph.IsLowerDensePair.mono_eps`,
  `SimpleGraph.IsLowerDensePair.mono_alpha`, `SimpleGraph.IsLowerDensePair.mono_graph`,
  `SimpleGraph.isLowerDensePair_of_alpha_le_eps`, `SimpleGraph.isLowerDensePair_of_one_lt_eps`,
  `SimpleGraph.IsLowerDensePair.subset_asymmetric`, `SimpleGraph.IsLowerDensePair.subset`,
  `SimpleGraph.IsSparseRegular.isLowerDensePair`,
  `SimpleGraph.IsLowerDensePair.card_filter_adj_lt`,
  `SimpleGraph.card_filter_adj_lt_of_isLowerDensePair`,
  `SimpleGraph.IsLowerDensePair.card_filter_degree_lt`,
  `SimpleGraph.card_filter_degree_lt_of_isLowerDensePair`,
  `SimpleGraph.card_interedges_map_embedding`, `SimpleGraph.edgeDensity_map_embedding`,
  `SimpleGraph.isLowerDensePair_map_embedding_iff`, `SimpleGraph.IsLowerDensePair.map_embedding`,
  `SimpleGraph.isLowerDensePair_map_iso_iff`, `SimpleGraph.IsLowerDensePair.map_iso`,
  `SimpleGraph.isLowerDensePair_comap_iff`, `SimpleGraph.badLowerDenseSubsets`,
  `SimpleGraph.badLowerDensePairs`.
- Sparse `(λ, p)`-uniformity (`namespace SimpleGraph`, standard Lean axioms):
  `SimpleGraph.IsSparseUniform`, `SimpleGraph.isSparseUniform_def`,
  `SimpleGraph.isSparseUniform_iff`, `SimpleGraph.IsSparseUniform.isUpperUniform`,
  `SimpleGraph.isSparseUniform_map_iso_iff`, `SimpleGraph.IsSparseUniform.map_iso`,
  `SimpleGraph.IsBipartiteSparseUniform`, `SimpleGraph.isBipartiteSparseUniform_def`,
  `SimpleGraph.isBipartiteSparseUniform_iff`, `SimpleGraph.isBipartiteSparseUniform_comm`,
  `SimpleGraph.IsBipartiteSparseUniform.symm`, `SimpleGraph.IsBipartiteSparseUniform.mono_lam`,
  `SimpleGraph.IsBipartiteSparseUniform.isLowerDensePair`,
  `SimpleGraph.IsSparseUniform.isBipartiteSparseUniform`,
  `SimpleGraph.IsBipartiteSparseUniform.subset`,
  `SimpleGraph.isBipartiteSparseUniform_map_embedding_iff`,
  `SimpleGraph.IsBipartiteSparseUniform.map_iso`,
  `SimpleGraph.IsBipartiteSparseUniform.one_div_sixteen_mul_le`,
  `SimpleGraph.IsBipartiteSparseUniform.isUpperUniform_induce`,
  `SimpleGraph.IsBipartiteSparseUniform.isUpperUniform_induce_of_support`.
- Base cases and sharpness witnesses under standard Lean axioms:
  `SimpleGraph.card_not_isLowerDensePair_eq_zero_of_le_p`,
  `SimpleGraph.isLowerDensePair_top`, `SimpleGraph.not_isLowerDensePair_bot`,
  `SimpleGraph.card_not_isLowerDensePair_powersetCard_one_eq_card`,
  `SimpleGraph.exists_bad_powersetCard_of_small_q`.
- Gerke–Kohayakawa–Rödl–Steger (2007) inheritance theorems and corollaries (standard Lean axioms):
  `SimpleGraph.gerke_kohayakawa_rodl_steger_oneSided`,
  `SimpleGraph.gerke_kohayakawa_rodl_steger_twoSided`,
  `SimpleGraph.gerke_kohayakawa_rodl_steger_equal_card`,
  `SimpleGraph.exists_isLowerDensePair_powersetCard_left`,
  `SimpleGraph.exists_isLowerDensePair_powersetCard`.

## References

* Nemanja Draganić, Marc Kaufmann, David Munhá Correia, Kalina Petrova, Raphael Steiner,
  *Size‐Ramsey Numbers of Structurally Sparse Graphs* (`arXiv:2307.12028v1` header:
  *\vspace{-0.85 cm} Size-Ramsey numbers of structurally sparse graphs*)*, arXiv:2307.12028
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### Section 1: One-Sided Sparse Lower-Regular (`(ε, α, p)`-Dense) Pairs -/

section LowerDensePairs

variable {V W : Type*}

private lemma card_interedges_eq_sum_filter_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : Finset V) :
    #(G.interedges s t) = ∑ x ∈ s, #{y ∈ t | G.Adj x y} := by
  rw [G.interedges_def, card_filter, sum_product]; simp_rw [card_filter]

private lemma filter_adj_eq_neighborFinset_inter [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (t : Finset V) :
    {y ∈ t | G.Adj x y} = G.neighborFinset x ∩ t := by
  ext y; simp [and_comm]

private lemma filter_mem_map_eq (e : V ↪ W) {X : Finset V} {X' : Finset W}
    (hX' : X' ⊆ X.map e) [DecidablePred fun x ↦ e x ∈ X'] :
    ({x ∈ X | e x ∈ X'}).map e = X' := by
  ext w; simp only [mem_map, mem_filter]
  refine ⟨by rintro ⟨x, ⟨_, hwx⟩, rfl⟩; exact hwx, fun hw ↦ ?_⟩
  rcases mem_map.mp (hX' hw) with ⟨x, hx, rfl⟩
  exact ⟨x, ⟨hx, hw⟩, rfl⟩

/-- A pair `(X, Y)` of vertex subsets in a simple graph `G` is one-sided `(ε, α, p)`-lower-dense
(or `(ε, α, p)`-lower-regular) if for every `X' ⊆ X` with `|X'| ≥ ε |X|` and every `Y' ⊆ Y` with
`|Y'| ≥ ε |Y|`, the edge density `d_G(X', Y')` is at least `(α - ε) * p`. -/
def IsLowerDensePair (G : SimpleGraph V) [DecidableRel G.Adj] (ε α p : ℝ)
    (X Y : Finset V) : Prop :=
  ∀ X' ⊆ X, ∀ Y' ⊆ Y,
    ε * (#X : ℝ) ≤ (#X' : ℝ) → ε * (#Y : ℝ) ≤ (#Y' : ℝ) →
    (α - ε) * p ≤ (G.edgeDensity X' Y' : ℝ)

/-- Definitional equality unfolding `G.IsLowerDensePair ε α p X Y`. -/
lemma isLowerDensePair_def (G : SimpleGraph V) [DecidableRel G.Adj] (ε α p : ℝ)
    (X Y : Finset V) :
    G.IsLowerDensePair ε α p X Y =
      (∀ X' ⊆ X, ∀ Y' ⊆ Y, ε * (#X : ℝ) ≤ (#X' : ℝ) → ε * (#Y : ℝ) ≤ (#Y' : ℝ) →
        (α - ε) * p ≤ (G.edgeDensity X' Y' : ℝ)) := by rfl

@[simp, grind =]
lemma isLowerDensePair_iff {G : SimpleGraph V} [DecidableRel G.Adj] {ε α p : ℝ}
    {X Y : Finset V} :
    G.IsLowerDensePair ε α p X Y ↔
      ∀ X' ⊆ X, ∀ Y' ⊆ Y, ε * (#X : ℝ) ≤ (#X' : ℝ) → ε * (#Y : ℝ) ≤ (#Y' : ℝ) →
        (α - ε) * p ≤ (G.edgeDensity X' Y' : ℝ) := by rfl

/-- Symmetry of `(ε, α, p)`-lower-density in the vertex sets `X` and `Y`. -/
lemma IsLowerDensePair.symm {G : SimpleGraph V} [DecidableRel G.Adj] {ε α p : ℝ}
    {X Y : Finset V} (h : G.IsLowerDensePair ε α p X Y) : G.IsLowerDensePair ε α p Y X :=
  fun Y' hY' X' hX' hcY hcX ↦ by rw [G.edgeDensity_comm Y' X']; exact h X' hX' Y' hY' hcX hcY

/-- `(ε, α, p)`-lower-density is symmetric in `(X, Y)`. -/
lemma isLowerDensePair_comm (G : SimpleGraph V) [DecidableRel G.Adj] (ε α p : ℝ)
    (X Y : Finset V) : G.IsLowerDensePair ε α p X Y ↔ G.IsLowerDensePair ε α p Y X :=
  ⟨IsLowerDensePair.symm, IsLowerDensePair.symm⟩

/-- Monotonicity of `IsLowerDensePair` under increasing the tolerance `ε` when `0 ≤ p`. -/
lemma IsLowerDensePair.mono_eps {G : SimpleGraph V} [DecidableRel G.Adj] {ε₁ ε₂ α p : ℝ}
    {X Y : Finset V} (hε : ε₁ ≤ ε₂) (hp : 0 ≤ p) (h : G.IsLowerDensePair ε₁ α p X Y) :
    G.IsLowerDensePair ε₂ α p X Y :=
  fun X' hX' Y' hY' hcX hcY ↦
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hε α) hp).trans
      (h X' hX' Y' hY' ((mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)).trans hcX)
        ((mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)).trans hcY))

/-- Monotonicity of `IsLowerDensePair` under decreasing the density parameter `α` when `0 ≤ p`. -/
lemma IsLowerDensePair.mono_alpha {G : SimpleGraph V} [DecidableRel G.Adj] {ε α₁ α₂ p : ℝ}
    {X Y : Finset V} (hα : α₂ ≤ α₁) (hp : 0 ≤ p) (h : G.IsLowerDensePair ε α₁ p X Y) :
    G.IsLowerDensePair ε α₂ p X Y :=
  fun X' hX' Y' hY' hcX hcY ↦
    (mul_le_mul_of_nonneg_right (sub_le_sub_right hα ε) hp).trans (h X' hX' Y' hY' hcX hcY)

/-- Adding edges to a graph preserves `(ε, α, p)`-lower-density on every pair `(X, Y)`. -/
lemma IsLowerDensePair.mono_graph {H G : SimpleGraph V} [DecidableRel H.Adj]
    [DecidableRel G.Adj] {ε α p : ℝ} {X Y : Finset V} (hHG : H ≤ G)
    (h : H.IsLowerDensePair ε α p X Y) : G.IsLowerDensePair ε α p X Y :=
  fun X' hX' Y' hY' hcX hcY ↦ by
    refine (h X' hX' Y' hY' hcX hcY).trans ?_
    rw [Rat.cast_le, edgeDensity_def, edgeDensity_def]
    refine div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card fun e he ↦ ?_)) (by positivity)
    rw [mem_interedges_iff] at he ⊢; exact ⟨he.1, he.2.1, hHG he.2.2⟩

/-- Whenever `α ≤ ε` and `0 ≤ p`, every pair `(X, Y)` is `(ε, α, p)`-lower-dense. -/
lemma isLowerDensePair_of_alpha_le_eps (G : SimpleGraph V) [DecidableRel G.Adj] {ε α p : ℝ}
    (hαε : α ≤ ε) (hp : 0 ≤ p) (X Y : Finset V) : G.IsLowerDensePair ε α p X Y :=
  fun X' _ Y' _ _ _ ↦ (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hαε) hp).trans
    (Rat.cast_nonneg.mpr (G.edgeDensity_nonneg X' Y'))

/-- Whenever `1 < ε` and `X` is nonempty, `(X, Y)` is vacuously `(ε, α, p)`-lower-dense because no
subset `X' ⊆ X` has cardinality at least `ε |X|`. -/
lemma isLowerDensePair_of_one_lt_eps (G : SimpleGraph V) [DecidableRel G.Adj] {ε α p : ℝ}
    {X : Finset V} (hε : 1 < ε) (hX : X.Nonempty) (Y : Finset V) :
    G.IsLowerDensePair ε α p X Y :=
  fun X' hX' _ _ hcX _ ↦ by
    have hX_pos : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr hX.card_pos
    linarith [Nat.cast_le (α := ℝ).mpr (card_le_card hX'), mul_lt_mul_of_pos_right hε hX_pos]

/-- Asymmetric slicing lemma for `IsLowerDensePair`: if `X₁ ⊆ X` has `|X₁| ≥ γ₁ |X|` and `Y₁ ⊆ Y`
has `|Y₁| ≥ γ₂ |Y|` with `ε₀ ≤ γ₁ * ε₁`, `ε₀ ≤ γ₂ * ε₁`, `ε₀ ≤ ε₁`, and `0 ≤ p`, then `(X₁, Y₁)`
inherits `(ε₁, α, p)`-lower-density from `(ε₀, α, p)`-lower-density of `(X, Y)`. -/
lemma IsLowerDensePair.subset_asymmetric {G : SimpleGraph V} [DecidableRel G.Adj]
    {ε₀ ε₁ α p γ₁ γ₂ : ℝ} {X Y X₁ Y₁ : Finset V}
    (h : G.IsLowerDensePair ε₀ α p X Y) (hX₁ : X₁ ⊆ X) (hY₁ : Y₁ ⊆ Y)
    (hγX : γ₁ * (#X : ℝ) ≤ (#X₁ : ℝ)) (hγY : γ₂ * (#Y : ℝ) ≤ (#Y₁ : ℝ))
    (hεγ₁ : ε₀ ≤ γ₁ * ε₁) (hεγ₂ : ε₀ ≤ γ₂ * ε₁) (hε : ε₀ ≤ ε₁) (hp : 0 ≤ p) :
    G.IsLowerDensePair ε₁ α p X₁ Y₁ :=
  fun X' hX' Y' hY' hcX hcY ↦ by
    by_cases hε₁ : 0 ≤ ε₁
    · have hcX₀ : ε₀ * (#X : ℝ) ≤ (#X' : ℝ) := by
        calc ε₀ * (#X : ℝ) ≤ (γ₁ * ε₁) * (#X : ℝ) :=
              mul_le_mul_of_nonneg_right hεγ₁ (Nat.cast_nonneg _)
          _ = ε₁ * (γ₁ * (#X : ℝ)) := by ring
          _ ≤ ε₁ * (#X₁ : ℝ) := mul_le_mul_of_nonneg_left hγX hε₁
          _ ≤ (#X' : ℝ) := hcX
      have hcY₀ : ε₀ * (#Y : ℝ) ≤ (#Y' : ℝ) := by
        calc ε₀ * (#Y : ℝ) ≤ (γ₂ * ε₁) * (#Y : ℝ) :=
              mul_le_mul_of_nonneg_right hεγ₂ (Nat.cast_nonneg _)
          _ = ε₁ * (γ₂ * (#Y : ℝ)) := by ring
          _ ≤ ε₁ * (#Y₁ : ℝ) := mul_le_mul_of_nonneg_left hγY hε₁
          _ ≤ (#Y' : ℝ) := hcY
      exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hε α) hp).trans
        (h X' (hX'.trans hX₁) Y' (hY'.trans hY₁) hcX₀ hcY₀)
    · push Not at hε₁
      have hε₀ : ε₀ ≤ 0 := hε.trans hε₁.le
      have hempty := h ∅ (empty_subset X) ∅ (empty_subset Y)
        (by simpa using mul_nonpos_of_nonpos_of_nonneg hε₀ (Nat.cast_nonneg #X))
        (by simpa using mul_nonpos_of_nonpos_of_nonneg hε₀ (Nat.cast_nonneg #Y))
      rw [edgeDensity_empty_left, Rat.cast_zero] at hempty
      exact ((mul_le_mul_of_nonneg_right (sub_le_sub_left hε α) hp).trans hempty).trans
        (Rat.cast_nonneg.mpr (G.edgeDensity_nonneg X' Y'))

/-- Slicing lemma for `IsLowerDensePair`: subsets `X₁ ⊆ X` and `Y₁ ⊆ Y` of fractional size at
least `γ` inherit `(ε₁, α, p)`-lower-density whenever `ε₀ ≤ γ * ε₁`, `ε₀ ≤ ε₁`, and `0 ≤ p`. -/
lemma IsLowerDensePair.subset {G : SimpleGraph V} [DecidableRel G.Adj]
    {ε₀ ε₁ α p γ : ℝ} {X Y X₁ Y₁ : Finset V}
    (h : G.IsLowerDensePair ε₀ α p X Y) (hX₁ : X₁ ⊆ X) (hY₁ : Y₁ ⊆ Y)
    (hγX : γ * (#X : ℝ) ≤ (#X₁ : ℝ)) (hγY : γ * (#Y : ℝ) ≤ (#Y₁ : ℝ))
    (hεγ : ε₀ ≤ γ * ε₁) (hε : ε₀ ≤ ε₁) (hp : 0 ≤ p) :
    G.IsLowerDensePair ε₁ α p X₁ Y₁ :=
  h.subset_asymmetric hX₁ hY₁ hγX hγY hεγ hεγ hε hp

/-- Bridge from two-sided `(ε₀, p)`-sparse-regularity to one-sided `(ε, α, p)`-lower-density: if
`(X, Y)` is `(ε₀, p)`-sparse-regular with `0 < p`, `d_G(X, Y) ≥ α * p`, and `ε₀ ≤ ε`, then
`(X, Y)` is `(ε, α, p)`-lower-dense. -/
theorem IsSparseRegular.isLowerDensePair {G : SimpleGraph V} [DecidableRel G.Adj]
    {ε₀ ε α p : ℝ} {X Y : Finset V} (h : G.IsSparseRegular ε₀ p X Y) (hp : 0 < p)
    (hd : α * p ≤ (G.edgeDensity X Y : ℝ)) (hε : ε₀ ≤ ε) :
    G.IsLowerDensePair ε α p X Y :=
  fun X' hX' Y' hY' hcX hcY ↦ by
    have habs := isSparseRegular_iff.mp h X' hX' Y' hY'
      ((mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)).trans hcX)
      ((mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)).trans hcY)
    rw [G.sparseDensity_def, G.sparseDensity_def, ← sub_div, abs_le] at habs
    nlinarith [(le_div_iff₀ hp).mp habs.1]

/-- Strict minimum-degree exception bound for `IsLowerDensePair` (filter form, without
`[Fintype V]` or `[DecidableEq V]`): when `0 < ε` and `X` is nonempty, strictly fewer than
`ε |X|` vertices `x ∈ X` have fewer than `(α - ε) * p * |Y|` neighbors in `Y`. -/
theorem IsLowerDensePair.card_filter_adj_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    {ε α p : ℝ} {X Y : Finset V} (h : G.IsLowerDensePair ε α p X Y) (hε : 0 < ε)
    (hX : X.Nonempty) :
    ((#{x ∈ X | ((#{y ∈ Y | G.Adj x y} : ℕ) : ℝ) < (α - ε) * p * (#Y : ℝ)} : ℕ) : ℝ) <
      ε * (#X : ℝ) := by
  set X' : Finset V := {x ∈ X | ((#{y ∈ Y | G.Adj x y} : ℕ) : ℝ) < (α - ε) * p * (#Y : ℝ)}
  by_contra hge; push Not at hge
  have hX_pos : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr hX.card_pos
  have hX'_sub : X' ⊆ X := filter_subset _ X
  have hX'_le : (#X' : ℝ) ≤ (#X : ℝ) := Nat.cast_le.mpr (card_le_card hX'_sub)
  have hε_le_one : ε ≤ 1 := le_of_mul_le_mul_right (by linarith) hX_pos
  have hX'_pos : (0 : ℝ) < (#X' : ℝ) := (mul_pos hε hX_pos).trans_le hge
  have hX'_ne : X'.Nonempty := card_pos.mp (Nat.cast_pos.mp hX'_pos)
  have ⟨x₀, hx₀⟩ := hX'_ne
  have hx₀_lt : ((#{y ∈ Y | G.Adj x₀ y} : ℕ) : ℝ) < (α - ε) * p * (#Y : ℝ) :=
    (mem_filter.mp hx₀).2
  have hY_pos : (0 : ℝ) < (#Y : ℝ) := by
    rcases Y.eq_empty_or_nonempty with rfl | hYne
    · simp at hx₀_lt
    · exact Nat.cast_pos.mpr hYne.card_pos
  have hd := h X' hX'_sub Y Subset.rfl hge (by nlinarith)
  rw [edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast,
    Rat.cast_natCast, le_div_iff₀ (mul_pos hX'_pos hY_pos)] at hd
  have hsum_lt : ((#(G.interedges X' Y) : ℕ) : ℝ) < ∑ _x ∈ X', (α - ε) * p * (#Y : ℝ) := by
    rw [card_interedges_eq_sum_filter_adj, Nat.cast_sum]
    exact sum_lt_sum_of_nonempty hX'_ne fun x hx ↦ (mem_filter.mp hx).2
  rw [sum_const, nsmul_eq_mul] at hsum_lt; linarith

/-- Unconditional minimum-degree exception bound for `IsLowerDensePair` (filter form): for any
`0 ≤ ε`, at most `ε |X|` vertices `x ∈ X` have fewer than `(α - ε) * p * |Y|` neighbors in `Y`. -/
theorem card_filter_adj_lt_of_isLowerDensePair {G : SimpleGraph V} [DecidableRel G.Adj]
    {ε α p : ℝ} {X Y : Finset V} (hε : 0 ≤ ε) (h : G.IsLowerDensePair ε α p X Y) :
    ((#{x ∈ X | ((#{y ∈ Y | G.Adj x y} : ℕ) : ℝ) < (α - ε) * p * (#Y : ℝ)} : ℕ) : ℝ) ≤
      ε * (#X : ℝ) := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · simp only [zero_mul, sub_zero]
    have hzero : #{x ∈ X | ((#{y ∈ Y | G.Adj x y} : ℕ) : ℝ) < α * p * (#Y : ℝ)} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro x hx hlt
      have hY_pos : (0 : ℝ) < (#Y : ℝ) := by
        rcases Y.eq_empty_or_nonempty with rfl | hYne
        · simp at hlt
        · exact Nat.cast_pos.mpr hYne.card_pos
      have hd := h {x} (singleton_subset_iff.mpr hx) Y Subset.rfl (by simp) (by simp)
      rw [edgeDensity_def, card_singleton, Nat.cast_one, one_mul, Rat.cast_div, Rat.cast_natCast,
        Rat.cast_natCast, le_div_iff₀ hY_pos, card_interedges_eq_sum_filter_adj,
        sum_singleton] at hd
      linarith
    rw [hzero, Nat.cast_zero]
  · exact (h.card_filter_adj_lt hε_pos hX).le

/-- Strict minimum-degree exception bound for `IsLowerDensePair` in terms of `G.neighborFinset`:
when `0 < ε` and `X` is nonempty, strictly fewer than `ε |X|` vertices `x ∈ X` satisfy
`#(G.neighborFinset x ∩ Y) < (α - ε) * p * |Y|`. -/
theorem IsLowerDensePair.card_filter_degree_lt [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ε α p : ℝ} {X Y : Finset V}
    (h : G.IsLowerDensePair ε α p X Y) (hε : 0 < ε) (hX : X.Nonempty) :
    ((#{x ∈ X | ((#(G.neighborFinset x ∩ Y) : ℕ) : ℝ) < (α - ε) * p * (#Y : ℝ)} : ℕ) : ℝ) <
      ε * (#X : ℝ) := by
  simp_rw [← filter_adj_eq_neighborFinset_inter]; exact h.card_filter_adj_lt hε hX

/-- Unconditional minimum-degree exception bound for `IsLowerDensePair` in terms of
`G.neighborFinset`: for any `0 ≤ ε`, at most `ε |X|` vertices `x ∈ X` satisfy
`#(G.neighborFinset x ∩ Y) < (α - ε) * p * |Y|`. -/
theorem card_filter_degree_lt_of_isLowerDensePair [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ε α p : ℝ} {X Y : Finset V} (hε : 0 ≤ ε)
    (h : G.IsLowerDensePair ε α p X Y) :
    ((#{x ∈ X | ((#(G.neighborFinset x ∩ Y) : ℕ) : ℝ) < (α - ε) * p * (#Y : ℝ)} : ℕ) : ℝ) ≤
      ε * (#X : ℝ) := by
  simp_rw [← filter_adj_eq_neighborFinset_inter]
  exact card_filter_adj_lt_of_isLowerDensePair hε h

/-- Graph embeddings preserve interedge counts on mapped vertex subsets. -/
lemma card_interedges_map_embedding {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (φ : G ↪g G') (s t : Finset V) :
    #(G'.interedges (s.map φ.toEmbedding) (t.map φ.toEmbedding)) = #(G.interedges s t) := by
  rw [card_interedges_eq_sum_filter_adj, card_interedges_eq_sum_filter_adj, sum_map]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [filter_map, card_map]; exact congrArg card (filter_congr fun _ _ ↦ φ.map_rel_iff)

/-- Graph embeddings preserve `edgeDensity` on mapped vertex subsets. -/
lemma edgeDensity_map_embedding {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (φ : G ↪g G') (s t : Finset V) :
    G'.edgeDensity (s.map φ.toEmbedding) (t.map φ.toEmbedding) = G.edgeDensity s t := by
  rw [edgeDensity_def, edgeDensity_def, card_interedges_map_embedding φ, card_map, card_map]

/-- Graph embeddings preserve and reflect `IsLowerDensePair` on mapped vertex subsets. -/
theorem isLowerDensePair_map_embedding_iff {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (φ : G ↪g G') {ε α p : ℝ} {X Y : Finset V} :
    G'.IsLowerDensePair ε α p (X.map φ.toEmbedding) (Y.map φ.toEmbedding) ↔
      G.IsLowerDensePair ε α p X Y := by
  classical
  refine ⟨fun h X' hX' Y' hY' hcX hcY ↦ ?_, fun h X' hX' Y' hY' hcX hcY ↦ ?_⟩
  · have hd := h (X'.map φ.toEmbedding) (map_subset_map.mpr hX')
      (Y'.map φ.toEmbedding) (map_subset_map.mpr hY') (by simpa using hcX) (by simpa using hcY)
    rwa [edgeDensity_map_embedding φ] at hd
  · have hX₀ := filter_mem_map_eq φ.toEmbedding hX'
    have hY₀ := filter_mem_map_eq φ.toEmbedding hY'
    rw [← hX₀, ← hY₀, edgeDensity_map_embedding φ]
    rw [← hX₀, card_map, card_map] at hcX; rw [← hY₀, card_map, card_map] at hcY
    exact h _ (filter_subset _ X) _ (filter_subset _ Y) hcX hcY

/-- Forward transport of `IsLowerDensePair` along a graph embedding `φ : G ↪g G'`. -/
theorem IsLowerDensePair.map_embedding {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] {ε α p : ℝ} {X Y : Finset V}
    (h : G.IsLowerDensePair ε α p X Y) (φ : G ↪g G') :
    G'.IsLowerDensePair ε α p (X.map φ.toEmbedding) (Y.map φ.toEmbedding) :=
  (isLowerDensePair_map_embedding_iff φ).mpr h

/-- Graph isomorphisms preserve and reflect `IsLowerDensePair` on mapped vertex subsets. -/
theorem isLowerDensePair_map_iso_iff {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (φ : G ≃g G') {ε α p : ℝ} {X Y : Finset V} :
    G'.IsLowerDensePair ε α p (X.map φ.toEquiv.toEmbedding) (Y.map φ.toEquiv.toEmbedding) ↔
      G.IsLowerDensePair ε α p X Y :=
  isLowerDensePair_map_embedding_iff φ.toRelEmbedding

/-- Forward transport of `IsLowerDensePair` along a graph isomorphism `φ : G ≃g G'`. -/
theorem IsLowerDensePair.map_iso {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] {ε α p : ℝ} {X Y : Finset V}
    (h : G.IsLowerDensePair ε α p X Y) (φ : G ≃g G') :
    G'.IsLowerDensePair ε α p (X.map φ.toEquiv.toEmbedding) (Y.map φ.toEquiv.toEmbedding) :=
  (isLowerDensePair_map_iso_iff φ).mpr h

/-- Induced `comap` invariance of `IsLowerDensePair` along any injective vertex embedding
`f : V ↪ W`. -/
theorem isLowerDensePair_comap_iff (G : SimpleGraph W) [DecidableRel G.Adj] (f : V ↪ W)
    [DecidableRel (G.comap f).Adj] {ε α p : ℝ} {X Y : Finset V} :
    (G.comap f).IsLowerDensePair ε α p X Y ↔ G.IsLowerDensePair ε α p (X.map f) (Y.map f) :=
  (isLowerDensePair_map_embedding_iff (⟨f, Iff.rfl⟩ : G.comap f ↪g G)).symm

/-- Subsets `X' ∈ X.powersetCard q` failing `(ε', α, p)`-lower-density against `Y`. -/
noncomputable def badLowerDenseSubsets (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε' α p : ℝ) (X Y : Finset V) (q : ℕ) : Finset (Finset V) := by
  classical exact (X.powersetCard q).filter fun X' ↦ ¬ G.IsLowerDensePair ε' α p X' Y

/-- Membership characterization for `G.badLowerDenseSubsets ε' α p X Y q`. -/
@[simp, grind =]
lemma mem_badLowerDenseSubsets_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {ε' α p : ℝ} {X Y X' : Finset V} {q : ℕ} :
    X' ∈ G.badLowerDenseSubsets ε' α p X Y q ↔
      X' ⊆ X ∧ #X' = q ∧ ¬ G.IsLowerDensePair ε' α p X' Y := by
  classical simp [badLowerDenseSubsets, mem_powersetCard, and_assoc]

/-- Subpairs `(X', Y') ∈ X.powersetCard q₁ ×ˢ Y.powersetCard q₂` failing `(ε', α, p)`-lower-density
in `G`. -/
noncomputable def badLowerDensePairs (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε' α p : ℝ) (X Y : Finset V) (q₁ q₂ : ℕ) : Finset (Finset V × Finset V) := by
  classical
  exact (X.powersetCard q₁ ×ˢ Y.powersetCard q₂).filter fun P ↦
    ¬ G.IsLowerDensePair ε' α p P.1 P.2

/-- Membership characterization for `G.badLowerDensePairs ε' α p X Y q₁ q₂`. -/
@[simp, grind =]
lemma mem_badLowerDensePairs_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {ε' α p : ℝ} {X Y : Finset V} {q₁ q₂ : ℕ} {P : Finset V × Finset V} :
    P ∈ G.badLowerDensePairs ε' α p X Y q₁ q₂ ↔
      P.1 ⊆ X ∧ #P.1 = q₁ ∧ P.2 ⊆ Y ∧ #P.2 = q₂ ∧ ¬ G.IsLowerDensePair ε' α p P.1 P.2 := by
  classical simp [badLowerDensePairs, mem_product, mem_powersetCard, and_assoc]

end LowerDensePairs

/-! ### Section 2: Sparse `(λ, p)`-Uniformity and Bipartite `(λ, p)`-Uniformity -/

section SparseUniformity

variable {V W : Type*}

/-- A finite simple graph `G` is `(λ, p)`-sparse-uniform if every pair of disjoint vertex subsets
`U, W ⊆ V` of size at least `λ |V|` has edge density between `(1 - λ) * p` and `(1 + λ) * p`. -/
def IsSparseUniform [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (lam p : ℝ) : Prop :=
  ∀ U W : Finset V, Disjoint U W →
    lam * (Fintype.card V : ℝ) ≤ (#U : ℝ) → lam * (Fintype.card V : ℝ) ≤ (#W : ℝ) →
    (1 - lam) * p ≤ (G.edgeDensity U W : ℝ) ∧ (G.edgeDensity U W : ℝ) ≤ (1 + lam) * p

/-- Definitional equality unfolding `G.IsSparseUniform lam p`. -/
lemma isSparseUniform_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (lam p : ℝ) :
    G.IsSparseUniform lam p =
      (∀ U W : Finset V, Disjoint U W →
        lam * (Fintype.card V : ℝ) ≤ (#U : ℝ) → lam * (Fintype.card V : ℝ) ≤ (#W : ℝ) →
        (1 - lam) * p ≤ (G.edgeDensity U W : ℝ) ∧ (G.edgeDensity U W : ℝ) ≤ (1 + lam) * p) := by
  rfl

@[simp, grind =]
lemma isSparseUniform_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {lam p : ℝ} :
    G.IsSparseUniform lam p ↔
      ∀ U W : Finset V, Disjoint U W →
        lam * (Fintype.card V : ℝ) ≤ (#U : ℝ) → lam * (Fintype.card V : ℝ) ≤ (#W : ℝ) →
        (1 - lam) * p ≤ (G.edgeDensity U W : ℝ) ∧ (G.edgeDensity U W : ℝ) ≤ (1 + lam) * p := by
  rfl

/-- Every `(λ, p)`-sparse-uniform graph is `(λ, 1 + λ, p)`-upper-uniform. -/
lemma IsSparseUniform.isUpperUniform [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam p : ℝ} (h : G.IsSparseUniform lam p) : G.IsUpperUniform lam (1 + lam) p :=
  isUpperUniform_iff.mpr fun U W hd hU hW ↦ (h U W hd hU hW).2

/-- Transport of `IsSparseUniform` along a graph isomorphism `φ : G ≃g G'`. -/
theorem IsSparseUniform.map_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] {lam p : ℝ}
    (h : G.IsSparseUniform lam p) (φ : G ≃g G') : G'.IsSparseUniform lam p := by
  intro U' W' hd hU' hW'
  let e := φ.symm.toEquiv.toEmbedding
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
  have hd_pre : Disjoint (U'.map e) (W'.map e) :=
    Finset.disjoint_left.mpr fun v hvU hvW ↦ by
      rcases mem_map.mp hvU with ⟨u, hu, rfl⟩
      rcases mem_map.mp hvW with ⟨w, hw, heq⟩
      exact Finset.disjoint_left.mp hd hu ((e.injective heq) ▸ hw)
  have hdens : (G.edgeDensity (U'.map e) (W'.map e) : ℝ) = (G'.edgeDensity U' W' : ℝ) := by
    exact_mod_cast edgeDensity_map_embedding φ.symm.toRelEmbedding U' W'
  have hres := h (U'.map e) (W'.map e) hd_pre
    (by simpa [hcard] using hU') (by simpa [hcard] using hW')
  rwa [hdens] at hres

/-- Graph isomorphisms preserve and reflect `IsSparseUniform`. -/
theorem isSparseUniform_map_iso_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj] (φ : G ≃g G') {lam p : ℝ} :
    G'.IsSparseUniform lam p ↔ G.IsSparseUniform lam p :=
  ⟨fun h ↦ h.map_iso φ.symm, fun h ↦ h.map_iso φ⟩

/-- A pair `(A, B)` of vertex subsets in `G` is bipartite `(λ, p)`-sparse-uniform if every
`U ⊆ A` with `|U| ≥ λ |A|` and `W ⊆ B` with `|W| ≥ λ |B|` satisfies
`(1 - λ) * p ≤ d_G(U, W) ≤ (1 + λ) * p`. -/
def IsBipartiteSparseUniform (G : SimpleGraph V) [DecidableRel G.Adj] (lam p : ℝ)
    (A B : Finset V) : Prop :=
  ∀ U ⊆ A, ∀ W ⊆ B,
    lam * (#A : ℝ) ≤ (#U : ℝ) → lam * (#B : ℝ) ≤ (#W : ℝ) →
    (1 - lam) * p ≤ (G.edgeDensity U W : ℝ) ∧ (G.edgeDensity U W : ℝ) ≤ (1 + lam) * p

/-- Definitional equality unfolding `G.IsBipartiteSparseUniform lam p A B`. -/
lemma isBipartiteSparseUniform_def (G : SimpleGraph V) [DecidableRel G.Adj] (lam p : ℝ)
    (A B : Finset V) :
    G.IsBipartiteSparseUniform lam p A B =
      (∀ U ⊆ A, ∀ W ⊆ B, lam * (#A : ℝ) ≤ (#U : ℝ) → lam * (#B : ℝ) ≤ (#W : ℝ) →
        (1 - lam) * p ≤ (G.edgeDensity U W : ℝ) ∧
          (G.edgeDensity U W : ℝ) ≤ (1 + lam) * p) := by rfl

@[simp, grind =]
lemma isBipartiteSparseUniform_iff {G : SimpleGraph V} [DecidableRel G.Adj] {lam p : ℝ}
    {A B : Finset V} :
    G.IsBipartiteSparseUniform lam p A B ↔
      ∀ U ⊆ A, ∀ W ⊆ B, lam * (#A : ℝ) ≤ (#U : ℝ) → lam * (#B : ℝ) ≤ (#W : ℝ) →
        (1 - lam) * p ≤ (G.edgeDensity U W : ℝ) ∧
          (G.edgeDensity U W : ℝ) ≤ (1 + lam) * p := by rfl

/-- Symmetry of bipartite `(λ, p)`-sparse-uniformity in `A` and `B`. -/
lemma IsBipartiteSparseUniform.symm {G : SimpleGraph V} [DecidableRel G.Adj] {lam p : ℝ}
    {A B : Finset V} (h : G.IsBipartiteSparseUniform lam p A B) :
    G.IsBipartiteSparseUniform lam p B A :=
  fun W hW U hU hcW hcU ↦ by rw [G.edgeDensity_comm W U]; exact h U hU W hW hcU hcW

/-- Bipartite `(λ, p)`-sparse-uniformity is symmetric in `(A, B)`. -/
lemma isBipartiteSparseUniform_comm (G : SimpleGraph V) [DecidableRel G.Adj] (lam p : ℝ)
    (A B : Finset V) :
    G.IsBipartiteSparseUniform lam p A B ↔ G.IsBipartiteSparseUniform lam p B A :=
  ⟨IsBipartiteSparseUniform.symm, IsBipartiteSparseUniform.symm⟩

/-- Monotonicity of `IsBipartiteSparseUniform` in the tolerance `λ` when `0 ≤ p`. -/
lemma IsBipartiteSparseUniform.mono_lam {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam₁ lam₂ p : ℝ} {A B : Finset V} (hlam : lam₁ ≤ lam₂) (hp : 0 ≤ p)
    (h : G.IsBipartiteSparseUniform lam₁ p A B) :
    G.IsBipartiteSparseUniform lam₂ p A B :=
  fun U hU W hW hcU hcW ↦ by
    obtain ⟨hlow, hhigh⟩ := h U hU W hW
      ((mul_le_mul_of_nonneg_right hlam (Nat.cast_nonneg _)).trans hcU)
      ((mul_le_mul_of_nonneg_right hlam (Nat.cast_nonneg _)).trans hcW)
    exact ⟨(mul_le_mul_of_nonneg_right (sub_le_sub_left hlam 1) hp).trans hlow,
      hhigh.trans (mul_le_mul_of_nonneg_right (add_le_add_right hlam 1) hp)⟩

/-- Every bipartite `(λ, p)`-sparse-uniform pair is `(λ, 1, p)`-lower-dense. -/
lemma IsBipartiteSparseUniform.isLowerDensePair {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam p : ℝ} {A B : Finset V} (h : G.IsBipartiteSparseUniform lam p A B) :
    G.IsLowerDensePair lam 1 p A B :=
  fun U hU W hW hcU hcW ↦ (h U hU W hW hcU hcW).1

/-- Any disjoint subsets `A, B ⊆ V` of fractional size at least `γ` in a `(λ, p)`-sparse-uniform
graph form a bipartite `(λ', p)`-sparse-uniform pair whenever `λ ≤ γ * λ'`, `λ ≤ λ'`, and
`0 ≤ p`. -/
theorem IsSparseUniform.isBipartiteSparseUniform [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {lam lam' γ p : ℝ} {A B : Finset V}
    (h : G.IsSparseUniform lam p) (hd : Disjoint A B)
    (hA : γ * (Fintype.card V : ℝ) ≤ (#A : ℝ)) (hB : γ * (Fintype.card V : ℝ) ≤ (#B : ℝ))
    (hγ : lam ≤ γ * lam') (hlam : lam ≤ lam') (hp : 0 ≤ p) :
    G.IsBipartiteSparseUniform lam' p A B :=
  fun U hU W hW hcU hcW ↦ by
    by_cases hlam' : 0 ≤ lam'
    · have hcU₀ : lam * (Fintype.card V : ℝ) ≤ (#U : ℝ) := by
        calc lam * (Fintype.card V : ℝ) ≤ (γ * lam') * (Fintype.card V : ℝ) :=
              mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg _)
          _ = lam' * (γ * (Fintype.card V : ℝ)) := by ring
          _ ≤ lam' * (#A : ℝ) := mul_le_mul_of_nonneg_left hA hlam'
          _ ≤ (#U : ℝ) := hcU
      have hcW₀ : lam * (Fintype.card V : ℝ) ≤ (#W : ℝ) := by
        calc lam * (Fintype.card V : ℝ) ≤ (γ * lam') * (Fintype.card V : ℝ) :=
              mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg _)
          _ = lam' * (γ * (Fintype.card V : ℝ)) := by ring
          _ ≤ lam' * (#B : ℝ) := mul_le_mul_of_nonneg_left hB hlam'
          _ ≤ (#W : ℝ) := hcW
      obtain ⟨hlow, hhigh⟩ := h U W (Disjoint.mono hU hW hd) hcU₀ hcW₀
      exact ⟨(mul_le_mul_of_nonneg_right (sub_le_sub_left hlam 1) hp).trans hlow,
        hhigh.trans (mul_le_mul_of_nonneg_right (add_le_add_right hlam 1) hp)⟩
    · push Not at hlam'
      have hlam₀ : lam ≤ 0 := hlam.trans hlam'.le
      have hcU₀ : lam * (Fintype.card V : ℝ) ≤ (#U : ℝ) :=
        (mul_nonpos_of_nonpos_of_nonneg hlam₀ (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
      have hcW₀ : lam * (Fintype.card V : ℝ) ≤ (#W : ℝ) :=
        (mul_nonpos_of_nonpos_of_nonneg hlam₀ (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
      obtain ⟨hlow, hhigh⟩ := h U W (Disjoint.mono hU hW hd) hcU₀ hcW₀
      exact ⟨(mul_le_mul_of_nonneg_right (sub_le_sub_left hlam 1) hp).trans hlow,
        hhigh.trans (mul_le_mul_of_nonneg_right (add_le_add_right hlam 1) hp)⟩

/-- Subset inheritance for bipartite `(λ, p)`-sparse-uniformity: if `A' ⊆ A` and `B' ⊆ B` have
`|A'| ≥ γ |A|` and `|B'| ≥ γ |B|` with `λ ≤ γ * λ'`, `λ ≤ λ'`, and `0 ≤ p`, then `(A', B')` is
bipartite `(λ', p)`-sparse-uniform. -/
theorem IsBipartiteSparseUniform.subset {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam lam' γ p : ℝ} {A B A' B' : Finset V}
    (h : G.IsBipartiteSparseUniform lam p A B) (hA' : A' ⊆ A) (hB' : B' ⊆ B)
    (hγA : γ * (#A : ℝ) ≤ (#A' : ℝ)) (hγB : γ * (#B : ℝ) ≤ (#B' : ℝ))
    (hγ : lam ≤ γ * lam') (hlam : lam ≤ lam') (hp : 0 ≤ p) :
    G.IsBipartiteSparseUniform lam' p A' B' :=
  fun U hU W hW hcU hcW ↦ by
    by_cases hlam' : 0 ≤ lam'
    · have hcU₀ : lam * (#A : ℝ) ≤ (#U : ℝ) := by
        calc lam * (#A : ℝ) ≤ (γ * lam') * (#A : ℝ) :=
              mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg _)
          _ = lam' * (γ * (#A : ℝ)) := by ring
          _ ≤ lam' * (#A' : ℝ) := mul_le_mul_of_nonneg_left hγA hlam'
          _ ≤ (#U : ℝ) := hcU
      have hcW₀ : lam * (#B : ℝ) ≤ (#W : ℝ) := by
        calc lam * (#B : ℝ) ≤ (γ * lam') * (#B : ℝ) :=
              mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg _)
          _ = lam' * (γ * (#B : ℝ)) := by ring
          _ ≤ lam' * (#B' : ℝ) := mul_le_mul_of_nonneg_left hγB hlam'
          _ ≤ (#W : ℝ) := hcW
      obtain ⟨hlow, hhigh⟩ := h U (hU.trans hA') W (hW.trans hB') hcU₀ hcW₀
      exact ⟨(mul_le_mul_of_nonneg_right (sub_le_sub_left hlam 1) hp).trans hlow,
        hhigh.trans (mul_le_mul_of_nonneg_right (add_le_add_right hlam 1) hp)⟩
    · push Not at hlam'
      have hlam₀ : lam ≤ 0 := hlam.trans hlam'.le
      have hcU₀ : lam * (#A : ℝ) ≤ (#U : ℝ) :=
        (mul_nonpos_of_nonpos_of_nonneg hlam₀ (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
      have hcW₀ : lam * (#B : ℝ) ≤ (#W : ℝ) :=
        (mul_nonpos_of_nonpos_of_nonneg hlam₀ (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
      obtain ⟨hlow, hhigh⟩ := h U (hU.trans hA') W (hW.trans hB') hcU₀ hcW₀
      exact ⟨(mul_le_mul_of_nonneg_right (sub_le_sub_left hlam 1) hp).trans hlow,
        hhigh.trans (mul_le_mul_of_nonneg_right (add_le_add_right hlam 1) hp)⟩

/-- Graph embeddings preserve and reflect `IsBipartiteSparseUniform` on mapped vertex subsets. -/
theorem isBipartiteSparseUniform_map_embedding_iff {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (φ : G ↪g G') {lam p : ℝ} {A B : Finset V} :
    G'.IsBipartiteSparseUniform lam p (A.map φ.toEmbedding) (B.map φ.toEmbedding) ↔
      G.IsBipartiteSparseUniform lam p A B := by
  classical
  refine ⟨fun h U hU W hW hcU hcW ↦ ?_, fun h U' hU' W' hW' hcU hcW ↦ ?_⟩
  · have hd := h (U.map φ.toEmbedding) (map_subset_map.mpr hU)
      (W.map φ.toEmbedding) (map_subset_map.mpr hW) (by simpa using hcU) (by simpa using hcW)
    rwa [edgeDensity_map_embedding φ] at hd
  · have hU₀ := filter_mem_map_eq φ.toEmbedding hU'
    have hW₀ := filter_mem_map_eq φ.toEmbedding hW'
    rw [← hU₀, ← hW₀, edgeDensity_map_embedding φ]
    rw [← hU₀, card_map, card_map] at hcU; rw [← hW₀, card_map, card_map] at hcW
    exact h _ (filter_subset _ A) _ (filter_subset _ B) hcU hcW

/-- Forward transport of `IsBipartiteSparseUniform` along a graph isomorphism `φ : G ≃g G'`. -/
theorem IsBipartiteSparseUniform.map_iso {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] {lam p : ℝ} {A B : Finset V}
    (h : G.IsBipartiteSparseUniform lam p A B) (φ : G ≃g G') :
    G'.IsBipartiteSparseUniform lam p
      (A.map φ.toEquiv.toEmbedding) (B.map φ.toEquiv.toEmbedding) :=
  (isBipartiteSparseUniform_map_embedding_iff φ.toRelEmbedding).mpr h

/-- Minimum average degree forced by bipartite `(λ, p)`-sparse-uniformity: if `(A, B)` with
`|A| = |B| = n` is bipartite `(λ, p)`-sparse-uniform with `0 < λ ≤ 1 / 4`, `0 < p`, and
`8 / λ ≤ n`, then `1 / (16 * λ) ≤ p * n`. -/
theorem IsBipartiteSparseUniform.one_div_sixteen_mul_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam p : ℝ} {A B : Finset V} {n : ℕ}
    (hG : G.IsBipartiteSparseUniform lam p A B) (hA : #A = n) (hB : #B = n)
    (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / 4) (hp : 0 < p) (hn : 8 / lam ≤ (n : ℝ)) :
    1 / (16 * lam) ≤ p * (n : ℝ) := by
  classical
  have h8 : 8 ≤ lam * (n : ℝ) := by nlinarith [(div_le_iff₀ hlam₀).mp hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith
  let k : ℕ := ⌈lam * (n : ℝ)⌉₊
  have hk_ge : lam * (n : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_pos_real : (0 : ℝ) < (k : ℝ) := (by linarith : (0 : ℝ) < lam * (n : ℝ)).trans_le hk_ge
  have hk_pos : 0 < k := Nat.cast_pos.mp hk_pos_real
  have hk_lt_add : (k : ℝ) < lam * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
  have hk_le_two_lam : (k : ℝ) ≤ 2 * lam * (n : ℝ) := by linarith
  have h2k_le_n : 2 * k ≤ n := Nat.cast_le (α := ℝ).mp (by push_cast; nlinarith)
  let degB : V → ℕ := fun a ↦ #{b ∈ B | G.Adj a b}
  let A_hi : Finset V := {a ∈ A | 2 * p * (n : ℝ) < (degB a : ℝ)}
  let A_lo : Finset V := {a ∈ A | (degB a : ℝ) ≤ 2 * p * (n : ℝ)}
  have hpart : #A_hi + #A_lo = n := by
    have hunion : A_hi ∪ A_lo = A := by
      ext a; simp only [A_hi, A_lo, mem_union, mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left, fun ha ↦
        (lt_or_ge (2 * p * (n : ℝ)) (degB a : ℝ)).imp (fun h ↦ ⟨ha, h⟩) (fun h ↦ ⟨ha, h⟩)⟩
    rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h2 h1),
      hunion, hA]
  have hA_hi_lt : #A_hi < k := by
    by_contra hge; push Not at hge
    obtain ⟨U, hU_sub, hU_card⟩ := exists_subset_card_eq hge
    have hup := (hG U (hU_sub.trans (filter_subset _ A)) B Subset.rfl
      (by rw [hA, hU_card]; exact hk_ge) (by rw [hB]; nlinarith)).2
    have hsum_gt : ∑ _a ∈ U, (2 * p * (n : ℝ)) < ((#(G.interedges U B) : ℕ) : ℝ) := by
      rw [card_interedges_eq_sum_filter_adj, Nat.cast_sum]
      exact sum_lt_sum_of_nonempty (card_pos.mp (hU_card ▸ hk_pos))
        fun a ha ↦ (mem_filter.mp (hU_sub ha)).2
    rw [sum_const, nsmul_eq_mul, hU_card] at hsum_gt
    rw [edgeDensity_def, hU_card, hB, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul,
      Rat.cast_natCast, Rat.cast_natCast, div_le_iff₀ (mul_pos hk_pos_real hn_pos)] at hup
    nlinarith [mul_pos hp (mul_pos hk_pos_real hn_pos)]
  obtain ⟨U, hU_sub, hU_card⟩ := exists_subset_card_eq (by omega : k ≤ #A_lo)
  have hUA : U ⊆ A := hU_sub.trans (filter_subset _ A)
  let N_U : Finset V := U.biUnion fun a ↦ {b ∈ B | G.Adj a b}
  have hN_U_sub : N_U ⊆ B := biUnion_subset.mpr fun _ _ ↦ filter_subset _ B
  have hN_U_card : (#N_U : ℝ) ≤ 4 * lam * p * (n : ℝ) ^ 2 := by
    have hbi : (#N_U : ℝ) ≤ ∑ a ∈ U, (degB a : ℝ) := by exact_mod_cast card_biUnion_le
    have hsum_le : ∑ a ∈ U, (degB a : ℝ) ≤ ∑ _a ∈ U, (2 * p * (n : ℝ)) :=
      sum_le_sum fun a ha ↦ (mem_filter.mp (hU_sub ha)).2
    rw [sum_const, nsmul_eq_mul, hU_card] at hsum_le
    calc (#N_U : ℝ) ≤ (k : ℝ) * (2 * p * (n : ℝ)) := hbi.trans hsum_le
      _ ≤ (2 * lam * (n : ℝ)) * (2 * p * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hk_le_two_lam (by positivity)
      _ = 4 * lam * p * (n : ℝ) ^ 2 := by ring
  by_contra hlt; push Not at hlt
  have hprod_lt : 16 * lam * (p * (n : ℝ)) < 1 := (lt_div_iff₀' (by positivity)).mp hlt
  have hN_U_lt : (#N_U : ℝ) < (1 / 4) * (n : ℝ) :=
    hN_U_card.trans_lt (by nlinarith [mul_lt_mul_of_pos_right (by linarith :
      4 * lam * p * (n : ℝ) < 1 / 4) hn_pos])
  let W : Finset V := B \ N_U
  have hW_real : (#W : ℝ) + (#N_U : ℝ) = (n : ℝ) := by
    exact_mod_cast (card_sdiff_add_card_eq_card hN_U_sub).trans hB
  have hinter_empty : G.interedges U W = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun ⟨a, b⟩ hab ↦ by
      obtain ⟨ha, hbW, hadj⟩ := (G.mk_mem_interedges_iff).mp hab
      exact (mem_sdiff.mp hbW).2 (mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨(mem_sdiff.mp hbW).1,
        hadj⟩⟩)
  have hlow := (hG U hUA W sdiff_subset (by rw [hA, hU_card]; exact hk_ge)
    (by rw [hB]; nlinarith)).1
  rw [edgeDensity_def, hinter_empty, card_empty, Nat.cast_zero, zero_div, Rat.cast_zero] at hlow
  nlinarith

private lemma exists_superset_subset_card_eq {S A : Finset V} {t : ℕ}
    (hSA : S ⊆ A) (hSt : #S ≤ t) (htA : t ≤ #A) :
    ∃ S' ⊆ A, S ⊆ S' ∧ #S' = t := by
  classical
  have hsdiff : t - #S ≤ #(A \ S) := by have := card_sdiff_add_card_eq_card hSA; omega
  obtain ⟨R, hR_sub, hR_card⟩ := exists_subset_card_eq hsdiff
  refine ⟨S ∪ R, union_subset hSA (hR_sub.trans sdiff_subset), subset_union_left, ?_⟩
  rw [card_union_of_disjoint (disjoint_sdiff_self_right.mono_right hR_sub), hR_card]; omega

private lemma card_interedges_subset_le_two_mul {G : SimpleGraph V}
    [DecidableRel G.Adj] {lam p : ℝ} {A B S T : Finset V} {n u w : ℕ}
    (hG : G.IsBipartiteSparseUniform lam p A B) (hA : #A = n) (hB : #B = n)
    (hlam₁ : lam ≤ 1) (hp : 0 ≤ p) (hSA : S ⊆ A) (hTB : T ⊆ B)
    (hSu : #S ≤ u) (hTw : #T ≤ w)
    (hu_lam : lam * (n : ℝ) ≤ (u : ℝ)) (hw_lam : lam * (n : ℝ) ≤ (w : ℝ)) :
    ((#(G.interedges S T) : ℕ) : ℝ) ≤ 2 * p * (u : ℝ) * (w : ℝ) := by
  classical
  let k : ℕ := ⌈lam * (n : ℝ)⌉₊
  have hk_ge : lam * (n : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_n : k ≤ n := Nat.ceil_le.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  obtain ⟨S', hS'A, hSS', hS'_card⟩ := exists_superset_subset_card_eq hSA (le_max_left #S k)
    (max_le (card_le_card hSA) (hA ▸ hk_n))
  obtain ⟨T', hT'B, hTT', hT'_card⟩ := exists_superset_subset_card_eq hTB (le_max_left #T k)
    (max_le (card_le_card hTB) (hB ▸ hk_n))
  have hS'_le_u : #S' ≤ u := hS'_card ▸ max_le hSu (Nat.ceil_le.mpr hu_lam)
  have hT'_le_w : #T' ≤ w := hT'_card ▸ max_le hTw (Nat.ceil_le.mpr hw_lam)
  rcases S'.eq_empty_or_nonempty with rfl | hS'_ne
  · rw [subset_empty.mp hSS', interedges_empty_left, card_empty, Nat.cast_zero]; positivity
  rcases T'.eq_empty_or_nonempty with rfl | hT'_ne
  · rw [show G.interedges S T = ∅ by simp [interedges_def, subset_empty.mp hTT'],
      card_empty, Nat.cast_zero]
    positivity
  have hS'_pos : (0 : ℝ) < (#S' : ℝ) := Nat.cast_pos.mpr hS'_ne.card_pos
  have hT'_pos : (0 : ℝ) < (#T' : ℝ) := Nat.cast_pos.mpr hT'_ne.card_pos
  have hcS' : lam * (#A : ℝ) ≤ (#S' : ℝ) := by
    rw [hA, hS'_card]; exact hk_ge.trans (Nat.cast_le.mpr (le_max_right #S k))
  have hcT' : lam * (#B : ℝ) ≤ (#T' : ℝ) := by
    rw [hB, hT'_card]; exact hk_ge.trans (Nat.cast_le.mpr (le_max_right #T k))
  have hup : (G.edgeDensity S' T' : ℝ) ≤ 2 * p :=
    ((hG S' hS'A T' hT'B hcS' hcT').2).trans (by nlinarith)
  rw [edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast,
    Rat.cast_natCast, div_le_iff₀ (mul_pos hS'_pos hT'_pos)] at hup
  have hprod_le : (#S' : ℝ) * (#T' : ℝ) ≤ (u : ℝ) * (w : ℝ) :=
    mul_le_mul (Nat.cast_le.mpr hS'_le_u) (Nat.cast_le.mpr hT'_le_w)
      (by positivity) (by positivity)
  calc ((#(G.interedges S T) : ℕ) : ℝ)
      ≤ ((#(G.interedges S' T') : ℕ) : ℝ) :=
        Nat.cast_le.mpr (card_le_card (G.interedges_mono hSS' hTT'))
    _ ≤ 2 * p * ((#S' : ℝ) * (#T' : ℝ)) := hup
    _ ≤ 2 * p * ((u : ℝ) * (w : ℝ)) := mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = 2 * p * (u : ℝ) * (w : ℝ) := by ring

/-- Induced upper-uniformity on balanced bipartite subsets: if `H ≤ G` has no internal edges
inside `X₀` or inside `Y₀`, where `X₀ ⊆ A` and `Y₀ ⊆ B` are disjoint sets of size `m` inside
`A, B` of size `n`, and `(A, B)` is bipartite `(λ, p)`-sparse-uniform in `G` with `λ ≤ 1`,
`0 ≤ p`, and `λ * n ≤ η * m`, then `H.induce (X₀ ∪ Y₀)` is `(η, 4, p)`-upper-uniform. -/
theorem IsBipartiteSparseUniform.isUpperUniform_induce [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {lam η p : ℝ} {A B X₀ Y₀ : Finset V} {n m : ℕ}
    (hG : G.IsBipartiteSparseUniform lam p A B) (hHG : H ≤ G)
    (hX₀_indep : ∀ ⦃u v : V⦄, u ∈ X₀ → v ∈ X₀ → ¬ H.Adj u v)
    (hY₀_indep : ∀ ⦃u v : V⦄, u ∈ Y₀ → v ∈ Y₀ → ¬ H.Adj u v)
    (hd : Disjoint X₀ Y₀) (hX₀ : X₀ ⊆ A) (hY₀ : Y₀ ⊆ B)
    (hA : #A = n) (hB : #B = n) (hX₀_card : #X₀ = m) (hY₀_card : #Y₀ = m)
    (hlam₁ : lam ≤ 1) (hp : 0 ≤ p) (hlam_η : lam * (n : ℝ) ≤ η * (m : ℝ)) :
    (H.induce (↑(X₀ ∪ Y₀) : Set V)).IsUpperUniform η 4 p := by
  rw [isUpperUniform_iff]
  intro U W _hdUW hU hW
  rcases U.eq_empty_or_nonempty with rfl | hU_ne
  · simp [hp]
  rcases W.eq_empty_or_nonempty with rfl | hW_ne
  · simp [hp]
  have hcard_V₀ : Fintype.card (↑(X₀ ∪ Y₀) : Set V) = 2 * m :=
    (Fintype.card_coe (X₀ ∪ Y₀)).trans
      (by rw [card_union_of_disjoint hd, hX₀_card, hY₀_card, two_mul])
  have hu_lam : lam * (n : ℝ) ≤ (#U : ℝ) := by
    rw [hcard_V₀, Nat.cast_mul, Nat.cast_ofNat] at hU; nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hw_lam : lam * (n : ℝ) ≤ (#W : ℝ) := by
    rw [hcard_V₀, Nat.cast_mul, Nat.cast_ofNat] at hW; nlinarith [Nat.cast_nonneg (α := ℝ) m]
  let emb : H.induce (↑(X₀ ∪ Y₀) : Set V) ↪g H := ⟨Function.Embedding.subtype _, Iff.rfl⟩
  let U' : Finset V := U.map emb.toEmbedding
  let W' : Finset V := W.map emb.toEmbedding
  have hU'_sub : U' ⊆ X₀ ∪ Y₀ := fun x hx ↦ by
    rcases mem_map.mp hx with ⟨⟨v, hv⟩, _, rfl⟩; exact mem_coe.mp hv
  have hW'_sub : W' ⊆ X₀ ∪ Y₀ := fun y hy ↦ by
    rcases mem_map.mp hy with ⟨⟨v, hv⟩, _, rfl⟩; exact mem_coe.mp hv
  have hinter_le :
      #(H.interedges U' W') ≤ #(G.interedges (U' ∩ X₀) (W' ∩ Y₀)) +
        #(G.interedges (U' ∩ Y₀) (W' ∩ X₀)) := by
    refine (card_le_card fun ⟨u, w⟩ he ↦ ?_).trans (card_union_le _ _)
    obtain ⟨hu, hw, hadjH⟩ := (H.mk_mem_interedges_iff).mp he
    rcases mem_union.mp (hU'_sub hu) with huX | huY <;>
      rcases mem_union.mp (hW'_sub hw) with hwX | hwY
    · exact absurd hadjH (hX₀_indep huX hwX)
    · exact mem_union_left _ ((G.mk_mem_interedges_iff).mpr
        ⟨mem_inter.mpr ⟨hu, huX⟩, mem_inter.mpr ⟨hw, hwY⟩, hHG hadjH⟩)
    · exact mem_union_right _ ((G.mk_mem_interedges_iff).mpr
        ⟨mem_inter.mpr ⟨hu, huY⟩, mem_inter.mpr ⟨hw, hwX⟩, hHG hadjH⟩)
    · exact absurd hadjH (hY₀_indep huY hwY)
  have hU'_card : #(U' ∩ X₀) ≤ #U := (card_le_card inter_subset_left).trans_eq (card_map _)
  have hU'_cardY : #(U' ∩ Y₀) ≤ #U := (card_le_card inter_subset_left).trans_eq (card_map _)
  have hW'_card : #(W' ∩ Y₀) ≤ #W := (card_le_card inter_subset_left).trans_eq (card_map _)
  have hW'_cardX : #(W' ∩ X₀) ≤ #W := (card_le_card inter_subset_left).trans_eq (card_map _)
  have hb1 := card_interedges_subset_le_two_mul hG hA hB hlam₁ hp
    (inter_subset_right.trans hX₀) (inter_subset_right.trans hY₀)
    hU'_card hW'_card hu_lam hw_lam
  have hb2 := card_interedges_subset_le_two_mul hG.symm hB hA hlam₁ hp
    (inter_subset_right.trans hY₀) (inter_subset_right.trans hX₀)
    hU'_cardY hW'_cardX hu_lam hw_lam
  rw [edgeDensity_def, ← card_interedges_map_embedding emb U W, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast,
    div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hU_ne.card_pos) (Nat.cast_pos.mpr hW_ne.card_pos))]
  have hinter_real : ((#(H.interedges U' W') : ℕ) : ℝ) ≤
      ((#(G.interedges (U' ∩ X₀) (W' ∩ Y₀)) : ℕ) : ℝ) +
        ((#(G.interedges (U' ∩ Y₀) (W' ∩ X₀)) : ℕ) : ℝ) := by exact_mod_cast hinter_le
  linarith

/-- Induced upper-uniformity when `H ≤ G` is supported solely on edges between disjoint sets
`X₀ ⊆ A` and `Y₀ ⊆ B`. -/
theorem IsBipartiteSparseUniform.isUpperUniform_induce_of_support [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] {lam η p : ℝ}
    {A B X₀ Y₀ : Finset V} {n m : ℕ}
    (hG : G.IsBipartiteSparseUniform lam p A B) (hHG : H ≤ G)
    (hsupp : ∀ ⦃u v : V⦄, H.Adj u v → (u ∈ X₀ ∧ v ∈ Y₀) ∨ (u ∈ Y₀ ∧ v ∈ X₀))
    (hd : Disjoint X₀ Y₀) (hX₀ : X₀ ⊆ A) (hY₀ : Y₀ ⊆ B)
    (hA : #A = n) (hB : #B = n) (hX₀_card : #X₀ = m) (hY₀_card : #Y₀ = m)
    (hlam₁ : lam ≤ 1) (hp : 0 ≤ p) (hlam_η : lam * (n : ℝ) ≤ η * (m : ℝ)) :
    (H.induce (↑(X₀ ∪ Y₀) : Set V)).IsUpperUniform η 4 p :=
  hG.isUpperUniform_induce hHG
    (fun _ _ hu hv hadj ↦ (hsupp hadj).elim (fun h ↦ Finset.disjoint_left.mp hd hv h.2)
      (fun h ↦ Finset.disjoint_left.mp hd hu h.1))
    (fun _ _ hu hv hadj ↦ (hsupp hadj).elim (fun h ↦ Finset.disjoint_left.mp hd h.1 hu)
      (fun h ↦ Finset.disjoint_left.mp hd h.2 hv))
    hd hX₀ hY₀ hA hB hX₀_card hY₀_card hlam₁ hp hlam_η

end SparseUniformity

/-! ### Section 3: Base Cases and Sharpness Theorems Under Standard Lean Axioms -/

section BaseCasesAndSharpness

/-- Unconditional large-`p` / linear-subset regime of two-sided GKRS inheritance under standard
Lean axioms: when `2 * ε₀ / (ε' * α) ≤ p`, `ε₀ ≤ ε'`, `(α / 2) * p * |X| ≤ q₁`, and
`(α / 2) * p * |Y| ≤ q₂`, every subpair `(X', Y') ∈ X.powersetCard q₁ ×ˢ Y.powersetCard q₂`
inherits `(ε', α, p)`-lower-density (zero exceptional pairs). -/
theorem card_not_isLowerDensePair_eq_zero_of_le_p {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {ε₀ ε' α p : ℝ} {X Y : Finset V} {q₁ q₂ : ℕ}
    (h : G.IsLowerDensePair ε₀ α p X Y) (hα : 0 < α) (hε' : 0 < ε') (hp : 0 ≤ p)
    (hε : ε₀ ≤ ε') (hp_lb : 2 * ε₀ / (ε' * α) ≤ p)
    (hq₁ : (α / 2) * p * (#X : ℝ) ≤ (q₁ : ℝ))
    (hq₂ : (α / 2) * p * (#Y : ℝ) ≤ (q₂ : ℝ)) :
    #(G.badLowerDensePairs ε' α p X Y q₁ q₂) = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro P hP
  obtain ⟨hP1_sub, hP1_card, hP2_sub, hP2_card, hnot⟩ := mem_badLowerDensePairs_iff.mp hP
  have hεγ : ε₀ ≤ ((α / 2) * p) * ε' := by linarith [(div_le_iff₀ (mul_pos hε' hα)).mp hp_lb]
  exact hnot (h.subset hP1_sub hP2_sub (by rwa [hP1_card]) (by rwa [hP2_card]) hεγ hε hp)

/-- Positive benchmark witness on `Fin 4` under standard Lean axioms: the complete graph `K_4` is
`(1 / 4, 1, 1)`-lower-dense on `({0, 1}, {2, 3})`. -/
theorem isLowerDensePair_top :
    (⊤ : SimpleGraph (Fin 4)).IsLowerDensePair (1 / 4) 1 1 {0, 1} {2, 3} := by
  intro X' hX' Y' hY' hcX hcY
  have hX_pos : (0 : ℝ) < (#X' : ℝ) := by
    rw [show #({0, 1} : Finset (Fin 4)) = 2 by decide] at hcX; push_cast at hcX; linarith
  have hY_pos : (0 : ℝ) < (#Y' : ℝ) := by
    rw [show #({2, 3} : Finset (Fin 4)) = 2 by decide] at hcY; push_cast at hcY; linarith
  have hd : Disjoint X' Y' :=
    Disjoint.mono hX' hY' (by decide : Disjoint ({0, 1} : Finset (Fin 4)) {2, 3})
  have hinter : (⊤ : SimpleGraph (Fin 4)).interedges X' Y' = X' ×ˢ Y' := by
    ext ⟨a, b⟩; simp only [mem_interedges_iff, mem_product, top_adj, ne_eq]
    exact ⟨fun ⟨ha, hb, _⟩ ↦ ⟨ha, hb⟩, fun ⟨ha, hb⟩ ↦ ⟨ha, hb, hd.forall_ne_finset ha hb⟩⟩
  rw [edgeDensity_def, hinter, card_product, Nat.cast_mul, div_self
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.cast_pos.mp hX_pos).ne')
      (Nat.cast_ne_zero.mpr (Nat.cast_pos.mp hY_pos).ne')), Rat.cast_one]
  norm_num

/-- Negative benchmark witness on `Fin 4` under standard Lean axioms: the empty graph on `Fin 4`
fails `(1 / 4, 1 / 2, 1)`-lower-density on `({0, 1}, {2, 3})`. -/
theorem not_isLowerDensePair_bot :
    ¬ (⊥ : SimpleGraph (Fin 4)).IsLowerDensePair (1 / 4) (1 / 2) 1 {0, 1} {2, 3} := by
  intro h
  have hd := h {0, 1} Subset.rfl {2, 3} Subset.rfl
    (by rw [show #({0, 1} : Finset (Fin 4)) = 2 by decide]; norm_num)
    (by rw [show #({2, 3} : Finset (Fin 4)) = 2 by decide]; norm_num)
  have hinter : (⊥ : SimpleGraph (Fin 4)).interedges {0, 1} {2, 3} = ∅ := by decide
  rw [edgeDensity_def, hinter, card_empty, Nat.cast_zero, zero_div, Rat.cast_zero] at hd
  norm_num at hd

/-- Sharpness of the `C₀ / p ≤ q` lower bound at `q = 1` under standard Lean axioms: in any graph
`G` where every vertex `x ∈ X` has at most `(1 - ε') * |Y|` neighbors in a nonempty set `Y`, every
singleton `{x} ∈ X.powersetCard 1` fails `(ε', α, p)`-lower-density when `0 < ε' < α` and `0 < p`,
yielding `#X` exceptional `1`-element subsets. -/
theorem card_not_isLowerDensePair_powersetCard_one_eq_card {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {ε' α p : ℝ} {X Y : Finset V}
    (hε' : 0 < ε') (hε'α : ε' < α) (hp : 0 < p) (hY : Y.Nonempty)
    (hdeg : ∀ x ∈ X, ((#{y ∈ Y | G.Adj x y} : ℕ) : ℝ) ≤ (1 - ε') * (#Y : ℝ)) :
    #(G.badLowerDenseSubsets ε' α p X Y 1) = #X := by
  classical
  have hsub : G.badLowerDenseSubsets ε' α p X Y 1 = X.powersetCard 1 := by
    ext X'
    rw [mem_badLowerDenseSubsets_iff, mem_powersetCard]
    refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩,
      fun ⟨hX'_sub, hX'_card⟩ ↦ ⟨hX'_sub, hX'_card, fun hlow ↦ ?_⟩⟩
    obtain ⟨x, rfl⟩ := card_eq_one.mp hX'_card
    have hdeg_x := hdeg x (singleton_subset_iff.mp hX'_sub)
    have hε'_le_one : ε' ≤ 1 := by
      have h1 := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hdeg_x)
        (Nat.cast_pos.mpr hY.card_pos)
      linarith
    let Y' : Finset V := {y ∈ Y | ¬ G.Adj x y}
    have hY'_real : ((#{y ∈ Y | G.Adj x y} : ℕ) : ℝ) + (#Y' : ℝ) = (#Y : ℝ) := by
      exact_mod_cast card_filter_add_card_filter_not (s := Y) (p := G.Adj x)
    have hY'_ge : ε' * (#Y : ℝ) ≤ (#Y' : ℝ) := by linarith
    have hY'_pos : (0 : ℝ) < (#Y' : ℝ) :=
      (mul_pos hε' (Nat.cast_pos.mpr hY.card_pos)).trans_le hY'_ge
    have hinter_emp : G.interedges {x} Y' = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun ⟨u, y⟩ huy ↦ by
        rcases (G.mk_mem_interedges_iff).mp huy with ⟨hu, hyY', hadj⟩
        exact (mem_filter.mp hyY').2 ((mem_singleton.mp hu) ▸ hadj)
    have hd := hlow {x} Subset.rfl Y' (filter_subset _ Y)
      (by rw [card_singleton, Nat.cast_one]; linarith) hY'_ge
    rw [edgeDensity_def, hinter_emp, card_singleton, card_empty, Nat.cast_zero, Nat.cast_one,
      one_mul, Rat.cast_div, Rat.cast_zero, Rat.cast_natCast, le_div_iff₀ hY'_pos] at hd
    exact absurd hd (not_le.mpr (mul_pos (mul_pos (sub_pos.mpr hε'α) hp) hY'_pos))
  rw [hsub, card_powersetCard, Nat.choose_one_right]

/-- Sharpness of shrinking `ε₀` below `ε'` under standard Lean axioms: for every `1 ≤ k` and
`1 ≤ q ≤ k`, there exist a simple graph `G` on `Fin (16 * k)` and disjoint vertex subsets `X, Y`
of cardinality `8 * k` such that `(X, Y)` is genuinely `(1 / 4, 1 / 2, 1)`-lower-dense (with
positive density lower bound `1 / 4 > 0`), yet `1 ≤ k.choose q` and at least `k.choose q` subsets
`X' ∈ X.powersetCard q` fail `(1 / 8, 1 / 2, 1)`-lower-density with `Y`. -/
theorem exists_bad_powersetCard_of_small_q {k q : ℕ} (hk : 1 ≤ k) (hq₁ : 1 ≤ q) (hqk : q ≤ k) :
    ∃ (G : SimpleGraph (Fin (16 * k))) (_ : DecidableRel G.Adj) (X Y : Finset (Fin (16 * k))),
      Disjoint X Y ∧ #X = 8 * k ∧ #Y = 8 * k ∧
      G.IsLowerDensePair (1 / 4) (1 / 2) 1 X Y ∧
      1 ≤ k.choose q ∧
      k.choose q ≤ #(G.badLowerDenseSubsets (1 / 8) (1 / 2) 1 X Y q) := by
  let G : SimpleGraph (Fin (16 * k)) :=
    { Adj := fun u v ↦
        (k ≤ u.val ∧ u.val < 8 * k ∧ 8 * k ≤ v.val) ∨ (k ≤ v.val ∧ v.val < 8 * k ∧ 8 * k ≤ u.val)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u h ↦ by rcases h with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> omega⟩ }
  let instDec : DecidableRel G.Adj := fun u v ↦
    inferInstanceAs (Decidable ((k ≤ u.val ∧ u.val < 8 * k ∧ 8 * k ≤ v.val) ∨
      (k ≤ v.val ∧ v.val < 8 * k ∧ 8 * k ≤ u.val)))
  let eX : Fin (8 * k) ↪ Fin (16 * k) :=
    ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  let eY : Fin (8 * k) ↪ Fin (16 * k) :=
    ⟨fun i ↦ ⟨8 * k + i.val, by omega⟩, fun _ _ h ↦ by
      have hv : 8 * k + _ = 8 * k + _ := congrArg Fin.val h
      exact Fin.ext (by omega)⟩
  let eX₁ : Fin k ↪ Fin (16 * k) :=
    ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  let X : Finset (Fin (16 * k)) := univ.map eX
  let Y : Finset (Fin (16 * k)) := univ.map eY
  let X₁ : Finset (Fin (16 * k)) := univ.map eX₁
  have hX_mem : ∀ v : Fin (16 * k), v ∈ X ↔ v.val < 8 * k := fun v ↦ by
    simp only [X, eX, mem_map, mem_univ, true_and]
    exact ⟨by rintro ⟨i, rfl⟩; exact i.isLt, fun hv ↦ ⟨⟨v.val, hv⟩, by ext; rfl⟩⟩
  have hY_mem : ∀ v : Fin (16 * k), v ∈ Y ↔ 8 * k ≤ v.val := fun v ↦ by
    simp only [Y, eY, mem_map, mem_univ, true_and]
    refine ⟨by rintro ⟨i, rfl⟩; exact Nat.le_add_right _ _, fun hv ↦ ⟨⟨v.val -
        8 * k, by omega⟩, ?_⟩⟩
    exact Fin.ext (by change 8 * k + (v.val - 8 * k) = v.val; omega)
  have hX₁_mem : ∀ v : Fin (16 * k), v ∈ X₁ ↔ v.val < k := fun v ↦ by
    simp only [X₁, eX₁, mem_map, mem_univ, true_and]
    exact ⟨by rintro ⟨i, rfl⟩; exact i.isLt, fun hv ↦ ⟨⟨v.val, hv⟩, by ext; rfl⟩⟩
  have hX_card : #X = 8 * k := by simp [X]
  have hY_card : #Y = 8 * k := by simp [Y]
  have hX₁_card : #X₁ = k := by simp [X₁]
  have hX₁_sub : X₁ ⊆ X := fun v hv ↦ (hX_mem v).mpr (by have := (hX₁_mem v).mp hv; omega)
  have hdXY : Disjoint X Y := Finset.disjoint_left.mpr fun v hvX hvY ↦ by
    have := (hX_mem v).mp hvX; have := (hY_mem v).mp hvY; omega
  refine ⟨G, instDec, X, Y, hdXY, hX_card, hY_card, ?_, Nat.choose_pos hqk, ?_⟩
  · intro X' hX' Y' hY' hcX hcY
    rw [hX_card, Nat.cast_mul, Nat.cast_ofNat] at hcX
    rw [hY_card, Nat.cast_mul, Nat.cast_ofNat] at hcY
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hX'_pos : (0 : ℝ) < (#X' : ℝ) := by linarith
    have hY'_pos : (0 : ℝ) < (#Y' : ℝ) := by linarith
    let X'_good : Finset (Fin (16 * k)) := X' \ X₁
    have hgood_card : (#X' : ℝ) - (k : ℝ) ≤ (#X'_good : ℝ) := by
      have hle : (#(X' ∩ X₁) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (card_le_card inter_subset_right).trans hX₁_card.le
      have hadd : (#X'_good : ℝ) + (#(X' ∩ X₁) : ℝ) = (#X' : ℝ) := by
        exact_mod_cast card_sdiff_add_card_inter X' X₁
      linarith
    have hprod_sub : X'_good ×ˢ Y' ⊆ @interedges _ G instDec X' Y' := fun ⟨u, v⟩ huv ↦ by
      rcases mem_product.mp huv with ⟨hu, hv⟩
      rw [mem_sdiff] at hu
      have huX : u.val < 8 * k := (hX_mem u).mp (hX' hu.1)
      have huX₁ : ¬ u.val < k := fun hlt ↦ hu.2 ((hX₁_mem u).mpr hlt)
      exact (@mk_mem_interedges_iff _ G instDec X' Y' u v).mpr
        ⟨hu.1, hv, Or.inl ⟨by omega, huX, (hY_mem v).mp (hY' hv)⟩⟩
    have hinter_ge :
        (#X'_good : ℝ) * (#Y' : ℝ) ≤ ((#(@interedges _ G instDec X' Y') : ℕ) : ℝ) := by
      have hnat := card_le_card hprod_sub; rw [card_product] at hnat; exact_mod_cast hnat
    rw [@edgeDensity_def _ G instDec, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul,
      Rat.cast_natCast, Rat.cast_natCast, le_div_iff₀ (mul_pos hX'_pos hY'_pos)]
    nlinarith
  · have hsub_bad : X₁.powersetCard q ⊆
        @badLowerDenseSubsets _ G instDec (1 / 8) (1 / 2) 1 X Y q := by
      intro X' hX'
      obtain ⟨hX'₁, hX'_card⟩ := mem_powersetCard.mp hX'
      refine (@mem_badLowerDenseSubsets_iff _ G instDec _ _ _ _ _ _ _).mpr
        ⟨hX'₁.trans hX₁_sub, hX'_card, fun hlow ↦ ?_⟩
      have hinter_emp : @interedges _ G instDec X' Y = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun ⟨u, v⟩ huv ↦ by
          obtain ⟨hu, hv, hadj⟩ := (@mk_mem_interedges_iff _ G instDec X' Y u v).mp huv
          have := (hX₁_mem u).mp (hX'₁ hu); have := (hY_mem v).mp hv
          rcases hadj with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq₁
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hd := hlow X' Subset.rfl Y Subset.rfl (by rw [hX'_card]; linarith)
        (by rw [hY_card, Nat.cast_mul, Nat.cast_ofNat]; linarith)
      rw [@edgeDensity_def _ G instDec, hinter_emp, card_empty, Nat.cast_zero, zero_div,
        Rat.cast_zero] at hd
      norm_num at hd
    calc k.choose q = #(X₁.powersetCard q) := by rw [card_powersetCard, hX₁_card]
      _ ≤ #(@badLowerDenseSubsets _ G instDec (1 / 8) (1 / 2) 1 X Y q) := card_le_card hsub_bad

end BaseCasesAndSharpness

/-! ### Section 4: Gerke–Kohayakawa–Rödl–Steger (2007) Inheritance Theorems and Corollaries -/

section GkrsInheritance

/-- **Gerke–Kohayakawa–Rödl–Steger (2007) one-sided sparse lower-regularity inheritance**: for
every `0 < α ≤ 1`, `0 < ε'`, and `0 < β`, there exist `0 < ε₀` and `0 < C₀` such that for every
simple graph `G`, disjoint vertex subsets `X, Y`, density scale `0 < p ≤ 1`, and subset size `q`
satisfying `C₀ / p ≤ q ≤ |X|` and `C₀ / p ≤ |Y|`, if `(X, Y)` is `(ε₀, α, p)`-lower-dense in `G`,
then at most `β ^ q * |X|.choose q` subsets `X' ∈ X.powersetCard q` fail
`(ε', α, p)`-lower-density against `Y` (Gerke, Kohayakawa, Rödl, and Steger, *J. Combin. Theory
Ser. B* **97**(1) (2007), 34–56). -/
theorem gerke_kohayakawa_rodl_steger_oneSided.{u}
    {alpha eps' beta : ℝ} (ha0 : 0 < alpha) (ha1 : alpha ≤ 1) (heps' : 0 < eps')
    (hbeta : 0 < beta) :
    ∃ eps0 : ℝ, ∃ C0 : ℝ, 0 < eps0 ∧ 0 < C0 ∧
      ∀ {V : Type u} (G : SimpleGraph V) [DecidableRel G.Adj]
        (X Y : Finset V) {p : ℝ} (q : ℕ),
        Disjoint X Y → 0 < p → p ≤ 1 →
        C0 / p ≤ (q : ℝ) → q ≤ #X → C0 / p ≤ (#Y : ℝ) →
        G.IsLowerDensePair eps0 alpha p X Y →
        (#(G.badLowerDenseSubsets eps' alpha p X Y q) : ℝ) ≤
          beta ^ q * ((#X).choose q : ℝ) := by
  have _ := ha0
  by_cases hae : alpha ≤ eps'
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, fun {V} G _ X Y {p} q _ hp0 _ _ _ _ _ ↦ ?_⟩
    have hemp : G.badLowerDenseSubsets eps' alpha p X Y q = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun X' hX' ↦
        (mem_badLowerDenseSubsets_iff.mp hX').2.2
          (isLowerDensePair_of_alpha_le_eps G hae hp0.le X' Y)
    rw [hemp, card_empty, Nat.cast_zero]; positivity
  by_cases hb1 : 1 ≤ beta
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, fun {V} G _ X Y {p} q _ _ _ _ _ _ _ ↦ ?_⟩
    have hsub : G.badLowerDenseSubsets eps' alpha p X Y q ⊆ X.powersetCard q := fun X' hX' ↦
      mem_powersetCard.mpr ⟨(mem_badLowerDenseSubsets_iff.mp hX').1,
        (mem_badLowerDenseSubsets_iff.mp hX').2.1⟩
    calc (#(G.badLowerDenseSubsets eps' alpha p X Y q) : ℝ)
        ≤ (#(X.powersetCard q) : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
      _ = 1 * ((#X).choose q : ℝ) := by rw [card_powersetCard, one_mul]
      _ ≤ beta ^ q * ((#X).choose q : ℝ) :=
          mul_le_mul_of_nonneg_right (one_le_pow₀ hb1) (Nat.cast_nonneg _)
  push Not at hae hb1
  let L : ℕ := Nat.ceil (1 / eps')
  have hL_ge : 1 / eps' ≤ (L : ℝ) := Nat.le_ceil _
  have hL_pos : 1 ≤ L := Nat.cast_pos.mp ((one_div_pos.mpr heps').trans_le hL_ge)
  let K : ℕ := 32 * L
  let γ : ℝ := (beta / 2) ^ L
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ < 1 := pow_lt_one₀ (by positivity) (by linarith) (by omega)
  let eps0 : ℝ := min (eps' ^ 2 / 8) (min (eps' / 16) ((γ / 8) ^ K))
  have heps0_pos : 0 < eps0 := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have heps0_sq : eps0 ≤ eps' ^ 2 / 8 := min_le_left _ _
  have heps0_16 : eps0 ≤ eps' / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have heps0_K : eps0 ≤ (γ / 8) ^ K := (min_le_right _ _).trans (min_le_right _ _)
  have heps'1 : eps' < 1 := hae.trans_le ha1
  let C : ℝ := 4096 / eps' ^ 5
  have hC_ge2 : 2 ≤ C := by
    have h1 : eps' ^ 5 ≤ 1 := pow_le_one₀ heps'.le heps'1.le
    rw [le_div_iff₀ (pow_pos heps' 5)]; linarith
  let C0 : ℝ := 64 * C / eps' ^ 2
  have hC0_pos : 0 < C0 := by positivity
  refine ⟨eps0, C0, heps0_pos, hC0_pos,
    fun {V} G _ X Y {p} q _ hp0 hp1 hqC hqX hYC hlow ↦ ?_⟩
  classical
  have hYne : Y.Nonempty := card_pos.mp (Nat.cast_pos.mp ((div_pos hC0_pos hp0).trans_le hYC))
  let m : ℕ := Nat.ceil (C / p)
  have hm_ge_C : C / p ≤ (m : ℝ) := Nat.le_ceil _
  have hm2 : 2 ≤ m := by
    have h1 : (2 : ℝ) ≤ C / p := by rw [le_div_iff₀ hp0]; linarith
    exact_mod_cast h1.trans hm_ge_C
  have hm_le_2C : (m : ℝ) ≤ 2 * C / p := by
    have hlt : (m : ℝ) < C / p + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ C / p := by rw [le_div_iff₀ hp0]; linarith
    have h2 : 2 * C / p = C / p + C / p := by ring
    linarith
  let BadS : ℕ → Finset (Finset V) := fun s ↦
    (X.powersetCard s).filter fun S ↦
      ∃ Y' ⊆ Y, eps' * (#Y : ℝ) ≤ (#Y' : ℝ) ∧
        (#(G.interedges S Y') : ℝ) < (alpha - eps') * p * (#S : ℝ) * (#Y' : ℝ)
  have hBadS_bound : ∀ s : ℕ, eps' * (q : ℝ) ≤ (s : ℝ) → s ≤ q →
      (#(BadS s) : ℝ) ≤ γ ^ s * ((#X).choose s : ℝ) := by
    intro s hs_ge _
    have hm_le_s32 : (m : ℝ) ≤ eps' / 32 * (s : ℝ) := by
      have h1 : eps' * (C0 / p) ≤ (s : ℝ) :=
        (mul_le_mul_of_nonneg_left hqC heps'.le).trans hs_ge
      have h2 : eps' / 32 * (eps' * (C0 / p)) = 2 * C / p := by
        dsimp only [C0]; field_simp [heps'.ne', hp0.ne']; ring
      have h3 : eps' / 32 * (eps' * (C0 / p)) ≤ eps' / 32 * (s : ℝ) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    have hfix := PaperLib.SimpleGraph.card_lowDensitySubsets_le G heps' hae ha1 hp0
      heps0_pos heps0_sq heps0_16 hYne hm2 hm_ge_C hm_le_s32 hlow
    set t0 : ℕ := Nat.ceil (eps' / 32 * (s : ℝ))
    have ht0_ge : eps' / 32 * (s : ℝ) ≤ (t0 : ℝ) := Nat.le_ceil _
    have hKt0 : s ≤ K * t0 := by
      have h1 : (s : ℝ) ≤ (K : ℝ) * (t0 : ℝ) := by
        have h32 : 32 / eps' ≤ (K : ℝ) := by
          have hKL : (K : ℝ) = 32 * (L : ℝ) := by dsimp only [K]; push_cast; ring
          have hmul : 32 * (1 / eps') ≤ 32 * (L : ℝ) :=
            mul_le_mul_of_nonneg_left hL_ge (by norm_num)
          have heq32 : 32 / eps' = 32 * (1 / eps') := by ring
          linarith
        calc (s : ℝ) = (32 / eps') * (eps' / 32 * (s : ℝ)) := by field_simp [heps'.ne']
          _ ≤ (K : ℝ) * (t0 : ℝ) := mul_le_mul h32 ht0_ge (by positivity) (by positivity)
      exact_mod_cast h1
    have hpow_le : (8 : ℝ) ^ s * eps0 ^ t0 ≤ γ ^ s := by
      have h1 : eps0 ^ t0 ≤ ((γ / 8) ^ K) ^ t0 := pow_le_pow_left₀ heps0_pos.le heps0_K t0
      rw [← pow_mul] at h1
      have h2 : (γ / 8) ^ (K * t0) ≤ (γ / 8) ^ s :=
        pow_le_pow_of_le_one (by positivity) (by linarith) hKt0
      calc (8 : ℝ) ^ s * eps0 ^ t0
          ≤ (8 : ℝ) ^ s * (γ / 8) ^ s :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
        _ = (8 * (γ / 8)) ^ s := (mul_pow _ _ _).symm
        _ = γ ^ s := by ring
    exact hfix.trans (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _))
  let sMin : ℕ := Nat.ceil (eps' * (q : ℝ))
  have hcov_q : G.badLowerDenseSubsets eps' alpha p X Y q ⊆
      (Icc sMin q).biUnion fun s ↦
        (BadS s).biUnion fun S ↦
          ((X \ S).powersetCard (q - s)).image fun R ↦ S ∪ R := by
    intro X' hX'
    obtain ⟨hX'X, hX'c, hnot⟩ := mem_badLowerDenseSubsets_iff.mp hX'
    rw [isLowerDensePair_iff] at hnot
    push Not at hnot
    obtain ⟨S, hSX', Y', hY'Y, hSc_ge, hY'c_ge, hdens⟩ := hnot
    rw [hX'c] at hSc_ge
    have hs_le : #S ≤ q := hX'c ▸ card_le_card hSX'
    have hs_ge : sMin ≤ #S := Nat.ceil_le.mpr hSc_ge
    have hSpos : (0 : ℝ) < (#S : ℝ) := by
      have : 0 < eps' * (q : ℝ) := mul_pos heps' ((div_pos hC0_pos hp0).trans_le hqC)
      linarith
    have hY'pos : (0 : ℝ) < (#Y' : ℝ) :=
      (mul_pos heps' (Nat.cast_pos.mpr hYne.card_pos)).trans_le hY'c_ge
    have hedge : (#(G.interedges S Y') : ℝ) < (alpha - eps') * p * (#S : ℝ) * (#Y' : ℝ) := by
      rw [edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul,
        Rat.cast_natCast, Rat.cast_natCast, div_lt_iff₀ (mul_pos hSpos hY'pos)] at hdens
      linarith
    have hSbad : S ∈ BadS #S := mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨hSX'.trans hX'X, rfl⟩, Y', hY'Y, hY'c_ge, hedge⟩
    refine mem_biUnion.mpr ⟨#S, mem_Icc.mpr ⟨hs_ge, hs_le⟩,
      mem_biUnion.mpr ⟨S, hSbad, mem_image.mpr ⟨X' \ S, mem_powersetCard.mpr ⟨?_, ?_⟩,
        union_sdiff_of_subset hSX'⟩⟩⟩
    · exact sdiff_subset_sdiff hX'X Subset.rfl
    · rw [card_sdiff_of_subset hSX', hX'c]
  have hsum_nat : #(G.badLowerDenseSubsets eps' alpha p X Y q) ≤
      ∑ s ∈ Icc sMin q, #(BadS s) * (#X - s).choose (q - s) := by
    calc #(G.badLowerDenseSubsets eps' alpha p X Y q)
        ≤ ∑ s ∈ Icc sMin q, #((BadS s).biUnion fun S ↦
            ((X \ S).powersetCard (q - s)).image fun R ↦ S ∪ R) :=
          (card_le_card hcov_q).trans card_biUnion_le
      _ ≤ ∑ s ∈ Icc sMin q, ∑ S ∈ BadS s,
            #(((X \ S).powersetCard (q - s)).image fun R ↦ S ∪ R) :=
          sum_le_sum fun _ _ ↦ card_biUnion_le
      _ ≤ ∑ s ∈ Icc sMin q, ∑ _S ∈ BadS s, (#X - s).choose (q - s) :=
          sum_le_sum fun s _ ↦ sum_le_sum fun S hS ↦ by
            have hSX : S ⊆ X := (mem_powersetCard.mp (mem_filter.mp hS).1).1
            have hSc : #S = s := (mem_powersetCard.mp (mem_filter.mp hS).1).2
            calc _ ≤ #((X \ S).powersetCard (q - s)) := card_image_le
              _ = (#X - s).choose (q - s) := by
                  rw [card_powersetCard, card_sdiff_of_subset hSX, hSc]
      _ = ∑ s ∈ Icc sMin q, #(BadS s) * (#X - s).choose (q - s) :=
          sum_congr rfl fun _ _ ↦ by rw [sum_const, smul_eq_mul]
  have hsum_real : (#(G.badLowerDenseSubsets eps' alpha p X Y q) : ℝ) ≤
      ∑ s ∈ Icc sMin q, (#(BadS s) : ℝ) * ((#X - s).choose (q - s) : ℝ) := by
    exact_mod_cast hsum_nat
  calc (#(G.badLowerDenseSubsets eps' alpha p X Y q) : ℝ)
      ≤ ∑ s ∈ Icc sMin q, (#(BadS s) : ℝ) * ((#X - s).choose (q - s) : ℝ) := hsum_real
    _ ≤ ∑ s ∈ Icc sMin q, (γ ^ s * ((#X).choose s : ℝ)) * ((#X - s).choose (q - s) : ℝ) :=
        sum_le_sum fun s hs ↦ by
          rcases mem_Icc.mp hs with ⟨hs1, hs2⟩
          have hs_ge : eps' * (q : ℝ) ≤ (s : ℝ) :=
            (Nat.le_ceil (eps' * (q : ℝ))).trans (Nat.cast_le.mpr hs1)
          exact mul_le_mul_of_nonneg_right (hBadS_bound s hs_ge hs2) (Nat.cast_nonneg _)
    _ = ∑ s ∈ Icc sMin q, γ ^ s * (q.choose s : ℝ) * ((#X).choose q : ℝ) :=
        sum_congr rfl fun s hs ↦ by
          have hs2 : s ≤ q := (mem_Icc.mp hs).2
          have hcm : ((#X).choose q : ℝ) * (q.choose s : ℝ) =
              ((#X).choose s : ℝ) * ((#X - s).choose (q - s) : ℝ) := by
            exact_mod_cast Nat.choose_mul (n := #X) hs2
          rw [mul_assoc, ← hcm]; ring
    _ ≤ ∑ s ∈ Icc sMin q, (beta / 2) ^ q * (q.choose s : ℝ) * ((#X).choose q : ℝ) :=
        sum_le_sum fun s hs ↦ by
          rcases mem_Icc.mp hs with ⟨hs1, _⟩
          have hs_ge : eps' * (q : ℝ) ≤ (s : ℝ) :=
            (Nat.le_ceil (eps' * (q : ℝ))).trans (Nat.cast_le.mpr hs1)
          have hqLs : q ≤ L * s := by
            have h1 : (q : ℝ) ≤ (L : ℝ) * (s : ℝ) := by
              calc (q : ℝ) = (1 / eps') * (eps' * (q : ℝ)) := by field_simp [heps'.ne']
                _ ≤ (L : ℝ) * (s : ℝ) := mul_le_mul hL_ge hs_ge (by positivity) (by positivity)
            exact_mod_cast h1
          have hγs : γ ^ s ≤ (beta / 2) ^ q := by
            dsimp only [γ]; rw [← pow_mul]
            exact pow_le_pow_of_le_one (by positivity) (by linarith) hqLs
          gcongr
    _ ≤ ∑ s ∈ range (q + 1), (beta / 2) ^ q * (q.choose s : ℝ) * ((#X).choose q : ℝ) :=
        sum_le_sum_of_subset_of_nonneg
          (fun s hs ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hs).2))
          (fun _ _ _ ↦ by positivity)
    _ = (beta / 2) ^ q * ((#X).choose q : ℝ) * (∑ s ∈ range (q + 1), (q.choose s : ℝ)) := by
        rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ by ring
    _ = (beta / 2) ^ q * ((#X).choose q : ℝ) * (2 : ℝ) ^ q := by
        congr 1; exact_mod_cast Nat.sum_range_choose q
    _ = beta ^ q * ((#X).choose q : ℝ) := by
        have h2 : (beta / 2) ^ q * (2 : ℝ) ^ q = beta ^ q := by rw [← mul_pow]; ring
        rw [mul_right_comm, h2]

/-- **Gerke–Kohayakawa–Rödl–Steger (2007) two-sided sparse lower-regularity inheritance**: for
every `0 < α ≤ 1`, `0 < ε'`, and `0 < β`, there exist `0 < ε₀` and `0 < C₀` such that for every
simple graph `G`, disjoint vertex subsets `X, Y`, density scale `0 < p ≤ 1`, and subset sizes
`q₁, q₂` satisfying `C₀ / p ≤ q₁ ≤ |X|` and `C₀ / p ≤ q₂ ≤ |Y|`, if `(X, Y)` is
`(ε₀, α, p)`-lower-dense in `G`, then at most `(β ^ q₁ + β ^ q₂) * |X|.choose q₁ * |Y|.choose q₂`
subpairs `(X', Y') ∈ X.powersetCard q₁ ×ˢ Y.powersetCard q₂` fail `(ε', α, p)`-lower-density
(derived by two successive applications of `gerke_kohayakawa_rodl_steger_oneSided`; Gerke,
Kohayakawa, Rödl, and Steger, *J. Combin. Theory Ser. B* **97**(1) (2007), 34–56). -/
theorem gerke_kohayakawa_rodl_steger_twoSided.{u}
    {α ε' β : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hε' : 0 < ε') (hβ : 0 < β) :
    ∃ ε₀ : ℝ, ∃ C₀ : ℝ, 0 < ε₀ ∧ 0 < C₀ ∧
      ∀ {V : Type u} (G : SimpleGraph V) [DecidableRel G.Adj]
        (X Y : Finset V) {p : ℝ} (q₁ q₂ : ℕ),
        Disjoint X Y → 0 < p → p ≤ 1 →
        C₀ / p ≤ (q₁ : ℝ) → q₁ ≤ #X →
        C₀ / p ≤ (q₂ : ℝ) → q₂ ≤ #Y →
        G.IsLowerDensePair ε₀ α p X Y →
        (#(G.badLowerDensePairs ε' α p X Y q₁ q₂) : ℝ) ≤
          (β ^ q₁ + β ^ q₂) * ((#X).choose q₁ : ℝ) * ((#Y).choose q₂ : ℝ) := by
  obtain ⟨ε₁, C₁, hε₁, hC₁, hone₂⟩ :=
    gerke_kohayakawa_rodl_steger_oneSided.{u} hα₀ hα₁ hε' hβ
  obtain ⟨ε₀, C₀', hε₀, hC₀', hone₁⟩ :=
    gerke_kohayakawa_rodl_steger_oneSided.{u} hα₀ hα₁ hε₁ hβ
  let C₀ : ℝ := max C₀' C₁
  refine ⟨ε₀, C₀, hε₀, lt_of_lt_of_le hC₀' (le_max_left _ _),
    fun {V} G _ X Y {p} q₁ q₂ hd hp₀ hp₁ hq₁ hq₁X hq₂ hq₂Y hlow ↦ ?_⟩
  classical
  let Bad₁ := G.badLowerDenseSubsets ε₁ α p X Y q₁
  let Good₁ := X.powersetCard q₁ \ Bad₁
  let Rest := Good₁.biUnion fun X' ↦ ({X'} : Finset (Finset V)) ×ˢ
    G.badLowerDenseSubsets ε' α p Y X' q₂
  have hcov : G.badLowerDensePairs ε' α p X Y q₁ q₂ ⊆
      (Bad₁ ×ˢ Y.powersetCard q₂) ∪ Rest := fun ⟨X', Y'⟩ hP ↦ by
    obtain ⟨hX'X, hX'c, hY'Y, hY'c, hnot⟩ := mem_badLowerDensePairs_iff.mp hP
    by_cases hX'B : X' ∈ Bad₁
    · exact mem_union.mpr (Or.inl (mem_product.mpr ⟨hX'B, mem_powersetCard.mpr ⟨hY'Y, hY'c⟩⟩))
    · refine mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨X',
        mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hX'X, hX'c⟩, hX'B⟩,
        mem_product.mpr ⟨mem_singleton_self X', mem_badLowerDenseSubsets_iff.mpr
          ⟨hY'Y, hY'c, fun hYX ↦ hnot hYX.symm⟩⟩⟩))
  have hC₀'_p : C₀' / p ≤ C₀ / p := div_le_div_of_nonneg_right (le_max_left _ _) hp₀.le
  have hC₁_p : C₁ / p ≤ C₀ / p := div_le_div_of_nonneg_right (le_max_right _ _) hp₀.le
  have hBad₁_le : (#Bad₁ : ℝ) ≤ β ^ q₁ * ((#X).choose q₁ : ℝ) :=
    hone₁ G X Y q₁ hd hp₀ hp₁ (hC₀'_p.trans hq₁) hq₁X
      ((hC₀'_p.trans hq₂).trans (Nat.cast_le.mpr hq₂Y)) hlow
  have hRest_le : (#Rest : ℝ) ≤ ((#X).choose q₁ : ℝ) * (β ^ q₂ * ((#Y).choose q₂ : ℝ)) := by
    have hbi : (#Rest : ℝ) ≤ ∑ X' ∈ Good₁, (#(G.badLowerDenseSubsets ε' α p Y X' q₂) : ℝ) := by
      have hnat : #Rest ≤ ∑ X' ∈ Good₁,
          #(({X'} : Finset (Finset V)) ×ˢ G.badLowerDenseSubsets ε' α p Y X' q₂) := card_biUnion_le
      simpa using (Nat.cast_le (α := ℝ).mpr hnat)
    have hterm : ∀ X' ∈ Good₁,
        (#(G.badLowerDenseSubsets ε' α p Y X' q₂) : ℝ) ≤ β ^ q₂ * ((#Y).choose q₂ : ℝ) := by
      intro X' hX'G
      obtain ⟨hX'P, hX'nB⟩ := mem_sdiff.mp hX'G
      obtain ⟨hX'X, hX'c⟩ := mem_powersetCard.mp hX'P
      have hgood : G.IsLowerDensePair ε₁ α p X' Y := by
        by_contra hn; exact hX'nB (mem_badLowerDenseSubsets_iff.mpr ⟨hX'X, hX'c, hn⟩)
      exact hone₂ G Y X' q₂ (hd.mono_left hX'X).symm hp₀ hp₁ (hC₁_p.trans hq₂) hq₂Y
        (hX'c ▸ (hC₁_p.trans hq₁)) hgood.symm
    have hGood_le : (#Good₁ : ℝ) ≤ ((#X).choose q₁ : ℝ) := by
      simpa using (Nat.cast_le (α := ℝ).mpr (card_le_card (sdiff_subset (s := X.powersetCard q₁))))
    calc (#Rest : ℝ) ≤ ∑ X' ∈ Good₁, (#(G.badLowerDenseSubsets ε' α p Y X' q₂) : ℝ) := hbi
      _ ≤ ∑ _X' ∈ Good₁, (β ^ q₂ * ((#Y).choose q₂ : ℝ)) := sum_le_sum hterm
      _ = (#Good₁ : ℝ) * (β ^ q₂ * ((#Y).choose q₂ : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((#X).choose q₁ : ℝ) * (β ^ q₂ * ((#Y).choose q₂ : ℝ)) :=
          mul_le_mul_of_nonneg_right hGood_le (by positivity)
  have hunion : (#(G.badLowerDensePairs ε' α p X Y q₁ q₂) : ℝ) ≤
      (#(Bad₁ ×ˢ Y.powersetCard q₂) : ℝ) + (#Rest : ℝ) := by
    exact_mod_cast (card_le_card hcov).trans (card_union_le _ _)
  have hprod₁ : (#(Bad₁ ×ˢ Y.powersetCard q₂) : ℝ) ≤
      (β ^ q₁ * ((#X).choose q₁ : ℝ)) * ((#Y).choose q₂ : ℝ) := by
    rw [card_product, card_powersetCard, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hBad₁_le (Nat.cast_nonneg _)
  linarith

private lemma pow_le_self_of_le_one {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) {q : ℕ} (hq : 1 ≤ q) :
    a ^ q ≤ a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq
  calc a ^ (m + 1) = a ^ m * a := pow_succ _ _
    _ ≤ 1 * a := mul_le_mul_of_nonneg_right (pow_le_one₀ ha₀ ha₁) ha₀
    _ = a := one_mul _

/-- Equal-cardinality specialization of two-sided GKRS sparse lower-regularity inheritance: at
`q₁ = q₂ = q`, at most `β ^ q * |X|.choose q * |Y|.choose q` subpairs fail
`(ε', α, p)`-lower-density. -/
theorem gerke_kohayakawa_rodl_steger_equal_card.{u}
    {α ε' β : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hε' : 0 < ε') (hβ : 0 < β) :
    ∃ ε₀ : ℝ, ∃ C₀ : ℝ, 0 < ε₀ ∧ 0 < C₀ ∧
      ∀ {V : Type u} (G : SimpleGraph V) [DecidableRel G.Adj]
        (X Y : Finset V) {p : ℝ} (q : ℕ),
        Disjoint X Y → 0 < p → p ≤ 1 →
        C₀ / p ≤ (q : ℝ) → q ≤ #X → q ≤ #Y →
        G.IsLowerDensePair ε₀ α p X Y →
        (#(G.badLowerDensePairs ε' α p X Y q q) : ℝ) ≤
          β ^ q * ((#X).choose q : ℝ) * ((#Y).choose q : ℝ) := by
  obtain ⟨ε₀, C₀, hε₀, hC₀, htwo⟩ :=
    gerke_kohayakawa_rodl_steger_twoSided.{u} hα₀ hα₁ hε' (half_pos hβ)
  refine ⟨ε₀, C₀, hε₀, hC₀, fun {V} G _ X Y {p} q hd hp₀ hp₁ hq hqX hqY hlow ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.cast_pos.mp ((div_pos hC₀ hp₀).trans_le hq))
  have hpow_le : (β / 2) ^ (m + 1) + (β / 2) ^ (m + 1) ≤ β ^ (m + 1) := by
    calc (β / 2) ^ (m + 1) + (β / 2) ^ (m + 1) = β * (β / 2) ^ m := by ring
      _ ≤ β * β ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) m) hβ.le
      _ = β ^ (m + 1) := by ring
  refine (htwo G X Y (m + 1) (m + 1) hd hp₀ hp₁ hq hqX hq hqY hlow).trans ?_
  have hprod : 0 ≤ ((#X).choose (m + 1) : ℝ) * ((#Y).choose (m + 1) : ℝ) := by positivity
  nlinarith

/-- One-sided GKRS existence corollary: every `(ε₀, α, p)`-lower-dense pair `(X, Y)` with
`C₀ / p ≤ q ≤ |X|` and `C₀ / p ≤ |Y|` contains a subset `X' ⊆ X` of exact cardinality `q` such
that `(X', Y)` is `(ε', α, p)`-lower-dense. -/
theorem exists_isLowerDensePair_powersetCard_left.{u}
    {α ε' : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hε' : 0 < ε') :
    ∃ ε₀ : ℝ, ∃ C₀ : ℝ, 0 < ε₀ ∧ 0 < C₀ ∧
      ∀ {V : Type u} (G : SimpleGraph V) [DecidableRel G.Adj]
        (X Y : Finset V) {p : ℝ} (q : ℕ),
        Disjoint X Y → 0 < p → p ≤ 1 →
        C₀ / p ≤ (q : ℝ) → q ≤ #X → C₀ / p ≤ (#Y : ℝ) →
        G.IsLowerDensePair ε₀ α p X Y →
        ∃ X' ⊆ X, #X' = q ∧ G.IsLowerDensePair ε' α p X' Y := by
  obtain ⟨ε₀, C₀, hε₀, hC₀, hone⟩ :=
    gerke_kohayakawa_rodl_steger_oneSided.{u} hα₀ hα₁ hε' (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨ε₀, C₀, hε₀, hC₀, fun {V} G _ X Y {p} q hd hp₀ hp₁ hq hqX hY hlow ↦ ?_⟩
  classical
  have hpow_le := pow_le_self_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    (Nat.cast_pos.mp ((div_pos hC₀ hp₀).trans_le hq))
  have hchoose_pos : (0 : ℝ) < ((#X).choose q : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hqX)
  have hbad_lt_real :
      (#(G.badLowerDenseSubsets ε' α p X Y q) : ℝ) < (#(X.powersetCard q) : ℝ) := by
    rw [card_powersetCard]
    linarith [hone G X Y q hd hp₀ hp₁ hq hqX hY hlow,
      mul_le_mul_of_nonneg_right hpow_le hchoose_pos.le]
  have hbad_lt : #(G.badLowerDenseSubsets ε' α p X Y q) < #(X.powersetCard q) :=
    Nat.cast_lt.mp hbad_lt_real
  have hsub : G.badLowerDenseSubsets ε' α p X Y q ⊆ X.powersetCard q := fun X' hX' ↦ by
    obtain ⟨h1, h2, _⟩ := mem_badLowerDenseSubsets_iff.mp hX'
    exact mem_powersetCard.mpr ⟨h1, h2⟩
  obtain ⟨X', hX'_mem, hX'_not⟩ := exists_mem_notMem_of_card_lt_card hbad_lt
  obtain ⟨hX'_sub, hX'_card⟩ := mem_powersetCard.mp hX'_mem
  refine ⟨X', hX'_sub, hX'_card, ?_⟩
  by_contra hbad
  exact hX'_not (mem_badLowerDenseSubsets_iff.mpr ⟨hX'_sub, hX'_card, hbad⟩)

/-- Two-sided GKRS existence corollary: every `(ε₀, α, p)`-lower-dense pair `(X, Y)` with
`C₀ / p ≤ q₁ ≤ |X|` and `C₀ / p ≤ q₂ ≤ |Y|` contains a subpair `(X', Y')` of exact cardinalities
`|X'| = q₁` and `|Y'| = q₂` that is `(ε', α, p)`-lower-dense. -/
theorem exists_isLowerDensePair_powersetCard.{u}
    {α ε' : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hε' : 0 < ε') :
    ∃ ε₀ : ℝ, ∃ C₀ : ℝ, 0 < ε₀ ∧ 0 < C₀ ∧
      ∀ {V : Type u} (G : SimpleGraph V) [DecidableRel G.Adj]
        (X Y : Finset V) {p : ℝ} (q₁ q₂ : ℕ),
        Disjoint X Y → 0 < p → p ≤ 1 →
        C₀ / p ≤ (q₁ : ℝ) → q₁ ≤ #X →
        C₀ / p ≤ (q₂ : ℝ) → q₂ ≤ #Y →
        G.IsLowerDensePair ε₀ α p X Y →
        ∃ X' ⊆ X, ∃ Y' ⊆ Y, #X' = q₁ ∧ #Y' = q₂ ∧ G.IsLowerDensePair ε' α p X' Y' := by
  obtain ⟨ε₀, C₀, hε₀, hC₀, htwo⟩ :=
    gerke_kohayakawa_rodl_steger_twoSided.{u} hα₀ hα₁ hε' (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨ε₀, C₀, hε₀, hC₀, fun {V} G _ X Y {p} q₁ q₂ hd hp₀ hp₁ hq₁ hq₁X hq₂ hq₂Y hlow ↦ ?_⟩
  classical
  have hpow₁ := pow_le_self_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    (Nat.cast_pos.mp ((div_pos hC₀ hp₀).trans_le hq₁))
  have hpow₂ := pow_le_self_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    (Nat.cast_pos.mp ((div_pos hC₀ hp₀).trans_le hq₂))
  have hchoose_pos : (0 : ℝ) < ((#X).choose q₁ : ℝ) * ((#Y).choose q₂ : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hq₁X)) (Nat.cast_pos.mpr (Nat.choose_pos hq₂Y))
  let total := X.powersetCard q₁ ×ˢ Y.powersetCard q₂
  have hbad_lt_real :
      (#(G.badLowerDensePairs ε' α p X Y q₁ q₂) : ℝ) < (#total : ℝ) := by
    have hcard_tot : (#total : ℝ) = ((#X).choose q₁ : ℝ) * ((#Y).choose q₂ : ℝ) := by simp [total]
    rw [hcard_tot]
    nlinarith [htwo G X Y q₁ q₂ hd hp₀ hp₁ hq₁ hq₁X hq₂ hq₂Y hlow]
  have hbad_lt : #(G.badLowerDensePairs ε' α p X Y q₁ q₂) < #total := Nat.cast_lt.mp hbad_lt_real
  obtain ⟨⟨X', Y'⟩, hP_mem, hP_not⟩ := exists_mem_notMem_of_card_lt_card hbad_lt
  rcases mem_product.mp hP_mem with ⟨hX'_mem, hY'_mem⟩
  obtain ⟨hX'_sub, hX'_card⟩ := mem_powersetCard.mp hX'_mem
  obtain ⟨hY'_sub, hY'_card⟩ := mem_powersetCard.mp hY'_mem
  refine ⟨X', hX'_sub, Y', hY'_sub, hX'_card, hY'_card, ?_⟩
  by_contra hbad
  exact hP_not (mem_badLowerDensePairs_iff.mpr ⟨hX'_sub, hX'_card, hY'_sub, hY'_card, hbad⟩)

end GkrsInheritance

end SimpleGraph
