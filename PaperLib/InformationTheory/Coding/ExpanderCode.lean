module

public import PaperLib.Combinatorics.HereditaryGraph.BipartitePart
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.InformationTheory.Hamming
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Tactic.FinCases

/-!
# Code Expansion, Codeword Clustering, and Bipartite Unique-Neighbor Expanders

This module develops parity-check code expansion (`Matrix.IsCodeExpanding`), codeword weight
clustering (`Matrix.IsCodeClustering`), and bipartite vertex and unique-neighbor expanders on the
canonical `BipartiteGraph` carrier (`BipartiteGraph.IsVertexExpander`,
`BipartiteGraph.IsUniqueNeighborExpander`). It proves the Guruswami–Rudra–Sudan double-counting
reduction from bipartite vertex expansion to unique-neighbor expansion, the implication from
unique-neighbor expansion to parity-check code expansion of the binary biadjacency matrix, and
positive and sharpness witnesses on the triangle vertex-edge incidence graph.

## Main declarations

- **Code expansion and clustering (`Matrix`)**:
  `Matrix.IsCodeExpanding`, `Matrix.isCodeExpanding_def`, `Matrix.isCodeExpanding_iff`,
  `Matrix.IsCodeExpanding.pos_delta`, `Matrix.IsCodeExpanding.pos_gamma`,
  `Matrix.IsCodeExpanding.bound`, `Matrix.IsCodeExpanding.mono`,
  `Matrix.IsCodeExpanding.hammingNorm_gt_of_mem_checkedBy`,
  `Matrix.IsCodeClustering`, `Matrix.isCodeClustering_def`, `Matrix.isCodeClustering_iff`,
  `Matrix.IsCodeExpanding.isCodeClustering`.
- **Bipartite neighborhoods, regularity, and expansion (`BipartiteGraph`)**:
  `BipartiteGraph.rightNeighbors`, `BipartiteGraph.mem_rightNeighbors_iff`,
  `BipartiteGraph.uniqueNeighbors`, `BipartiteGraph.mem_uniqueNeighbors_iff`,
  `BipartiteGraph.uniqueNeighbors_subset_rightNeighbors`,
  `BipartiteGraph.IsLeftRegular`, `BipartiteGraph.isLeftRegular_def`,
  `BipartiteGraph.isLeftRegular_iff`,
  `BipartiteGraph.IsRightRegular`, `BipartiteGraph.isRightRegular_def`,
  `BipartiteGraph.isRightRegular_iff`,
  `BipartiteGraph.IsVertexExpander`, `BipartiteGraph.isVertexExpander_def`,
  `BipartiteGraph.isVertexExpander_iff`, `BipartiteGraph.IsVertexExpander.pos_delta`,
  `BipartiteGraph.IsVertexExpander.pos_gamma`, `BipartiteGraph.IsVertexExpander.bound`,
  `BipartiteGraph.IsVertexExpander.mono`,
  `BipartiteGraph.IsUniqueNeighborExpander`, `BipartiteGraph.isUniqueNeighborExpander_def`,
  `BipartiteGraph.isUniqueNeighborExpander_iff`,
  `BipartiteGraph.IsUniqueNeighborExpander.pos_delta`,
  `BipartiteGraph.IsUniqueNeighborExpander.pos_gamma`,
  `BipartiteGraph.IsUniqueNeighborExpander.bound`,
  `BipartiteGraph.IsUniqueNeighborExpander.mono`,
  `BipartiteGraph.IsVertexExpander.isUniqueNeighborExpander`,
  `BipartiteGraph.biadjMatrix`, `BipartiteGraph.biadjMatrix_apply`,
  `BipartiteGraph.IsUniqueNeighborExpander.isCodeExpanding_biadjMatrix`.
- **Witnesses (`BipartiteGraph`)**:
  `BipartiteGraph.triangleIncidence`, `BipartiteGraph.isLeftRegular_triangleIncidence`,
  `BipartiteGraph.isRightRegular_triangleIncidence`,
  `BipartiteGraph.isUniqueNeighborExpander_triangleIncidence`,
  `BipartiteGraph.isCodeExpanding_biadjMatrix_triangleIncidence`,
  `BipartiteGraph.not_isUniqueNeighborExpander_triangleIncidence_one`.

## References

* Benedikt Placke, Grace M. Sommers, Nikolas P. Breuckmann, Tibor Rakovszky, Vedika Khemani,
  *Expansion creates spin-glass order in finite-connectivity models: a rigorous and intuitive
  approach from the theory of LDPC codes*, arXiv:2507.13342 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Finset Function
open scoped Matrix

/-! ### 1. Code Expansion and Codeword Clustering -/

namespace Matrix

section CodeExpansion

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A binary parity-check matrix `H : Matrix m n (ZMod 2)` is `(δ, γ)`-code-expanding if
`0 < δ`, `0 < γ`, and every binary word `x` of Hamming weight at most `δ * |n|` has syndrome
weight `hammingNorm (H *ᵥ x) ≥ γ * hammingNorm x`. -/
def IsCodeExpanding (H : Matrix m n (ZMod 2)) (δ γ : ℝ) : Prop :=
  0 < δ ∧ 0 < γ ∧
    ∀ x : n → ZMod 2, (hammingNorm x : ℝ) ≤ δ * (Fintype.card n : ℝ) →
      γ * (hammingNorm x : ℝ) ≤ (hammingNorm (H *ᵥ x) : ℝ)

/-- Definitional equality for `Matrix.IsCodeExpanding`. -/
theorem isCodeExpanding_def (H : Matrix m n (ZMod 2)) (δ γ : ℝ) :
    H.IsCodeExpanding δ γ =
      (0 < δ ∧ 0 < γ ∧
        ∀ x : n → ZMod 2, (hammingNorm x : ℝ) ≤ δ * (Fintype.card n : ℝ) →
          γ * (hammingNorm x : ℝ) ≤ (hammingNorm (H *ᵥ x) : ℝ)) :=
  rfl

/-- Characterization of `Matrix.IsCodeExpanding`. -/
@[grind =]
theorem isCodeExpanding_iff (H : Matrix m n (ZMod 2)) (δ γ : ℝ) :
    H.IsCodeExpanding δ γ ↔
      0 < δ ∧ 0 < γ ∧
        ∀ x : n → ZMod 2, (hammingNorm x : ℝ) ≤ δ * (Fintype.card n : ℝ) →
          γ * (hammingNorm x : ℝ) ≤ (hammingNorm (H *ᵥ x) : ℝ) :=
  Iff.rfl

/-- Positivity of the relative weight threshold `δ` in `Matrix.IsCodeExpanding`. -/
theorem IsCodeExpanding.pos_delta {H : Matrix m n (ZMod 2)} {δ γ : ℝ}
    (h : H.IsCodeExpanding δ γ) : 0 < δ :=
  h.1

/-- Positivity of the syndrome expansion factor `γ` in `Matrix.IsCodeExpanding`. -/
theorem IsCodeExpanding.pos_gamma {H : Matrix m n (ZMod 2)} {δ γ : ℝ}
    (h : H.IsCodeExpanding δ γ) : 0 < γ :=
  h.2.1

/-- Syndrome weight lower bound for low-weight words under `Matrix.IsCodeExpanding`. -/
theorem IsCodeExpanding.bound {H : Matrix m n (ZMod 2)} {δ γ : ℝ}
    (h : H.IsCodeExpanding δ γ) {x : n → ZMod 2}
    (hx : (hammingNorm x : ℝ) ≤ δ * (Fintype.card n : ℝ)) :
    γ * (hammingNorm x : ℝ) ≤ (hammingNorm (H *ᵥ x) : ℝ) :=
  h.2.2 x hx

/-- Monotonicity of `Matrix.IsCodeExpanding`: shrinking `δ > 0` and shrinking `γ > 0` preserves
code expansion. -/
theorem IsCodeExpanding.mono {H : Matrix m n (ZMod 2)} {δ δ' γ γ' : ℝ}
    (h : H.IsCodeExpanding δ γ) (hδ : 0 < δ') (hδle : δ' ≤ δ)
    (hγ : 0 < γ') (hγle : γ' ≤ γ) :
    H.IsCodeExpanding δ' γ' := by
  refine ⟨hδ, hγ, fun x hx ↦ ?_⟩
  have hn : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  have hx' : (hammingNorm x : ℝ) ≤ δ * (Fintype.card n : ℝ) :=
    hx.trans (mul_le_mul_of_nonneg_right hδle hn)
  have hw : (0 : ℝ) ≤ hammingNorm x := Nat.cast_nonneg _
  exact (mul_le_mul_of_nonneg_right hγle hw).trans (h.bound hx')

/-- Every nonzero codeword checked by a `(δ, γ)`-code-expanding matrix has Hamming weight
strictly greater than `δ * |n|`. -/
theorem IsCodeExpanding.hammingNorm_gt_of_mem_checkedBy {H : Matrix m n (ZMod 2)} {δ γ : ℝ}
    (h : H.IsCodeExpanding δ γ) {x : n → ZMod 2} (hx : x ∈ H.checkedBy) (hx0 : x ≠ 0) :
    δ * (Fintype.card n : ℝ) < (hammingNorm x : ℝ) := by
  by_contra hle
  push Not at hle
  have hbd := h.bound hle
  have hsyn : H *ᵥ x = 0 := Matrix.mem_checkedBy_iff.mp hx
  rw [hsyn, hammingNorm_zero, Nat.cast_zero] at hbd
  have hw_pos : (0 : ℝ) < hammingNorm x := Nat.cast_pos.mpr (hammingNorm_pos_iff.mpr hx0)
  linarith [mul_pos h.pos_gamma hw_pos]

/-- A binary parity-check matrix `H : Matrix m n (ZMod 2)` is `(ε, μ, ν)`-clustering if every
word `x` with syndrome weight at most `ε * |n|` has Hamming weight either at most `μ * |n|` or
at least `ν * |n|`. -/
def IsCodeClustering (H : Matrix m n (ZMod 2)) (ε μ ν : ℝ) : Prop :=
  ∀ x : n → ZMod 2, (hammingNorm (H *ᵥ x) : ℝ) ≤ ε * (Fintype.card n : ℝ) →
    (hammingNorm x : ℝ) ≤ μ * (Fintype.card n : ℝ) ∨
      ν * (Fintype.card n : ℝ) ≤ (hammingNorm x : ℝ)

/-- Definitional equality for `Matrix.IsCodeClustering`. -/
theorem isCodeClustering_def (H : Matrix m n (ZMod 2)) (ε μ ν : ℝ) :
    H.IsCodeClustering ε μ ν =
      (∀ x : n → ZMod 2, (hammingNorm (H *ᵥ x) : ℝ) ≤ ε * (Fintype.card n : ℝ) →
        (hammingNorm x : ℝ) ≤ μ * (Fintype.card n : ℝ) ∨
          ν * (Fintype.card n : ℝ) ≤ (hammingNorm x : ℝ)) :=
  rfl

/-- Characterization of `Matrix.IsCodeClustering`. -/
@[grind =]
theorem isCodeClustering_iff (H : Matrix m n (ZMod 2)) (ε μ ν : ℝ) :
    H.IsCodeClustering ε μ ν ↔
      ∀ x : n → ZMod 2, (hammingNorm (H *ᵥ x) : ℝ) ≤ ε * (Fintype.card n : ℝ) →
        (hammingNorm x : ℝ) ≤ μ * (Fintype.card n : ℝ) ∨
          ν * (Fintype.card n : ℝ) ≤ (hammingNorm x : ℝ) :=
  Iff.rfl

/-- Code expansion implies codeword weight clustering: if `H` is `(δ, γ)`-code-expanding, then for
every `ε : ℝ`, every word of syndrome weight at most `ε * |n|` has Hamming weight at most
`(ε / γ) * |n|` or at least `δ * |n|`. -/
theorem IsCodeExpanding.isCodeClustering {H : Matrix m n (ZMod 2)} {δ γ : ℝ}
    (h : H.IsCodeExpanding δ γ) (ε : ℝ) :
    H.IsCodeClustering ε (ε / γ) δ := by
  intro x hx
  by_cases hhigh : δ * (Fintype.card n : ℝ) ≤ (hammingNorm x : ℝ)
  · exact Or.inr hhigh
  · push Not at hhigh
    refine Or.inl ?_
    have hbd : γ * (hammingNorm x : ℝ) ≤ ε * (Fintype.card n : ℝ) :=
      (h.bound hhigh.le).trans hx
    rw [div_mul_eq_mul_div, le_div_iff₀' h.pos_gamma]
    exact hbd

end CodeExpansion

end Matrix

/-! ### 2. Bipartite Vertex and Unique-Neighbor Expanders -/

namespace BipartiteGraph

section Expansion

variable {L R : Type*}

/-- The `Finset` of right vertices `r : R` adjacent to at least one left vertex in `S`. -/
noncomputable def rightNeighbors [Fintype R] (G : BipartiteGraph L R) (S : Finset L) :
    Finset R := by
  classical
  exact Finset.univ.filter fun r : R ↦ ∃ l ∈ S, G.Adj l r

/-- Membership in `G.rightNeighbors S` means having at least one neighbor in `S`. -/
@[simp, grind =]
theorem mem_rightNeighbors_iff [Fintype R] (G : BipartiteGraph L R) (S : Finset L) (r : R) :
    r ∈ G.rightNeighbors S ↔ ∃ l ∈ S, G.Adj l r := by
  classical
  simp [rightNeighbors]

/-- The `Finset` of right vertices `r : R` that have a unique neighbor in `S : Finset L`. -/
noncomputable def uniqueNeighbors [Fintype R] (G : BipartiteGraph L R) (S : Finset L) :
    Finset R := by
  classical
  exact Finset.univ.filter fun r : R ↦ #(S.filter fun l : L ↦ G.Adj l r) = 1

/-- Membership in `G.uniqueNeighbors S` means having a unique neighbor in `S`. -/
@[simp, grind =]
theorem mem_uniqueNeighbors_iff [Fintype R] (G : BipartiteGraph L R) (S : Finset L) (r : R) :
    r ∈ G.uniqueNeighbors S ↔ ∃! l ∈ S, G.Adj l r := by
  classical
  simp only [uniqueNeighbors, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.card_eq_one, Finset.singleton_iff_unique_mem]

/-- Every unique neighbor of `S` is a right neighbor of `S`. -/
theorem uniqueNeighbors_subset_rightNeighbors [Fintype R] (G : BipartiteGraph L R) (S : Finset L) :
    G.uniqueNeighbors S ⊆ G.rightNeighbors S := by
  intro r hr
  rw [mem_rightNeighbors_iff]
  obtain ⟨l, hl, _⟩ := (G.mem_uniqueNeighbors_iff S r).mp hr
  exact ⟨l, hl⟩

/-- A bipartite graph `G` is `d`-left-regular if every left vertex has exactly `d` right
neighbors. -/
def IsLeftRegular [Fintype R] (G : BipartiteGraph L R) (d : ℕ) : Prop := by
  classical
  exact ∀ l : L, #(Finset.univ.filter fun r : R ↦ G.Adj l r) = d

/-- Definitional equality for `BipartiteGraph.IsLeftRegular`. -/
theorem isLeftRegular_def [Fintype R] (G : BipartiteGraph L R) [∀ l r, Decidable (G.Adj l r)]
    (d : ℕ) :
    G.IsLeftRegular d = ∀ l : L, #(Finset.univ.filter fun r : R ↦ G.Adj l r) = d := by
  classical
  simp only [IsLeftRegular]
  congr! 2 with l
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- Characterization of `BipartiteGraph.IsLeftRegular`. -/
@[grind =]
theorem isLeftRegular_iff [Fintype R] (G : BipartiteGraph L R) [∀ l r, Decidable (G.Adj l r)]
    (d : ℕ) :
    G.IsLeftRegular d ↔ ∀ l : L, #(Finset.univ.filter fun r : R ↦ G.Adj l r) = d := by
  rw [isLeftRegular_def]

/-- A bipartite graph `G` is `d`-right-regular if every right vertex has exactly `d` left
neighbors. -/
def IsRightRegular [Fintype L] (G : BipartiteGraph L R) (d : ℕ) : Prop := by
  classical
  exact ∀ r : R, #(Finset.univ.filter fun l : L ↦ G.Adj l r) = d

/-- Definitional equality for `BipartiteGraph.IsRightRegular`. -/
theorem isRightRegular_def [Fintype L] (G : BipartiteGraph L R) [∀ l r, Decidable (G.Adj l r)]
    (d : ℕ) :
    G.IsRightRegular d = ∀ r : R, #(Finset.univ.filter fun l : L ↦ G.Adj l r) = d := by
  classical
  simp only [IsRightRegular]
  congr! 2 with r
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- Characterization of `BipartiteGraph.IsRightRegular`. -/
@[grind =]
theorem isRightRegular_iff [Fintype L] (G : BipartiteGraph L R) [∀ l r, Decidable (G.Adj l r)]
    (d : ℕ) :
    G.IsRightRegular d ↔ ∀ r : R, #(Finset.univ.filter fun l : L ↦ G.Adj l r) = d := by
  rw [isRightRegular_def]

/-- A bipartite graph `G` is a `(δ, γ)`-vertex expander if `0 < δ`, `0 < γ`, and every left
subset `S` of size at most `δ * |L|` has at least `γ * |S|` right neighbors in `R`. -/
def IsVertexExpander [Fintype L] [Fintype R] (G : BipartiteGraph L R) (δ γ : ℝ) : Prop :=
  0 < δ ∧ 0 < γ ∧
    ∀ S : Finset L, (#S : ℝ) ≤ δ * (Fintype.card L : ℝ) →
      γ * (#S : ℝ) ≤ (#(G.rightNeighbors S) : ℝ)

/-- Definitional equality for `BipartiteGraph.IsVertexExpander`. -/
theorem isVertexExpander_def [Fintype L] [Fintype R] (G : BipartiteGraph L R) (δ γ : ℝ) :
    G.IsVertexExpander δ γ =
      (0 < δ ∧ 0 < γ ∧
        ∀ S : Finset L, (#S : ℝ) ≤ δ * (Fintype.card L : ℝ) →
          γ * (#S : ℝ) ≤ (#(G.rightNeighbors S) : ℝ)) :=
  rfl

/-- Characterization of `BipartiteGraph.IsVertexExpander`. -/
@[grind =]
theorem isVertexExpander_iff [Fintype L] [Fintype R] (G : BipartiteGraph L R) (δ γ : ℝ) :
    G.IsVertexExpander δ γ ↔
      0 < δ ∧ 0 < γ ∧
        ∀ S : Finset L, (#S : ℝ) ≤ δ * (Fintype.card L : ℝ) →
          γ * (#S : ℝ) ≤ (#(G.rightNeighbors S) : ℝ) :=
  Iff.rfl

/-- Positivity of `δ` in `BipartiteGraph.IsVertexExpander`. -/
theorem IsVertexExpander.pos_delta [Fintype L] [Fintype R] {G : BipartiteGraph L R}
    {δ γ : ℝ} (h : G.IsVertexExpander δ γ) : 0 < δ :=
  h.1

/-- Positivity of `γ` in `BipartiteGraph.IsVertexExpander`. -/
theorem IsVertexExpander.pos_gamma [Fintype L] [Fintype R] {G : BipartiteGraph L R}
    {δ γ : ℝ} (h : G.IsVertexExpander δ γ) : 0 < γ :=
  h.2.1

/-- Vertex neighborhood lower bound for small left subsets. -/
theorem IsVertexExpander.bound [Fintype L] [Fintype R] {G : BipartiteGraph L R}
    {δ γ : ℝ} (h : G.IsVertexExpander δ γ) {S : Finset L}
    (hS : (#S : ℝ) ≤ δ * (Fintype.card L : ℝ)) :
    γ * (#S : ℝ) ≤ (#(G.rightNeighbors S) : ℝ) :=
  h.2.2 S hS

/-- Monotonicity of `BipartiteGraph.IsVertexExpander` in `δ` and `γ`. -/
theorem IsVertexExpander.mono [Fintype L] [Fintype R] {G : BipartiteGraph L R}
    {δ δ' γ γ' : ℝ} (h : G.IsVertexExpander δ γ) (hδ : 0 < δ') (hδle : δ' ≤ δ)
    (hγ : 0 < γ') (hγle : γ' ≤ γ) :
    G.IsVertexExpander δ' γ' := by
  refine ⟨hδ, hγ, fun S hS ↦ ?_⟩
  have hn : (0 : ℝ) ≤ Fintype.card L := Nat.cast_nonneg _
  have hS' : (#S : ℝ) ≤ δ * (Fintype.card L : ℝ) :=
    hS.trans (mul_le_mul_of_nonneg_right hδle hn)
  have hcard : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
  exact (mul_le_mul_of_nonneg_right hγle hcard).trans (h.bound hS')

/-- A bipartite graph `G` is a `(δ, γ)`-unique-neighbor expander if `0 < δ`, `0 < γ`, and
every left subset `S` of size at most `δ * |L|` has at least `γ * |S|` unique neighbors in `R`. -/
def IsUniqueNeighborExpander [Fintype L] [Fintype R] (G : BipartiteGraph L R)
    (δ γ : ℝ) : Prop :=
  0 < δ ∧ 0 < γ ∧
    ∀ S : Finset L, (#S : ℝ) ≤ δ * (Fintype.card L : ℝ) →
      γ * (#S : ℝ) ≤ (#(G.uniqueNeighbors S) : ℝ)

/-- Definitional equality for `BipartiteGraph.IsUniqueNeighborExpander`. -/
theorem isUniqueNeighborExpander_def [Fintype L] [Fintype R] (G : BipartiteGraph L R)
    (δ γ : ℝ) :
    G.IsUniqueNeighborExpander δ γ =
      (0 < δ ∧ 0 < γ ∧
        ∀ S : Finset L, (#S : ℝ) ≤ δ * (Fintype.card L : ℝ) →
          γ * (#S : ℝ) ≤ (#(G.uniqueNeighbors S) : ℝ)) :=
  rfl

/-- Characterization of `BipartiteGraph.IsUniqueNeighborExpander`. -/
@[grind =]
theorem isUniqueNeighborExpander_iff [Fintype L] [Fintype R] (G : BipartiteGraph L R)
    (δ γ : ℝ) :
    G.IsUniqueNeighborExpander δ γ ↔
      0 < δ ∧ 0 < γ ∧
        ∀ S : Finset L, (#S : ℝ) ≤ δ * (Fintype.card L : ℝ) →
          γ * (#S : ℝ) ≤ (#(G.uniqueNeighbors S) : ℝ) :=
  Iff.rfl

/-- Positivity of `δ` in `BipartiteGraph.IsUniqueNeighborExpander`. -/
theorem IsUniqueNeighborExpander.pos_delta [Fintype L] [Fintype R] {G : BipartiteGraph L R}
    {δ γ : ℝ} (h : G.IsUniqueNeighborExpander δ γ) : 0 < δ :=
  h.1

/-- Positivity of `γ` in `BipartiteGraph.IsUniqueNeighborExpander`. -/
theorem IsUniqueNeighborExpander.pos_gamma [Fintype L] [Fintype R] {G : BipartiteGraph L R}
    {δ γ : ℝ} (h : G.IsUniqueNeighborExpander δ γ) : 0 < γ :=
  h.2.1

/-- Unique-neighbor lower bound for small left subsets. -/
theorem IsUniqueNeighborExpander.bound [Fintype L] [Fintype R] {G : BipartiteGraph L R}
    {δ γ : ℝ} (h : G.IsUniqueNeighborExpander δ γ) {S : Finset L}
    (hS : (#S : ℝ) ≤ δ * (Fintype.card L : ℝ)) :
    γ * (#S : ℝ) ≤ (#(G.uniqueNeighbors S) : ℝ) :=
  h.2.2 S hS

/-- Monotonicity of `BipartiteGraph.IsUniqueNeighborExpander` in `δ` and `γ`. -/
theorem IsUniqueNeighborExpander.mono [Fintype L] [Fintype R] {G : BipartiteGraph L R}
    {δ δ' γ γ' : ℝ} (h : G.IsUniqueNeighborExpander δ γ) (hδ : 0 < δ') (hδle : δ' ≤ δ)
    (hγ : 0 < γ') (hγle : γ' ≤ γ) :
    G.IsUniqueNeighborExpander δ' γ' := by
  refine ⟨hδ, hγ, fun S hS ↦ ?_⟩
  have hn : (0 : ℝ) ≤ Fintype.card L := Nat.cast_nonneg _
  have hS' : (#S : ℝ) ≤ δ * (Fintype.card L : ℝ) :=
    hS.trans (mul_le_mul_of_nonneg_right hδle hn)
  have hcard : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
  exact (mul_le_mul_of_nonneg_right hγle hcard).trans (h.bound hS')

/-- **Vertex Expansion Implies Unique-Neighbor Expansion**: if an `ℓ`-left-regular bipartite graph
`G` is a `(δ, α * ℓ)`-vertex expander with `1 / 2 < α` and `0 < ℓ`, then `G` is a
`(δ, (2 * α - 1) * ℓ)`-unique-neighbor expander. -/
theorem IsVertexExpander.isUniqueNeighborExpander [Fintype L] [Fintype R] {G : BipartiteGraph L R}
    {ℓ : ℕ} {δ α : ℝ} (hreg : G.IsLeftRegular ℓ) (hℓ : 0 < ℓ) (hα : 1 / 2 < α)
    (hve : G.IsVertexExpander δ (α * (ℓ : ℝ))) :
    G.IsUniqueNeighborExpander δ ((2 * α - 1) * (ℓ : ℝ)) := by
  classical
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hγ_pos : 0 < (2 * α - 1) * (ℓ : ℝ) := mul_pos (by linarith) hℓ_pos
  refine ⟨hve.pos_delta, hγ_pos, fun S hS ↦ ?_⟩
  let degInS : R → ℕ := fun r ↦ #(S.filter fun l : L ↦ G.Adj l r)
  have hdouble : ∑ r ∈ G.rightNeighbors S, degInS r = ℓ * #S := by
    have hfull : ∑ r : R, degInS r = ∑ l ∈ S, #(Finset.univ.filter fun r : R ↦ G.Adj l r) := by
      simp_rw [degInS, Finset.card_filter]
      exact Finset.sum_comm
    have hzero : ∑ r ∈ Finset.univ \ G.rightNeighbors S, degInS r = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hnmem : r ∉ G.rightNeighbors S := (Finset.mem_sdiff.mp hr).2
      rw [G.mem_rightNeighbors_iff] at hnmem
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro l hl hadj
      exact hnmem ⟨l, hl, hadj⟩
    have hsplit : ∑ r ∈ G.rightNeighbors S, degInS r = ∑ r : R, degInS r := by
      have hsub := Finset.sum_sdiff (Finset.subset_univ (G.rightNeighbors S)) (f := degInS)
      omega
    rw [hsplit, hfull]
    have hreg' : ∀ l ∈ S, #(Finset.univ.filter fun r : R ↦ G.Adj l r) = ℓ :=
      fun l _ ↦ (G.isLeftRegular_iff ℓ).mp hreg l
    rw [Finset.sum_congr rfl hreg', Finset.sum_const, smul_eq_mul, mul_comm]
  have hsub_u : G.uniqueNeighbors S ⊆ G.rightNeighbors S :=
    G.uniqueNeighbors_subset_rightNeighbors S
  have hpart : ∑ r ∈ G.rightNeighbors S, degInS r =
      ∑ r ∈ G.uniqueNeighbors S, degInS r +
        ∑ r ∈ G.rightNeighbors S \ G.uniqueNeighbors S, degInS r := by
    rw [add_comm, Finset.sum_sdiff hsub_u]
  have hu_sum : ∑ r ∈ G.uniqueNeighbors S, degInS r = #(G.uniqueNeighbors S) := by
    have h1 : ∀ r ∈ G.uniqueNeighbors S, degInS r = 1 := fun r hr ↦ by
      simp only [uniqueNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact hr
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  have hmult_sum : 2 * #(G.rightNeighbors S \ G.uniqueNeighbors S) ≤
      ∑ r ∈ G.rightNeighbors S \ G.uniqueNeighbors S, degInS r := by
    calc 2 * #(G.rightNeighbors S \ G.uniqueNeighbors S)
        = ∑ _r ∈ G.rightNeighbors S \ G.uniqueNeighbors S, 2 := by simp [mul_comm]
      _ ≤ ∑ r ∈ G.rightNeighbors S \ G.uniqueNeighbors S, degInS r := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          obtain ⟨hrN, hrU⟩ := Finset.mem_sdiff.mp hr
          obtain ⟨l, hlS, hadj⟩ := (G.mem_rightNeighbors_iff S r).mp hrN
          have hpos : 0 < degInS r :=
            Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨hlS, hadj⟩⟩
          have hne1 : degInS r ≠ 1 := by
            intro h1
            exact hrU (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h1⟩)
          omega
  have hcard_sdiff : #(G.rightNeighbors S \ G.uniqueNeighbors S) =
      #(G.rightNeighbors S) - #(G.uniqueNeighbors S) := Finset.card_sdiff_of_subset hsub_u
  have hcard_le : #(G.uniqueNeighbors S) ≤ #(G.rightNeighbors S) := Finset.card_le_card hsub_u
  have hnat_ineq : 2 * #(G.rightNeighbors S) ≤ ℓ * #S + #(G.uniqueNeighbors S) := by omega
  have hreal_ineq : (2 : ℝ) * (#(G.rightNeighbors S) : ℝ) ≤
      (ℓ : ℝ) * (#S : ℝ) + (#(G.uniqueNeighbors S) : ℝ) := by exact_mod_cast hnat_ineq
  have hve_bd : α * (ℓ : ℝ) * (#S : ℝ) ≤ (#(G.rightNeighbors S) : ℝ) := hve.bound hS
  linarith

/-- The binary `R × L` biadjacency matrix of `G : BipartiteGraph L R`, whose `(r, l)` entry is `1`
if `G.Adj l r` and `0` otherwise. -/
noncomputable def biadjMatrix (G : BipartiteGraph L R) : Matrix R L (ZMod 2) := by
  classical
  exact Matrix.of fun r l ↦ if G.Adj l r then 1 else 0

/-- Entry evaluation of `BipartiteGraph.biadjMatrix`. -/
@[simp]
theorem biadjMatrix_apply (G : BipartiteGraph L R) [∀ l r, Decidable (G.Adj l r)]
    (r : R) (l : L) :
    G.biadjMatrix r l = if G.Adj l r then 1 else 0 := by
  classical
  simp only [biadjMatrix, Matrix.of_apply]
  split_ifs <;> rfl

/-- The biadjacency matrix of a `(δ, γ)`-unique-neighbor expander is `(δ, γ)`-code-expanding. -/
theorem IsUniqueNeighborExpander.isCodeExpanding_biadjMatrix [Fintype L] [Fintype R]
    {G : BipartiteGraph L R} {δ γ : ℝ} (h : G.IsUniqueNeighborExpander δ γ) :
    G.biadjMatrix.IsCodeExpanding δ γ := by
  classical
  refine ⟨h.pos_delta, h.pos_gamma, fun x hx ↦ ?_⟩
  let S : Finset L := Finset.univ.filter fun l : L ↦ x l ≠ 0
  have hS_card : #S = hammingNorm x := rfl
  have hS_le : (#S : ℝ) ≤ δ * (Fintype.card L : ℝ) := by
    rw [hS_card]
    exact hx
  have huniq : γ * (hammingNorm x : ℝ) ≤ (#(G.uniqueNeighbors S) : ℝ) := by
    rw [← hS_card]
    exact h.bound hS_le
  have hsub : G.uniqueNeighbors S ⊆ Finset.univ.filter fun r : R ↦ (G.biadjMatrix *ᵥ x) r ≠ 0 := by
    intro r hr
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ r, ?_⟩
    obtain ⟨l₀, hl₀, huniq_l₀⟩ := (G.mem_uniqueNeighbors_iff S r).mp hr
    have hl₀_mem : l₀ ∈ S := hl₀.1
    have hadj_l₀ : G.Adj l₀ r := hl₀.2
    have hx_l₀ : x l₀ = 1 := by
      have hne : x l₀ ≠ 0 := (Finset.mem_filter.mp hl₀_mem).2
      generalize x l₀ = b at hne ⊢
      fin_cases b
      · exact absurd rfl hne
      · rfl
    have hmul : (G.biadjMatrix *ᵥ x) r = 1 := by
      rw [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single l₀]
      · simp [hadj_l₀, hx_l₀]
      · intro l _ hl
        by_cases hlS : l ∈ S
        · have hnadj : ¬ G.Adj l r := fun hadj ↦ hl (huniq_l₀ l ⟨hlS, hadj⟩)
          simp [hnadj]
        · have hx0 : x l = 0 := by
            by_contra hne
            exact hlS (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hne⟩)
          simp [hx0]
      · intro hl₀_univ
        exact absurd (Finset.mem_univ l₀) hl₀_univ
    rw [hmul]
    decide
  have hcard_le : (#(G.uniqueNeighbors S) : ℝ) ≤ (hammingNorm (G.biadjMatrix *ᵥ x) : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact huniq.trans hcard_le

end Expansion

/-! ### 3. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Vertex-edge incidence bipartite graph of `K_3`, with left vertices `Fin 3` (edges) and right
vertices `Fin 3` (vertices), where edge `l` is incident to vertex `r` iff `l ≠ r`. -/
def triangleIncidence : BipartiteGraph (Fin 3) (Fin 3) :=
  BipartiteGraph.ofAdj fun l r ↦ l ≠ r

/-- `triangleIncidence` is `2`-left-regular. -/
theorem isLeftRegular_triangleIncidence : triangleIncidence.IsLeftRegular 2 := by
  refine (@isLeftRegular_iff _ _ _ triangleIncidence
    (fun l r ↦ inferInstanceAs (Decidable (l ≠ r))) 2).mpr fun l ↦ ?_
  have h : (Finset.univ.filter fun r : Fin 3 ↦ l ≠ r) = Finset.univ.erase l := by
    ext r
    simp [ne_comm]
  change #(Finset.univ.filter fun r : Fin 3 ↦ l ≠ r) = 2
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]

/-- `triangleIncidence` is `2`-right-regular. -/
theorem isRightRegular_triangleIncidence : triangleIncidence.IsRightRegular 2 := by
  refine (@isRightRegular_iff _ _ _ triangleIncidence
    (fun l r ↦ inferInstanceAs (Decidable (l ≠ r))) 2).mpr fun r ↦ ?_
  have h : (Finset.univ.filter fun l : Fin 3 ↦ l ≠ r) = Finset.univ.erase r := by
    ext l
    simp
  change #(Finset.univ.filter fun l : Fin 3 ↦ l ≠ r) = 2
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]

/-- Non-vacuity witness for `BipartiteGraph.IsUniqueNeighborExpander`: `triangleIncidence` is a
`(2 / 3, 1)`-unique-neighbor expander. -/
theorem isUniqueNeighborExpander_triangleIncidence :
    triangleIncidence.IsUniqueNeighborExpander (2 / 3) 1 := by
  refine ⟨by norm_num, by norm_num, fun S hS ↦ ?_⟩
  have hS_le : #S ≤ 2 := by
    have hreal : (#S : ℝ) ≤ 2 := by simpa using hS
    exact_mod_cast hreal
  rcases Nat.lt_or_eq_of_le hS_le with hlt | hcard2
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h0 | hcard1
    · have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h0)
      simp [hS0]
    · obtain ⟨l, rfl⟩ := Finset.card_eq_one.mp hcard1
      have huniv : triangleIncidence.uniqueNeighbors {l} = Finset.univ.erase l := by
        ext r
        rw [BipartiteGraph.mem_uniqueNeighbors_iff, Finset.mem_erase]
        simp only [triangleIncidence, BipartiteGraph.ofAdj_adj, Finset.mem_singleton,
          Finset.mem_univ, and_true]
        constructor
        · rintro ⟨x, ⟨rfl, hxr⟩, _⟩
          exact hxr.symm
        · intro hrl
          exact ⟨l, ⟨rfl, hrl.symm⟩, fun _ ⟨hx, _⟩ ↦ hx⟩
      rw [huniv, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
      norm_num
  · have hcompl : #(Finset.univ \ S) = 1 := by
      have hsub : S ⊆ Finset.univ := Finset.subset_univ S
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin, hcard2]
    obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hcompl
    have hS_eq : S = Finset.univ.erase m := by
      ext x
      rw [Finset.mem_erase]
      constructor
      · intro hxS
        refine ⟨fun hxm ↦ ?_, Finset.mem_univ x⟩
        have hm_sdiff : m ∈ Finset.univ \ S := hm ▸ Finset.mem_singleton_self m
        exact (Finset.mem_sdiff.mp hm_sdiff).2 (hxm ▸ hxS)
      · rintro ⟨hxm, _⟩
        by_contra hxS
        have hx_sdiff : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩
        rw [hm, Finset.mem_singleton] at hx_sdiff
        exact hxm hx_sdiff
    have huniv : triangleIncidence.uniqueNeighbors S = Finset.univ.erase m := by
      ext r
      rw [hS_eq, BipartiteGraph.mem_uniqueNeighbors_iff, Finset.mem_erase]
      simp only [triangleIncidence, BipartiteGraph.ofAdj_adj, Finset.mem_erase, Finset.mem_univ,
        and_true]
      fin_cases m <;> fin_cases r
      · simp only [ne_eq, not_true_eq_false, iff_false]
        rintro ⟨x, ⟨hx0, _⟩, huniq⟩
        have h1 : (1 : Fin 3) = x := huniq 1 ⟨by decide, by decide⟩
        have h2 : (2 : Fin 3) = x := huniq 2 ⟨by decide, by decide⟩
        exact absurd (h1.trans h2.symm) (by decide)
      · refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨2, ⟨by decide, by decide⟩, fun y hy ↦ ?_⟩⟩
        fin_cases y <;> simp_all
      · refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨1, ⟨by decide, by decide⟩, fun y hy ↦ ?_⟩⟩
        fin_cases y <;> simp_all
      · refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨2, ⟨by decide, by decide⟩, fun y hy ↦ ?_⟩⟩
        fin_cases y <;> simp_all
      · simp only [ne_eq, not_true_eq_false, iff_false]
        rintro ⟨x, ⟨hx1, _⟩, huniq⟩
        have h0 : (0 : Fin 3) = x := huniq 0 ⟨by decide, by decide⟩
        have h2 : (2 : Fin 3) = x := huniq 2 ⟨by decide, by decide⟩
        exact absurd (h0.trans h2.symm) (by decide)
      · refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨0, ⟨by decide, by decide⟩, fun y hy ↦ ?_⟩⟩
        fin_cases y <;> simp_all
      · refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨1, ⟨by decide, by decide⟩, fun y hy ↦ ?_⟩⟩
        fin_cases y <;> simp_all
      · refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨0, ⟨by decide, by decide⟩, fun y hy ↦ ?_⟩⟩
        fin_cases y <;> simp_all
      · simp only [ne_eq, not_true_eq_false, iff_false]
        rintro ⟨x, ⟨hx2, _⟩, huniq⟩
        have h0 : (0 : Fin 3) = x := huniq 0 ⟨by decide, by decide⟩
        have h1 : (1 : Fin 3) = x := huniq 1 ⟨by decide, by decide⟩
        exact absurd (h0.trans h1.symm) (by decide)
    rw [huniv, Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin,
      hcard2]
    norm_num

/-- Non-vacuity witness for `Matrix.IsCodeExpanding`: the biadjacency matrix of
`triangleIncidence` is `(2 / 3, 1)`-code-expanding. -/
theorem isCodeExpanding_biadjMatrix_triangleIncidence :
    triangleIncidence.biadjMatrix.IsCodeExpanding (2 / 3) 1 :=
  isUniqueNeighborExpander_triangleIncidence.isCodeExpanding_biadjMatrix

/-- Sharpness witness: `triangleIncidence` fails `(1, γ)`-unique-neighbor expansion for every
`γ : ℝ`, since `S = Finset.univ` has no unique neighbors. -/
theorem not_isUniqueNeighborExpander_triangleIncidence_one (γ : ℝ) :
    ¬ triangleIncidence.IsUniqueNeighborExpander 1 γ := by
  intro h
  have hbd := h.bound (S := Finset.univ) (by simp)
  have hempty : triangleIncidence.uniqueNeighbors Finset.univ = ∅ := by
    ext r
    simp only [mem_uniqueNeighbors_iff, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      triangleIncidence, BipartiteGraph.ofAdj_adj]
    fin_cases r
    · rintro ⟨x, _, huniq⟩
      have h1 : (1 : Fin 3) = x := huniq 1 (by decide)
      have h2 : (2 : Fin 3) = x := huniq 2 (by decide)
      exact absurd (h1.trans h2.symm) (by decide)
    · rintro ⟨x, _, huniq⟩
      have h0 : (0 : Fin 3) = x := huniq 0 (by decide)
      have h2 : (2 : Fin 3) = x := huniq 2 (by decide)
      exact absurd (h0.trans h2.symm) (by decide)
    · rintro ⟨x, _, huniq⟩
      have h0 : (0 : Fin 3) = x := huniq 0 (by decide)
      have h1 : (1 : Fin 3) = x := huniq 1 (by decide)
      exact absurd (h0.trans h1.symm) (by decide)
  rw [hempty, Finset.card_empty, Nat.cast_zero, Finset.card_univ, Fintype.card_fin] at hbd
  have hγ : 0 < γ := h.pos_gamma
  norm_num at hbd
  linarith

end Witnesses

end BipartiteGraph
