/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.ConjSkewGain.Defs
public import PaperLib.Combinatorics.SkewSpectrum.SkewAdjacency
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Hermitian Adjacency Matrices, Elementary Subgraphs, and Sachs Expansions

This module develops the finite spectral combinatorics of conjugate skew gain graphs `(G, φ)` on
a finite vertex type `V`:

1. **Hermitian adjacency matrices (`SimpleGraph.hermitianAdjMatrix`)**:
   the `V × V` complex matrix with entry `φ ⟨(u, v), h⟩` on adjacent pairs and `0` otherwise,
   which is Hermitian (`Matrix.IsHermitian`) whenever `G.IsConjSkewGain φ`, sends `conjSkewAbs`
   to the modulus matrix, intertwines `conjSkewSwitch` with unitary diagonal conjugation
   `D_ζ^* H(G, φ) D_ζ`, and is compatible with graph-isomorphism reindexing.
2. **Dicycles and elementary subgraphs (`SimpleGraph.IsConjSkewDicycle`,
   `SimpleGraph.ConjSkewElemSubgraph`)**:
   directed cycles of length at least `3`, undirected cycles `{c, c⁻¹}`, elementary (Sachs)
   subgraphs `U = (E_U, C_U)` covering `k` vertices, and order-`k` elementary routings
   `SimpleGraph.conjSkewElemRoutings`.
3. **Conjugate skew gain Sachs coefficient theorem**:
   for every conjugate skew gain `φ` on `G` and every `0 ≤ k ≤ Fintype.card V` (and trivially
   for `Fintype.card V < k`), the coefficient `a_k(G, φ) = [X^{n - k}] det(X I - H(G, φ))`
   (accessed via `Matrix.skewCharpolyCoeff`) equals
   `∑ U ∈ G.conjSkewElemSubgraphs k, (-1)^(|E_U| + c(U)) * 2^c(U) * ∏ e ∈ E_U, |φ(e)|^2 *
   ∏ C ∈ C_U, Re(φ(C))`, together with explicit specializations for `k = 0, 1, 2, 3` and
   concrete witnesses on `K₃`.

## Main declarations

* `SimpleGraph.hermitianAdjMatrix`, `SimpleGraph.hermitianAdjMatrix_def`,
  `SimpleGraph.hermitianAdjMatrix_apply_of_adj`,
  `SimpleGraph.hermitianAdjMatrix_apply_of_not_adj`, `SimpleGraph.diag_hermitianAdjMatrix`,
  `SimpleGraph.IsConjSkewGain.isHermitian_hermitianAdjMatrix`,
  `SimpleGraph.hermitianAdjMatrix_conjSkewAbs`, `SimpleGraph.hermitianAdjMatrix_conjSkewSwitch`,
  `SimpleGraph.Iso.reindex_hermitianAdjMatrix`:
  Hermitian adjacency matrices, switching unitary conjugation, and isomorphism reindexing.
* `SimpleGraph.IsConjSkewDicycle`, `SimpleGraph.isConjSkewDicycle_def`,
  `SimpleGraph.isConjSkewDicycle_iff`, `SimpleGraph.IsConjSkewDicycle.inv`,
  `SimpleGraph.IsConjSkewDicycle.inv_ne_self`, `SimpleGraph.dicycleGain`,
  `SimpleGraph.IsConjSkewGain.dicycleGain_inv`, `SimpleGraph.cycleGainRe`,
  `SimpleGraph.edgeGainNormSq`, `SimpleGraph.ConjSkewElemSubgraph`,
  `SimpleGraph.IsConjSkewElemSubgraph`, `SimpleGraph.toConjSkewElemSubgraph`,
  `SimpleGraph.conjSkewElemRoutings`, `SimpleGraph.conjSkewElemSubgraphs`,
  `SimpleGraph.mem_conjSkewElemSubgraphs_iff`:
  dicycles, gains on edges and cycles, elementary subgraphs, and routings.
* `SimpleGraph.IsConjSkewGain.skewCharpolyCoeff_hermitianAdjMatrix`,
  `SimpleGraph.IsConjSkewGain.skewCharpolyCoeff_hermitianAdjMatrix_zero`,
  `SimpleGraph.IsConjSkewGain.skewCharpolyCoeff_hermitianAdjMatrix_one`,
  `SimpleGraph.IsConjSkewGain.skewCharpolyCoeff_hermitianAdjMatrix_two`,
  `SimpleGraph.IsConjSkewGain.skewCharpolyCoeff_hermitianAdjMatrix_three`:
  the conjugate skew gain Sachs coefficient theorem and low-degree evaluations.

## References

* Shahul Hameed K, Ramakrishnan K O, Biju K, *Distance Matrices for Conjugate Skew Gain Graphs*,
  arXiv:2307.05718 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix
open scoped Finset

namespace SimpleGraph

/-! ### Hermitian Adjacency Matrices -/

section HermitianAdjMatrix

variable {V W : Type*}

/-- The Hermitian adjacency matrix `H(G, φ) : Matrix V V ℂ` associated with a dart function
`φ : G.Dart → ℂ`, assigning `φ ⟨(u, v), h⟩` whenever `G.Adj u v` and `0` otherwise. -/
noncomputable def hermitianAdjMatrix (G : SimpleGraph V) (φ : G.Dart → ℂ) : Matrix V V ℂ := by
  classical
  exact Matrix.of fun u v ↦ if h : G.Adj u v then φ ⟨(u, v), h⟩ else 0

/-- Definitional unfolding of `SimpleGraph.hermitianAdjMatrix`. -/
theorem hermitianAdjMatrix_def (G : SimpleGraph V) (φ : G.Dart → ℂ) :
    G.hermitianAdjMatrix φ =
      @Matrix.of V V ℂ (fun u v ↦ @dite ℂ (G.Adj u v) (Classical.propDecidable _)
        (fun h ↦ φ ⟨(u, v), h⟩) (fun _ ↦ 0)) :=
  rfl

/-- Evaluation of `SimpleGraph.hermitianAdjMatrix` on an adjacent pair of vertices. -/
@[simp]
theorem hermitianAdjMatrix_apply_of_adj (G : SimpleGraph V) (φ : G.Dart → ℂ)
    {u v : V} (h : G.Adj u v) :
    G.hermitianAdjMatrix φ u v = φ ⟨(u, v), h⟩ := by
  classical
  simp [hermitianAdjMatrix, h]

/-- Evaluation of `SimpleGraph.hermitianAdjMatrix` on a non-adjacent pair of vertices. -/
@[simp]
theorem hermitianAdjMatrix_apply_of_not_adj (G : SimpleGraph V) (φ : G.Dart → ℂ)
    {u v : V} (h : ¬ G.Adj u v) :
    G.hermitianAdjMatrix φ u v = 0 := by
  classical
  simp [hermitianAdjMatrix, h]

/-- Diagonal entries of `SimpleGraph.hermitianAdjMatrix` vanish by looplessness. -/
theorem diag_hermitianAdjMatrix (G : SimpleGraph V) (φ : G.Dart → ℂ) (u : V) :
    G.hermitianAdjMatrix φ u u = 0 :=
  G.hermitianAdjMatrix_apply_of_not_adj φ (G.loopless.irrefl u)

/-- The Hermitian adjacency matrix of a conjugate skew gain is Hermitian (`Hᴴ = H`). -/
theorem IsConjSkewGain.isHermitian_hermitianAdjMatrix {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) : (G.hermitianAdjMatrix φ).IsHermitian := by
  ext u v
  rw [Matrix.conjTranspose_apply]
  by_cases huv : G.Adj u v
  · have hvu : G.Adj v u := huv.symm
    rw [G.hermitianAdjMatrix_apply_of_adj φ hvu, G.hermitianAdjMatrix_apply_of_adj φ huv]
    have hsymm : (⟨(v, u), hvu⟩ : G.Dart) = (⟨(u, v), huv⟩ : G.Dart).symm := rfl
    rw [hsymm, hφ.map_symm ⟨(u, v), huv⟩, star_star]
  · have hvu : ¬ G.Adj v u := fun h ↦ huv h.symm
    rw [G.hermitianAdjMatrix_apply_of_not_adj φ hvu,
      G.hermitianAdjMatrix_apply_of_not_adj φ huv, star_zero]

/-- On the trivial gain `conjSkewOne`, `hermitianAdjMatrix` agrees with the complex adjacency
matrix `G.adjMatrix ℂ`. -/
theorem hermitianAdjMatrix_conjSkewOne (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.hermitianAdjMatrix G.conjSkewOne = G.adjMatrix ℂ := by
  ext u v
  by_cases h : G.Adj u v <;> simp [h]

/-- Entrywise norm of `hermitianAdjMatrix G φ` equals `hermitianAdjMatrix G (conjSkewAbs φ)`. -/
theorem hermitianAdjMatrix_conjSkewAbs (G : SimpleGraph V) (φ : G.Dart → ℂ) (u v : V) :
    G.hermitianAdjMatrix (conjSkewAbs φ) u v = (‖G.hermitianAdjMatrix φ u v‖ : ℂ) := by
  by_cases h : G.Adj u v
  · simp [h]
  · simp [h]

/-- Switching `φ` by `ζ : V → Circle` conjugates `H(G, φ)` by the unitary diagonal matrix
`D_ζ = diagonal (fun v ↦ (ζ v : ℂ))`:
`H(G, conjSkewSwitch φ ζ) = D_ζᴴ * H(G, φ) * D_ζ`. -/
theorem hermitianAdjMatrix_conjSkewSwitch [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (φ : G.Dart → ℂ) (ζ : V → Circle) :
    G.hermitianAdjMatrix (conjSkewSwitch φ ζ) =
      (diagonal fun v ↦ (ζ v : ℂ))ᴴ * G.hermitianAdjMatrix φ *
        diagonal fun v ↦ (ζ v : ℂ) := by
  ext u v
  rw [Matrix.mul_assoc, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : G.Adj u v
  · simp [h, mul_assoc]
  · simp [h]

/-- A unitary diagonal matrix `diagonal (fun v ↦ (ζ v : ℂ))` for `ζ : V → Circle` satisfies
`Dᴴ * D = 1`. -/
theorem conjTranspose_diagonal_circle_mul [Fintype V] [DecidableEq V] (ζ : V → Circle) :
    (diagonal fun v ↦ (ζ v : ℂ))ᴴ * (diagonal fun v ↦ (ζ v : ℂ)) = 1 := by
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext v
  simp [Complex.conj_mul']

/-- A unitary diagonal matrix `diagonal (fun v ↦ (ζ v : ℂ))` for `ζ : V → Circle` satisfies
`D * Dᴴ = 1`. -/
theorem diagonal_circle_mul_conjTranspose [Fintype V] [DecidableEq V] (ζ : V → Circle) :
    (diagonal fun v ↦ (ζ v : ℂ)) * (diagonal fun v ↦ (ζ v : ℂ))ᴴ = 1 := by
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext v
  simp [Complex.mul_conj']

/-- Switching a conjugate skew gain preserves the characteristic polynomial of its Hermitian
adjacency matrix. -/
theorem charpoly_hermitianAdjMatrix_conjSkewSwitch [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (φ : G.Dart → ℂ) (ζ : V → Circle) :
    (G.hermitianAdjMatrix (conjSkewSwitch φ ζ)).charpoly = (G.hermitianAdjMatrix φ).charpoly := by
  rw [hermitianAdjMatrix_conjSkewSwitch]
  let D : Matrix V V ℂ := diagonal fun v ↦ (ζ v : ℂ)
  calc
    (Dᴴ * G.hermitianAdjMatrix φ * D).charpoly
      = (D * (Dᴴ * G.hermitianAdjMatrix φ)).charpoly := Matrix.charpoly_mul_comm _ _
    _ = ((D * Dᴴ) * G.hermitianAdjMatrix φ).charpoly := by rw [Matrix.mul_assoc]
    _ = (G.hermitianAdjMatrix φ).charpoly := by
          rw [diagonal_circle_mul_conjTranspose ζ, one_mul]

/-- Pulling back a dart function along a graph isomorphism `e : G ≃g H` reindexes its Hermitian
adjacency matrix. -/
theorem Iso.reindex_hermitianAdjMatrix {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (φ : H.Dart → ℂ) :
    Matrix.reindex e.toEquiv e.toEquiv (G.hermitianAdjMatrix (conjSkewPullback e.toHom φ)) =
      H.hermitianAdjMatrix φ := by
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  by_cases huv : H.Adj u v
  · have h' : G.Adj (e.toEquiv.symm u) (e.toEquiv.symm v) := e.symm.map_rel_iff.mpr huv
    change G.hermitianAdjMatrix (conjSkewPullback e.toHom φ)
      (e.toEquiv.symm u) (e.toEquiv.symm v) = H.hermitianAdjMatrix φ u v
    rw [hermitianAdjMatrix_apply_of_adj G (conjSkewPullback e.toHom φ) h',
      hermitianAdjMatrix_apply_of_adj H φ huv, conjSkewPullback_apply]
    have hfst : e.toHom (e.toEquiv.symm u) = u := e.toEquiv.apply_symm_apply u
    have hsnd : e.toHom (e.toEquiv.symm v) = v := e.toEquiv.apply_symm_apply v
    congr 1
    ext <;> simp [hfst, hsnd]
  · have h' : ¬ G.Adj (e.toEquiv.symm u) (e.toEquiv.symm v) :=
      fun h ↦ huv (e.symm.map_rel_iff.mp h)
    change G.hermitianAdjMatrix (conjSkewPullback e.toHom φ)
      (e.toEquiv.symm u) (e.toEquiv.symm v) = H.hermitianAdjMatrix φ u v
    rw [hermitianAdjMatrix_apply_of_not_adj G (conjSkewPullback e.toHom φ) h',
      hermitianAdjMatrix_apply_of_not_adj H φ huv]

end HermitianAdjMatrix

/-! ### Dicycles, Gains, Elementary Subgraphs, and Routings -/

section ElemSubgraphs

section Dicycles

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A permutation `c : Equiv.Perm V` is a *dicycle* of `G` if it is a single cycle of length at
least `3` whose directed arcs `(u, c u)` all lie in `G`. -/
def IsConjSkewDicycle (G : SimpleGraph V) (c : Equiv.Perm V) : Prop :=
  c.IsCycle ∧ 3 ≤ #c.supportFinset ∧ ∀ u ∈ c.supportFinset, G.Adj u (c u)

/-- Definitional unfolding of `SimpleGraph.IsConjSkewDicycle`. -/
theorem isConjSkewDicycle_def (G : SimpleGraph V) (c : Equiv.Perm V) :
    G.IsConjSkewDicycle c = (c.IsCycle ∧ 3 ≤ #c.supportFinset ∧
        ∀ u ∈ c.supportFinset, G.Adj u (c u)) :=
  rfl

/-- Characterization of `SimpleGraph.IsConjSkewDicycle`. -/
@[simp, grind =]
theorem isConjSkewDicycle_iff {G : SimpleGraph V} {c : Equiv.Perm V} :
    G.IsConjSkewDicycle c ↔
        c.IsCycle ∧ 3 ≤ #c.supportFinset ∧ ∀ u ∈ c.supportFinset, G.Adj u (c u) :=
  Iff.rfl

namespace IsConjSkewDicycle

variable {G : SimpleGraph V} {c : Equiv.Perm V}

/-- A dicycle is a cycle permutation. -/
theorem isCycle (hc : G.IsConjSkewDicycle c) : c.IsCycle := hc.1

/-- A dicycle has support of cardinality at least `3`. -/
theorem three_le_card_support (hc : G.IsConjSkewDicycle c) : 3 ≤ #c.supportFinset := hc.2.1

/-- Every vertex in the support of a dicycle is adjacent to its image under `c`. -/
theorem adj_apply (hc : G.IsConjSkewDicycle c) {u : V} (hu : u ∈ c.supportFinset) : G.Adj u (c u) :=
  hc.2.2 u hu

/-- Reversing a dicycle yields a dicycle of `G`. -/
theorem inv (hc : G.IsConjSkewDicycle c) : G.IsConjSkewDicycle c⁻¹ :=
  ⟨hc.isCycle.inv, by simpa using hc.three_le_card_support, fun u hu ↦ by
    have hcu : c⁻¹ u ∈ c.supportFinset := by
      rw [← Equiv.Perm.supportFinset_inv]
      exact Equiv.Perm.apply_mem_supportFinset.mpr hu
    have hadj := hc.adj_apply hcu
    rw [show c (c⁻¹ u) = u by simp] at hadj
    exact hadj.symm⟩

/-- A dicycle is distinct from its inverse (as its length is at least `3`). -/
theorem inv_ne_self (hc : G.IsConjSkewDicycle c) : c⁻¹ ≠ c := fun h ↦ by
  have hle : #c.supportFinset ≤ 2 := hc.isCycle.orderOf ▸ Nat.le_of_dvd (by decide)
    (orderOf_dvd_of_pow_eq_one (by rw [sq]; nth_rw 1 [← h]; exact inv_mul_cancel c))
  linarith [hc.three_le_card_support]

/-- No vertex in the support of a dicycle satisfies `c (c u) = u`. -/
theorem apply_apply_ne_self (hc : G.IsConjSkewDicycle c) {u : V} (hu : u ∈ c.supportFinset) :
    c (c u) ≠ u :=
  fun h ↦ by
    have hle : #c.supportFinset ≤ 2 := hc.isCycle.orderOf ▸ Nat.le_of_dvd (by decide)
      (orderOf_dvd_of_pow_eq_one <|
        (hc.isCycle.pow_eq_one_iff' (Equiv.Perm.mem_supportFinset_iff.mp hu)).mpr
          (by simpa only [sq, Equiv.Perm.coe_mul, Function.comp_apply] using h))
    linarith [hc.three_le_card_support]

end IsConjSkewDicycle

/-- The vertex support of an unordered pair of permutations `s(c₁, c₂)`. For an undirected cycle
pair `s(c, c⁻¹)`, this equals `c.support`. -/
def conjSkewElemCycleSupport (C : Sym2 (Equiv.Perm V)) : Finset V :=
  C.lift ⟨fun c₁ c₂ ↦ c₁.supportFinset ∪ c₂.supportFinset, fun _ _ ↦ Finset.union_comm _ _⟩

/-- Definitional unfolding of `SimpleGraph.conjSkewElemCycleSupport`. -/
theorem conjSkewElemCycleSupport_def (C : Sym2 (Equiv.Perm V)) :
    conjSkewElemCycleSupport C =
      C.lift ⟨fun c₁ c₂ ↦ c₁.supportFinset ∪ c₂.supportFinset, fun _ _ ↦ Finset.union_comm _ _⟩ :=
  rfl

/-- Evaluation of `SimpleGraph.conjSkewElemCycleSupport` on `s(c₁, c₂)`. -/
@[simp]
theorem conjSkewElemCycleSupport_mk (c₁ c₂ : Equiv.Perm V) :
    conjSkewElemCycleSupport s(c₁, c₂) = c₁.supportFinset ∪ c₂.supportFinset :=
  rfl

/-- On an undirected cycle pair `s(c, c⁻¹)`, `conjSkewElemCycleSupport` equals `c.support`. -/
theorem conjSkewElemCycleSupport_pair_inv (c : Equiv.Perm V) :
    conjSkewElemCycleSupport s(c, c⁻¹) = c.supportFinset := by
  simp [Equiv.Perm.supportFinset_inv]

end Dicycles

/-- An *elementary subgraph* (or *Sachs subgraph*) of a graph on vertex set `V`, represented by a
finset of isolated undirected edges and a finset of undirected cycles `s(c, c⁻¹)`. -/
@[ext]
structure ConjSkewElemSubgraph (V : Type*) where
  /-- The isolated undirected edges (`K₂` components). -/
  edges : Finset (Sym2 V)
  /-- The undirected cycles (`s(c, c⁻¹)` components of length at least `3`). -/
  cycles : Finset (Sym2 (Equiv.Perm V))

/-- The number of cycle components `c(U)` of an elementary subgraph `U`. -/
def ConjSkewElemSubgraph.cycleCount {V : Type*} (U : ConjSkewElemSubgraph V) : ℕ := #U.cycles

/-- Definitional unfolding of `SimpleGraph.ConjSkewElemSubgraph.cycleCount`. -/
theorem ConjSkewElemSubgraph.cycleCount_def {V : Type*} (U : ConjSkewElemSubgraph V) :
    U.cycleCount = #U.cycles :=
  rfl

section ElemSubgraphOps

variable {V : Type*}

/-- Decidable equality on `ConjSkewElemSubgraph V`. -/
noncomputable instance instDecidableEqConjSkewElemSubgraph [DecidableEq V] :
    DecidableEq (ConjSkewElemSubgraph V) :=
  fun U₁ U₂ ↦ by
    classical
    exact decidable_of_iff (U₁.edges = U₂.edges ∧ U₁.cycles = U₂.cycles)
      ⟨fun ⟨h1, h2⟩ ↦ ConjSkewElemSubgraph.ext h1 h2, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩

/-- Predicate characterizing when `U : ConjSkewElemSubgraph V` is a `k`-vertex elementary
(Sachs) subgraph
of `G`. -/
def IsConjSkewElemSubgraph [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (U : ConjSkewElemSubgraph V) : Prop :=
  (∀ e ∈ U.edges, e ∈ G.edgeSet) ∧
    (∀ C ∈ U.cycles, ∃ c, G.IsConjSkewDicycle c ∧ C = s(c, c⁻¹)) ∧
    (∀ ⦃e₁⦄, e₁ ∈ U.edges → ∀ ⦃e₂⦄, e₂ ∈ U.edges → e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset) ∧
    (∀ ⦃C₁⦄, C₁ ∈ U.cycles → ∀ ⦃C₂⦄, C₂ ∈ U.cycles → C₁ ≠ C₂ →
      Disjoint (conjSkewElemCycleSupport C₁) (conjSkewElemCycleSupport C₂)) ∧
    (∀ ⦃e⦄, e ∈ U.edges → ∀ ⦃C⦄, C ∈ U.cycles → Disjoint e.toFinset (conjSkewElemCycleSupport C)) ∧
    #(U.edges.biUnion Sym2.toFinset ∪ U.cycles.biUnion conjSkewElemCycleSupport) = k

/-- Definitional unfolding of `SimpleGraph.IsConjSkewElemSubgraph`. -/
theorem isConjSkewElemSubgraph_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (U : ConjSkewElemSubgraph V) :
    G.IsConjSkewElemSubgraph k U =
      ((∀ e ∈ U.edges, e ∈ G.edgeSet) ∧
        (∀ C ∈ U.cycles, ∃ c, G.IsConjSkewDicycle c ∧ C = s(c, c⁻¹)) ∧
        (∀ ⦃e₁⦄, e₁ ∈ U.edges → ∀ ⦃e₂⦄, e₂ ∈ U.edges → e₁ ≠ e₂ →
          Disjoint e₁.toFinset e₂.toFinset) ∧
        (∀ ⦃C₁⦄, C₁ ∈ U.cycles → ∀ ⦃C₂⦄, C₂ ∈ U.cycles → C₁ ≠ C₂ →
          Disjoint (conjSkewElemCycleSupport C₁) (conjSkewElemCycleSupport C₂)) ∧
        (∀ ⦃e⦄, e ∈ U.edges → ∀ ⦃C⦄, C ∈ U.cycles →
          Disjoint e.toFinset (conjSkewElemCycleSupport C)) ∧
        #(U.edges.biUnion Sym2.toFinset ∪ U.cycles.biUnion conjSkewElemCycleSupport) = k) :=
  rfl

/-- Characterization of `SimpleGraph.IsConjSkewElemSubgraph`. -/
theorem isConjSkewElemSubgraph_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {U : ConjSkewElemSubgraph V} :
    G.IsConjSkewElemSubgraph k U ↔
      (∀ e ∈ U.edges, e ∈ G.edgeSet) ∧
        (∀ C ∈ U.cycles, ∃ c, G.IsConjSkewDicycle c ∧ C = s(c, c⁻¹)) ∧
        (∀ ⦃e₁⦄, e₁ ∈ U.edges → ∀ ⦃e₂⦄, e₂ ∈ U.edges → e₁ ≠ e₂ →
          Disjoint e₁.toFinset e₂.toFinset) ∧
        (∀ ⦃C₁⦄, C₁ ∈ U.cycles → ∀ ⦃C₂⦄, C₂ ∈ U.cycles → C₁ ≠ C₂ →
          Disjoint (conjSkewElemCycleSupport C₁) (conjSkewElemCycleSupport C₂)) ∧
        (∀ ⦃e⦄, e ∈ U.edges → ∀ ⦃C⦄, C ∈ U.cycles →
          Disjoint e.toFinset (conjSkewElemCycleSupport C)) ∧
        #(U.edges.biUnion Sym2.toFinset ∪ U.cycles.biUnion conjSkewElemCycleSupport) = k :=
  Iff.rfl

/-- Extract the underlying elementary subgraph of a permutation `σ`, sending its `2`-cycles to
undirected edges and its cycles of length `≥ 3` to undirected cycle pairs `s(c, c⁻¹)`. -/
def toConjSkewElemSubgraph [Fintype V] [DecidableEq V] (σ : Equiv.Perm V) :
    ConjSkewElemSubgraph V where
  edges := (σ.cycleFactorsFinset.filter (fun c ↦ #c.supportFinset = 2)).biUnion
    (fun c ↦ c.supportFinset.image (fun u ↦ s(u, c u)))
  cycles := (σ.cycleFactorsFinset.filter (fun c ↦ 3 ≤ #c.supportFinset)).image (fun c ↦ s(c, c⁻¹))

/-- Definitional unfolding of `SimpleGraph.toConjSkewElemSubgraph`. -/
theorem toConjSkewElemSubgraph_def [Fintype V] [DecidableEq V] (σ : Equiv.Perm V) :
    toConjSkewElemSubgraph σ =
      ⟨(σ.cycleFactorsFinset.filter (fun c ↦ #c.supportFinset = 2)).biUnion
        (fun c ↦ c.supportFinset.image (fun u ↦ s(u, c u))),
       (σ.cycleFactorsFinset.filter (fun c ↦ 3 ≤ #c.supportFinset)).image (fun c ↦ s(c, c⁻¹))⟩ :=
  rfl

/-- The finite set of order-`k` *elementary routings* of `G`: permutations `σ` with `#σ.support = k`
such that every arc `(u, σ u)` on `σ.support` is an edge of `G`. -/
noncomputable def conjSkewElemRoutings [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    Finset (Equiv.Perm V) :=
  @Finset.filter _ (fun σ : Equiv.Perm V ↦ #σ.supportFinset = k ∧
      ∀ u ∈ σ.supportFinset, G.Adj u (σ u))
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `SimpleGraph.conjSkewElemRoutings`. -/
theorem conjSkewElemRoutings_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    G.conjSkewElemRoutings k =
      @Finset.filter _ (fun σ : Equiv.Perm V ↦ #σ.supportFinset = k ∧
          ∀ u ∈ σ.supportFinset, G.Adj u (σ u))
        (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership characterization for `SimpleGraph.conjSkewElemRoutings`. -/
@[simp, grind =]
theorem mem_conjSkewElemRoutings_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {σ : Equiv.Perm V} :
    σ ∈ G.conjSkewElemRoutings k ↔ #σ.supportFinset = k ∧ ∀ u ∈ σ.supportFinset, G.Adj u (σ u) := by
  simp [conjSkewElemRoutings]

/-- The finite set `\mathcal{U}_k(G)` of all `k`-vertex elementary subgraphs of `G`. -/
noncomputable def conjSkewElemSubgraphs [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    Finset (ConjSkewElemSubgraph V) :=
  (G.conjSkewElemRoutings k).image toConjSkewElemSubgraph

/-- Definitional unfolding of `SimpleGraph.conjSkewElemSubgraphs`. -/
theorem conjSkewElemSubgraphs_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    G.conjSkewElemSubgraphs k = (G.conjSkewElemRoutings k).image toConjSkewElemSubgraph :=
  rfl

/-- The squared modulus `|φ(u, v)|^2` associated with an unordered pair `e : Sym2 V` (evaluated
via `G.hermitianAdjMatrix φ`), which agrees with `‖φ ⟨(u, v), h⟩‖^2` on every edge `s(u, v)` of
`G`. -/
noncomputable def edgeGainNormSq (G : SimpleGraph V) (φ : G.Dart → ℂ) (e : Sym2 V) : ℝ :=
  e.lift ⟨fun u v ↦ ‖G.hermitianAdjMatrix φ u v‖ * ‖G.hermitianAdjMatrix φ v u‖,
    fun _ _ ↦ mul_comm _ _⟩

/-- Definitional unfolding of `SimpleGraph.edgeGainNormSq`. -/
theorem edgeGainNormSq_def (G : SimpleGraph V) (φ : G.Dart → ℂ) (e : Sym2 V) :
    G.edgeGainNormSq φ e =
      e.lift ⟨fun u v ↦ ‖G.hermitianAdjMatrix φ u v‖ * ‖G.hermitianAdjMatrix φ v u‖,
        fun _ _ ↦ mul_comm _ _⟩ :=
  rfl

/-- Evaluation of `SimpleGraph.edgeGainNormSq` on an explicit edge `s(u, v)`. -/
@[simp]
theorem edgeGainNormSq_mk (G : SimpleGraph V) (φ : G.Dart → ℂ) (u v : V) :
    G.edgeGainNormSq φ s(u, v) =
      ‖G.hermitianAdjMatrix φ u v‖ * ‖G.hermitianAdjMatrix φ v u‖ :=
  rfl

/-- On an edge `s(u, v)` of `G` under a conjugate skew gain `φ`, `edgeGainNormSq G φ s(u, v)`
equals `‖φ ⟨(u, v), h⟩‖ ^ 2`. -/
theorem IsConjSkewGain.edgeGainNormSq_mk {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) {u v : V} (h : G.Adj u v) :
    G.edgeGainNormSq φ s(u, v) = ‖φ ⟨(u, v), h⟩‖ ^ 2 := by
  rw [SimpleGraph.edgeGainNormSq_mk, G.hermitianAdjMatrix_apply_of_adj φ h,
    G.hermitianAdjMatrix_apply_of_adj φ h.symm]
  have hsymm : (⟨(v, u), h.symm⟩ : G.Dart) = (⟨(u, v), h⟩ : G.Dart).symm := rfl
  rw [hsymm, hφ.norm_symm, sq]

section CycleGain

variable [Fintype V] [DecidableEq V]

/-- The complex *dicycle gain* `∏ u ∈ c.support, H(G, φ)_{u, c u}` of a permutation `c` in `G`. -/
noncomputable def dicycleGain (G : SimpleGraph V) (φ : G.Dart → ℂ) (c : Equiv.Perm V) : ℂ :=
  ∏ u ∈ c.supportFinset, G.hermitianAdjMatrix φ u (c u)

/-- Definitional unfolding of `SimpleGraph.dicycleGain`. -/
theorem dicycleGain_def (G : SimpleGraph V) (φ : G.Dart → ℂ) (c : Equiv.Perm V) :
    G.dicycleGain φ c = ∏ u ∈ c.supportFinset, G.hermitianAdjMatrix φ u (c u) :=
  rfl

/-- Reversing a permutation conjugates its dicycle gain under a conjugate skew gain. -/
theorem IsConjSkewGain.dicycleGain_inv {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) (c : Equiv.Perm V) :
    G.dicycleGain φ c⁻¹ = star (G.dicycleGain φ c) := by
  have hH : (G.hermitianAdjMatrix φ).IsHermitian := hφ.isHermitian_hermitianAdjMatrix
  rw [dicycleGain_def, dicycleGain_def, Equiv.Perm.supportFinset_inv, star_prod]
  refine (Finset.prod_nbij (fun v ↦ c v) (fun _ hv ↦ Equiv.Perm.apply_mem_supportFinset.mpr hv)
    (fun _ _ _ _ h ↦ c.injective h)
    (fun u hu ↦ ⟨c⁻¹ u, by
      rw [← Equiv.Perm.supportFinset_inv] at hu ⊢
      exact Equiv.Perm.apply_mem_supportFinset.mpr hu, by simp⟩)
    (fun v _ ↦ by
      have hcinv : c⁻¹ (c v) = v := c.symm_apply_apply v
      rw [hcinv]
      have hconj := congrFun (congrFun hH.eq (c v)) v
      simpa only [Matrix.conjTranspose_apply] using hconj)).symm

/-- The real part `Re(φ(C))` of the gain of an undirected cycle pair `C = s(c₁, c₂)`, defined
symmetrically via `Sym2.lift`. -/
noncomputable def cycleGainRe (G : SimpleGraph V) (φ : G.Dart → ℂ)
    (C : Sym2 (Equiv.Perm V)) : ℝ :=
  C.lift ⟨fun c₁ c₂ ↦ ((G.dicycleGain φ c₁).re + (G.dicycleGain φ c₂).re) / 2,
    fun _ _ ↦ by ring⟩

/-- Definitional unfolding of `SimpleGraph.cycleGainRe`. -/
theorem cycleGainRe_def (G : SimpleGraph V) (φ : G.Dart → ℂ) (C : Sym2 (Equiv.Perm V)) :
    G.cycleGainRe φ C =
      C.lift ⟨fun c₁ c₂ ↦ ((G.dicycleGain φ c₁).re + (G.dicycleGain φ c₂).re) / 2,
        fun _ _ ↦ by ring⟩ :=
  rfl

/-- Evaluation of `SimpleGraph.cycleGainRe` on an explicit pair `s(c₁, c₂)`. -/
@[simp]
theorem cycleGainRe_mk (G : SimpleGraph V) (φ : G.Dart → ℂ) (c₁ c₂ : Equiv.Perm V) :
    G.cycleGainRe φ s(c₁, c₂) = ((G.dicycleGain φ c₁).re + (G.dicycleGain φ c₂).re) / 2 :=
  rfl

/-- Under a conjugate skew gain, `cycleGainRe G φ s(c, c⁻¹)` equals `(G.dicycleGain φ c).re` and
`(G.dicycleGain φ c) + (G.dicycleGain φ c⁻¹) = 2 * G.cycleGainRe G φ s(c, c⁻¹)`. -/
theorem IsConjSkewGain.cycleGainRe_pair_inv {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) (c : Equiv.Perm V) :
    G.cycleGainRe φ s(c, c⁻¹) = (G.dicycleGain φ c).re := by
  rw [cycleGainRe_mk, hφ.dicycleGain_inv c, Complex.star_def, Complex.conj_re]
  ring

/-- Sum of gains of `c` and `c⁻¹` equals `(2 * G.cycleGainRe φ s(c, c⁻¹) : ℂ)`. -/
theorem IsConjSkewGain.dicycleGain_add_inv {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) (c : Equiv.Perm V) :
    G.dicycleGain φ c + G.dicycleGain φ c⁻¹ = (2 * G.cycleGainRe φ s(c, c⁻¹) : ℂ) := by
  rw [hφ.dicycleGain_inv c, hφ.cycleGainRe_pair_inv c, Complex.star_def, Complex.add_conj]
  push_cast
  ring

end CycleGain

end ElemSubgraphOps

end ElemSubgraphs

/-! ### Internal Combinatorial Bridges for Sachs Expansion -/

section SachsBridges

variable {V : Type*} [Fintype V] [DecidableEq V]

private def swapEdge (e : Sym2 V) : Equiv.Perm V :=
  e.lift ⟨Equiv.swap, Equiv.swap_comm⟩

omit [Fintype V] in
private theorem sym2_eq_of_toFinset_eq {e₁ e₂ : Sym2 V} (h : e₁.toFinset = e₂.toFinset) :
    e₁ = e₂ :=
  Sym2.ext fun x ↦ by simp only [← Sym2.mem_toFinset, h]

omit [Fintype V] [DecidableEq V] in
private theorem not_disjoint_self_of_pos {s : Finset V} (h : 0 < #s) : ¬ Disjoint s s :=
  fun hd ↦ let ⟨_, hu⟩ := Finset.card_pos.mp h; Finset.disjoint_left.mp hd hu hu

omit [Fintype V] in
private theorem isCycle_swapEdge {e : Sym2 V} (he : ¬ e.IsDiag) : (swapEdge e).IsCycle :=
  Sym2.ind (fun _ _ h ↦ Equiv.Perm.isCycle_swap (Sym2.mk_isDiag_iff.not.mp h)) e he

private theorem support_swapEdge {e : Sym2 V} (he : ¬ e.IsDiag) :
    (swapEdge e).supportFinset = e.toFinset :=
  Sym2.ind (fun _ _ h ↦
    (Equiv.Perm.supportFinset_swap
        (Sym2.mk_isDiag_iff.not.mp h)).trans Sym2.toFinset_mk_eq.symm) e he

private theorem card_support_swapEdge {e : Sym2 V} (he : ¬ e.IsDiag) :
    #(swapEdge e).supportFinset = 2 := by
  rw [support_swapEdge he, Sym2.card_toFinset_of_not_isDiag e he]

private theorem adj_swapEdge {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet)
    {u : V} (hu : u ∈ (swapEdge e).supportFinset) : G.Adj u (swapEdge e u) :=
  Sym2.ind (fun a b (hab : G.Adj a b) hu ↦ by
    rw [swapEdge, Sym2.lift_mk, Equiv.Perm.supportFinset_swap (G.ne_of_adj hab)] at hu
    rcases Finset.mem_insert.mp hu with rfl | h
    · simpa [swapEdge] using hab
    · rw [Finset.mem_singleton.mp h]
      simpa [swapEdge] using hab.symm) e he hu

private theorem isCycle_eq_swap_of_card_two {c : Equiv.Perm V} (hc : c.IsCycle)
    (h2 : #c.supportFinset = 2) {u : V} (hu : u ∈ c.supportFinset) : c = Equiv.swap u (c u) := by
  have hsq : c ^ 2 = 1 := by rw [← h2, ← hc.orderOf, pow_orderOf_eq_one]
  exact hc.eq_swap_of_apply_apply_eq_self (Equiv.Perm.mem_supportFinset_iff.mp hu)
    (by simpa [sq] using congrFun (congrArg DFunLike.coe hsq) u)

private theorem mem_toConjSkewElemSubgraph_edges_iff {σ : Equiv.Perm V} {e : Sym2 V} :
    e ∈ (toConjSkewElemSubgraph σ).edges ↔ ¬ e.IsDiag ∧ swapEdge e ∈ σ.cycleFactorsFinset := by
  simp only [toConjSkewElemSubgraph, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
  refine ⟨?_, fun ⟨hnd, hm⟩ ↦ Sym2.ind (fun u v hnd hm ↦ by
      rw [Sym2.mk_isDiag_iff] at hnd
      exact ⟨Equiv.swap u v, ⟨hm, by rw [Equiv.Perm.supportFinset_swap hnd, Finset.card_pair hnd]⟩,
        u, by simp [hnd], by simp⟩) e hnd hm⟩
  rintro ⟨c, ⟨hm, h2⟩, u, hu, rfl⟩
  refine ⟨by simpa [Sym2.mk_isDiag_iff] using (Equiv.Perm.mem_supportFinset_iff.mp hu).symm, ?_⟩
  change Equiv.swap u (c u) ∈ σ.cycleFactorsFinset
  rwa [← isCycle_eq_swap_of_card_two (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hm).1 h2 hu]

private theorem mem_toConjSkewElemSubgraph_cycles_iff {σ : Equiv.Perm V} {C : Sym2 (Equiv.Perm V)} :
    C ∈ (toConjSkewElemSubgraph σ).cycles ↔
      ∃ c ∈ σ.cycleFactorsFinset, 3 ≤ #c.supportFinset ∧ C = s(c, c⁻¹) := by
  simp only [toConjSkewElemSubgraph, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨c, ⟨hm, h3⟩, hEq⟩ ↦ ⟨c, hm, h3, hEq.symm⟩,
    fun ⟨c, hm, h3, hEq⟩ ↦ ⟨c, ⟨hm, h3⟩, hEq.symm⟩⟩

private theorem isConjSkewElemSubgraph_toConjSkewElemSubgraph {G : SimpleGraph V} {k : ℕ}
    {σ : Equiv.Perm V} (hσ : σ ∈ G.conjSkewElemRoutings k) :
    G.IsConjSkewElemSubgraph k (toConjSkewElemSubgraph σ) := by
  obtain ⟨hcard, hadj⟩ := mem_conjSkewElemRoutings_iff.mp hσ
  have hcadj : ∀ c ∈ σ.cycleFactorsFinset, ∀ u ∈ c.supportFinset, G.Adj u (c u) :=
      fun c hc u hu ↦ by
    rw [(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 u hu]
    exact hadj u (Equiv.Perm.mem_cycleFactorsFinset_supportFinset_le hc hu)
  have hdisj := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ
  refine ⟨fun e he ↦ ?_, fun C hC ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_,
    fun C₁ hC₁ C₂ hC₂ hne ↦ ?_, fun e he C hC ↦ ?_, ?_⟩
  · obtain ⟨hnd, hm⟩ := mem_toConjSkewElemSubgraph_edges_iff.mp he
    induction e using Sym2.ind with
    | _ u v =>
      rw [Sym2.mk_isDiag_iff] at hnd
      simpa [Equiv.swap_apply_left] using hcadj (Equiv.swap u v) hm u (by simp [hnd])
  · obtain ⟨c, hm, h3, rfl⟩ := mem_toConjSkewElemSubgraph_cycles_iff.mp hC
    exact ⟨c, ⟨(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hm).1, h3, hcadj c hm⟩, rfl⟩
  · obtain ⟨h1, hm₁⟩ := mem_toConjSkewElemSubgraph_edges_iff.mp he₁
    obtain ⟨h2, hm₂⟩ := mem_toConjSkewElemSubgraph_edges_iff.mp he₂
    rw [← support_swapEdge h1, ← support_swapEdge h2]
    exact (hdisj hm₁ hm₂ fun hEq ↦ hne <| sym2_eq_of_toFinset_eq <| by
      rw [← support_swapEdge h1, ← support_swapEdge h2, hEq]).disjoint_supportFinset
  · obtain ⟨c₁, hm₁, _, rfl⟩ := mem_toConjSkewElemSubgraph_cycles_iff.mp hC₁
    obtain ⟨c₂, hm₂, _, rfl⟩ := mem_toConjSkewElemSubgraph_cycles_iff.mp hC₂
    rw [conjSkewElemCycleSupport_pair_inv, conjSkewElemCycleSupport_pair_inv]
    exact (hdisj hm₁ hm₂ fun hEq ↦ hne (by rw [hEq])).disjoint_supportFinset
  · obtain ⟨hnd, hme⟩ := mem_toConjSkewElemSubgraph_edges_iff.mp he
    obtain ⟨c, hmc, _, rfl⟩ := mem_toConjSkewElemSubgraph_cycles_iff.mp hC
    rw [← support_swapEdge hnd, conjSkewElemCycleSupport_pair_inv]
    exact (hdisj hme hmc fun hEq ↦ by
      have := card_support_swapEdge hnd
      rw [hEq] at this
      omega).disjoint_supportFinset
  · rw [← hcard]
    congr 1
    ext u
    rw [Equiv.Perm.mem_supportFinset_iff_mem_supportFinset_of_mem_cycleFactorsFinset]
    simp only [Finset.mem_union, Finset.mem_biUnion]
    refine ⟨?_, fun ⟨c, hmc, hu⟩ ↦ ?_⟩
    · rintro (⟨e, he, hu⟩ | ⟨C, hC, hu⟩)
      · obtain ⟨hnd, hme⟩ := mem_toConjSkewElemSubgraph_edges_iff.mp he
        exact ⟨swapEdge e, hme, by rwa [support_swapEdge hnd]⟩
      · obtain ⟨c, hmc, _, rfl⟩ := mem_toConjSkewElemSubgraph_cycles_iff.mp hC
        exact ⟨c, hmc, by rwa [conjSkewElemCycleSupport_pair_inv] at hu⟩
    · have hc_cyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hmc).1
      have h2le := hc_cyc.two_le_card_supportFinset
      by_cases h2 : #c.supportFinset = 2
      · refine Or.inl ⟨s(u, c u), mem_toConjSkewElemSubgraph_edges_iff.mpr
          ⟨by simpa [Sym2.mk_isDiag_iff] using (Equiv.Perm.mem_supportFinset_iff.mp hu).symm,
            ?_⟩, by simp⟩
        change Equiv.swap u (c u) ∈ σ.cycleFactorsFinset
        rwa [← isCycle_eq_swap_of_card_two hc_cyc h2 hu]
      · exact Or.inr ⟨s(c, c⁻¹), mem_toConjSkewElemSubgraph_cycles_iff.mpr ⟨c, hmc, by omega, rfl⟩,
          by simpa [conjSkewElemCycleSupport_pair_inv] using hu⟩

private theorem exists_conjSkewElemRouting_of_subset {G : SimpleGraph V} {k : ℕ}
    {U : ConjSkewElemSubgraph V}
    (hU : G.IsConjSkewElemSubgraph k U) (orient : Sym2 (Equiv.Perm V) → Equiv.Perm V)
    (horient : ∀ C ∈ U.cycles, G.IsConjSkewDicycle (orient C) ∧ C = s(orient C, (orient C)⁻¹)) :
    ∃ σ ∈ G.conjSkewElemRoutings k,
      σ.cycleFactorsFinset = U.edges.image swapEdge ∪ U.cycles.image orient ∧
        toConjSkewElemSubgraph σ = U := by
  classical
  let s : Finset (Equiv.Perm V) := U.edges.image swapEdge ∪ U.cycles.image orient
  have hnd : ∀ e ∈ U.edges, ¬ e.IsDiag := fun e he ↦ G.not_isDiag_of_mem_edgeSet (hU.1 e he)
  have hsw : ∀ e ∈ U.edges, (swapEdge e).supportFinset = e.toFinset :=
    fun e he ↦ support_swapEdge (hnd e he)
  have hcs : ∀ C ∈ U.cycles, (orient C).supportFinset = conjSkewElemCycleSupport C := fun C hC ↦ by
    conv_rhs => rw [(horient C hC).2]
    exact (conjSkewElemCycleSupport_pair_inv (orient C)).symm
  have hcyc : ∀ c ∈ s, c.IsCycle := fun c hc ↦ by
    simp only [s, Finset.mem_union, Finset.mem_image] at hc
    rcases hc with ⟨e, he, rfl⟩ | ⟨C, hC, rfl⟩
    · exact isCycle_swapEdge (hnd e he)
    · exact (horient C hC).1.isCycle
  have hdisj : (s : Set (Equiv.Perm V)).Pairwise Equiv.Perm.Disjoint := fun c₁ hc₁ c₂ hc₂ hne ↦ by
    rw [Equiv.Perm.disjoint_iff_disjoint_supportFinset]
    simp only [Finset.mem_coe, s, Finset.mem_union, Finset.mem_image] at hc₁ hc₂
    rcases hc₁ with ⟨e₁, he₁, rfl⟩ | ⟨C₁, hC₁, rfl⟩ <;>
      rcases hc₂ with ⟨e₂, he₂, rfl⟩ | ⟨C₂, hC₂, rfl⟩
    · rw [hsw e₁ he₁, hsw e₂ he₂]
      exact hU.2.2.1 he₁ he₂ fun h ↦ hne (by rw [h])
    · rw [hsw e₁ he₁, hcs C₂ hC₂]
      exact hU.2.2.2.2.1 he₁ hC₂
    · rw [hcs C₁ hC₁, hsw e₂ he₂]
      exact (hU.2.2.2.2.1 he₂ hC₁).symm
    · rw [hcs C₁ hC₁, hcs C₂ hC₂]
      exact hU.2.2.2.1 hC₁ hC₂ fun h ↦ hne (by rw [h])
  let σ : Equiv.Perm V := s.noncommProd id (hdisj.mono' fun _ _ h ↦ h.commute)
  have hcf : σ.cycleFactorsFinset = s :=
    Equiv.Perm.cycleFactorsFinset_eq_finset.mpr ⟨hcyc, hdisj, rfl⟩
  have hsupp : σ.supportFinset =
      U.edges.biUnion Sym2.toFinset ∪ U.cycles.biUnion conjSkewElemCycleSupport := by
    ext u
    rw [Equiv.Perm.mem_supportFinset_iff_mem_supportFinset_of_mem_cycleFactorsFinset, hcf]
    simp only [s, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
    exact ⟨fun ⟨_, h, hu⟩ ↦ h.elim (fun ⟨e, he, hEq⟩ ↦ Or.inl ⟨e, he, hsw e he ▸ hEq ▸ hu⟩)
        (fun ⟨C, hC, hEq⟩ ↦ Or.inr ⟨C, hC, hcs C hC ▸ hEq ▸ hu⟩),
      fun h ↦ h.elim (fun ⟨e, he, hu⟩ ↦ ⟨swapEdge e, Or.inl ⟨e, he, rfl⟩, (hsw e he).symm ▸ hu⟩)
        (fun ⟨C, hC, hu⟩ ↦ ⟨orient C, Or.inr ⟨C, hC, rfl⟩, (hcs C hC).symm ▸ hu⟩)⟩
  refine ⟨σ, mem_conjSkewElemRoutings_iff.mpr ⟨by rw [hsupp, hU.2.2.2.2.2], fun u hu ↦ ?_⟩, hcf, ?_⟩
  · obtain ⟨c, hc, huc⟩ :=
      Equiv.Perm.mem_supportFinset_iff_mem_supportFinset_of_mem_cycleFactorsFinset.mp hu
    rw [← (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 u huc]
    rw [hcf] at hc
    simp only [s, Finset.mem_union, Finset.mem_image] at hc
    rcases hc with ⟨e, he, rfl⟩ | ⟨C, hC, rfl⟩
    · exact adj_swapEdge (hU.1 e he) huc
    · exact (horient C hC).1.adj_apply huc
  · ext e
    · rw [mem_toConjSkewElemSubgraph_edges_iff, hcf]
      simp only [s, Finset.mem_union, Finset.mem_image]
      refine ⟨?_, fun he ↦ ⟨hnd e he, Or.inl ⟨e, he, rfl⟩⟩⟩
      rintro ⟨he_nd, ⟨e', he', hEq⟩ | ⟨C, hC, hEq⟩⟩
      · exact (sym2_eq_of_toFinset_eq <| (hsw e' he').symm.trans
          (by rw [hEq, support_swapEdge he_nd])) ▸ he'
      · have h2 := card_support_swapEdge he_nd
        rw [← hEq] at h2
        linarith [(horient C hC).1.three_le_card_support]
    · rw [mem_toConjSkewElemSubgraph_cycles_iff, hcf]
      simp only [s, Finset.mem_union, Finset.mem_image]
      refine ⟨?_, fun hC ↦ ⟨orient e, Or.inr ⟨e, hC, rfl⟩,
        (horient e hC).1.three_le_card_support, (horient e hC).2⟩⟩
      rintro ⟨c, (⟨e', he', rfl⟩ | ⟨C', hC', rfl⟩), h3, rfl⟩
      · have h2 := card_support_swapEdge (hnd e' he')
        omega
      · rwa [← (horient C' hC').2]

/-- Membership in `G.conjSkewElemSubgraphs k` is equivalent to `G.IsConjSkewElemSubgraph k`. -/
@[simp, grind =]
theorem mem_conjSkewElemSubgraphs_iff {G : SimpleGraph V} {k : ℕ} {U : ConjSkewElemSubgraph V} :
    U ∈ G.conjSkewElemSubgraphs k ↔ G.IsConjSkewElemSubgraph k U := by
  rw [conjSkewElemSubgraphs_def, Finset.mem_image]
  refine ⟨fun ⟨_, hσ, hEq⟩ ↦ hEq ▸ isConjSkewElemSubgraph_toConjSkewElemSubgraph hσ, fun hU ↦ ?_⟩
  classical
  let orient : Sym2 (Equiv.Perm V) → Equiv.Perm V := fun C ↦
    if hC : C ∈ U.cycles then (hU.2.1 C hC).choose else 1
  obtain ⟨σ, hσ, _, hto⟩ := exists_conjSkewElemRouting_of_subset hU orient fun C hC ↦ by
    simp only [orient, hC, ↓reduceDIte]
    exact (hU.2.1 C hC).choose_spec
  exact ⟨σ, hσ, hto⟩

end SachsBridges

/-! ### Conjugate Skew Gain Sachs Coefficient Theorem -/

section SachsTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def routingWeight (G : SimpleGraph V) (φ : G.Dart → ℂ)
    (σ : Equiv.Perm V) : ℂ :=
  ((-1 : ℂ) ^ #σ.supportFinset) * (Equiv.Perm.sign σ : ℂ) *
    ∏ u ∈ σ.supportFinset, G.hermitianAdjMatrix φ u (σ u)

private theorem support_eq_biUnion_cycleFactorsFinset (σ : Equiv.Perm V) :
    σ.supportFinset = σ.cycleFactorsFinset.biUnion Equiv.Perm.supportFinset :=
  Finset.ext fun _ ↦ by
    rw [Finset.mem_biUnion,
      Equiv.Perm.mem_supportFinset_iff_mem_supportFinset_of_mem_cycleFactorsFinset]

private theorem card_support_eq_sum_cycleFactorsFinset (σ : Equiv.Perm V) :
    #σ.supportFinset = ∑ c ∈ σ.cycleFactorsFinset, #c.supportFinset := by
  rw [support_eq_biUnion_cycleFactorsFinset]
  exact Finset.card_biUnion fun _ h₁ _ h₂ hne ↦
    (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ h₁ h₂ hne).disjoint_supportFinset

private theorem routingWeight_eq_prod_cycleFactorsFinset (G : SimpleGraph V) (φ : G.Dart → ℂ)
    (σ : Equiv.Perm V) :
    routingWeight G φ σ =
      ∏ c ∈ σ.cycleFactorsFinset,
        ((-1 : ℂ) ^ #c.supportFinset * (Equiv.Perm.sign c : ℂ) * G.dicycleGain φ c) := by
  rw [routingWeight, card_support_eq_sum_cycleFactorsFinset]
  have hpow : (-1 : ℂ) ^ ∑ c ∈ σ.cycleFactorsFinset, #c.supportFinset =
      ∏ c ∈ σ.cycleFactorsFinset, (-1 : ℂ) ^ #c.supportFinset := by
    rw [Finset.prod_pow_eq_pow_sum]
  have hsign : (Equiv.Perm.sign σ : ℂ) =
      ∏ c ∈ σ.cycleFactorsFinset, (Equiv.Perm.sign c : ℂ) := by
    let ψ : Equiv.Perm V →* ℂ :=
      ((Int.castRingHom ℂ).toMonoidHom.comp (Units.coeHom ℤ)).comp Equiv.Perm.sign
    have h1 := congrArg ψ (Equiv.Perm.cycleFactorsFinset_noncommProd σ)
    rw [Finset.map_noncommProd, Finset.noncommProd_eq_prod] at h1
    simpa [ψ] using h1.symm
  have hprod : ∏ u ∈ σ.supportFinset, G.hermitianAdjMatrix φ u (σ u) =
      ∏ c ∈ σ.cycleFactorsFinset, G.dicycleGain φ c := by
    rw [support_eq_biUnion_cycleFactorsFinset, Finset.prod_biUnion fun _ h₁ _ h₂ hne ↦
      (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ h₁ h₂ hne).disjoint_supportFinset]
    exact Finset.prod_congr rfl fun c hc ↦ by
      rw [dicycleGain_def]
      exact Finset.prod_congr rfl fun u hu ↦ by
        rw [(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 u hu]
  rw [hpow, hsign, hprod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

private theorem sum_minors_eq_sum_conjSkewElemRoutings {G : SimpleGraph V} (φ : G.Dart → ℂ)
    (k : ℕ) :
    (-1 : ℂ) ^ k * ∑ s ∈ Finset.univ.powersetCard k,
        ((G.hermitianAdjMatrix φ).submatrix (Subtype.val : s → V) (Subtype.val : s → V)).det =
      ∑ σ ∈ G.conjSkewElemRoutings k, routingWeight G φ σ := by
  classical
  let H := G.hermitianAdjMatrix φ
  have hsingle : ∀ s ∈ Finset.univ.powersetCard k,
      (-1 : ℂ) ^ k * (H.submatrix (Subtype.val : s → V) (Subtype.val : s → V)).det =
        ∑ σ ∈ (G.conjSkewElemRoutings k).filter (fun σ ↦ σ.supportFinset =
            s), routingWeight G φ σ := by
    intro s hs
    have hscard : #s = k := (Finset.mem_powersetCard.mp hs).2
    rw [← Matrix.det_transpose, Matrix.det_apply]
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply]
    let T : Finset (Equiv.Perm s) := Finset.univ.filter fun τ ↦ ∀ x : s, G.Adj x.val (τ x).val
    have hsupp_of : ∀ τ ∈ T, τ.ofSubtype.supportFinset = s := fun τ hτ ↦ Finset.ext fun u ↦ by
      rw [Equiv.Perm.mem_supportFinset_iff]
      by_cases hu : u ∈ s
      · rw [Equiv.Perm.ofSubtype_apply_of_mem τ hu]
        simp [hu, (G.ne_of_adj ((Finset.mem_filter.mp hτ).2 ⟨u, hu⟩)).symm]
      · simp [Equiv.Perm.ofSubtype_apply_of_not_mem τ hu, hu]
    have hrestrict :
        ∑ τ : Equiv.Perm s, Equiv.Perm.sign τ • ∏ x : s, H x.val (τ x).val =
          ∑ τ ∈ T, (Equiv.Perm.sign τ : ℂ) * ∏ x : s, H x.val (τ x).val := by
      rw [Finset.sum_subset (Finset.subset_univ T)]
      · exact Finset.sum_congr rfl fun _ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
      · intro τ _ hnot
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
        obtain ⟨x, hx⟩ := hnot
        rw [Finset.prod_eq_zero (Finset.mem_univ x)
          (G.hermitianAdjMatrix_apply_of_not_adj φ hx), mul_zero]
    rw [hrestrict, Finset.mul_sum]
    refine Finset.sum_nbij (fun τ : Equiv.Perm s ↦ τ.ofSubtype)
      (fun τ hτ ↦ Finset.mem_filter.mpr ⟨mem_conjSkewElemRoutings_iff.mpr
        ⟨by rw [hsupp_of τ hτ, hscard],
        fun u hu ↦ by
          rw [hsupp_of τ hτ] at hu
          rw [Equiv.Perm.ofSubtype_apply_of_mem τ hu]
          exact (Finset.mem_filter.mp hτ).2 ⟨u, hu⟩⟩, hsupp_of τ hτ⟩)
      (fun τ₁ _ τ₂ _ hEq ↦ Equiv.ext fun x ↦ Subtype.ext <| by
        simpa only [Equiv.Perm.ofSubtype_apply_of_mem _ x.property] using
          congrFun (congrArg DFunLike.coe hEq) x.val)
      (fun σ hσ ↦ by
        obtain ⟨hval, hsuppσ⟩ := Finset.mem_filter.mp hσ
        refine ⟨σ.subtypePerm fun x ↦ by rw [← hsuppσ, Equiv.Perm.apply_mem_supportFinset],
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun x ↦ (mem_conjSkewElemRoutings_iff.mp hval).2 x.val (hsuppσ ▸ x.property)⟩),
          Equiv.ext fun x ↦ ?_⟩
        by_cases hx : x ∈ s
        · simp [Equiv.Perm.ofSubtype_apply_of_mem _ hx]
        · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hx]
          exact (Equiv.Perm.notMem_supportFinset_iff.mp (hsuppσ ▸ hx)).symm)
      (fun τ hτ ↦ by
        rw [routingWeight, Equiv.Perm.sign_ofSubtype, hsupp_of τ hτ, hscard,
          ← Finset.prod_coe_sort s, mul_assoc]
        congr 2
        exact Finset.prod_congr rfl fun x _ ↦ by
          rw [Equiv.Perm.ofSubtype_apply_of_mem τ x.property])
  rw [Finset.mul_sum, Finset.sum_congr rfl hsingle]
  exact Finset.sum_fiberwise_of_maps_to
    (fun σ hσ ↦ Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (mem_conjSkewElemRoutings_iff.mp hσ).1⟩)
    _

private theorem cycle_factor_sign {c : Equiv.Perm V} (hc : c.IsCycle) :
    (-1 : ℂ) ^ #c.supportFinset * (Equiv.Perm.sign c : ℂ) = -1 := by
  rw [hc.sign]
  simp only [Units.val_neg, Units.val_pow_eq_pow_val, Units.val_one]
  push_cast
  calc
    (-1 : ℂ) ^ #c.supportFinset * -((-1 : ℂ) ^ #c.supportFinset)
      = -(((-1 : ℂ) ^ #c.supportFinset) ^ 2) := by ring
    _ = -1 := by
          rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

private theorem sum_fiber_routingWeight {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) {k : ℕ} {U : ConjSkewElemSubgraph V}
    (hU : G.IsConjSkewElemSubgraph k U) :
    ∑ σ ∈ (G.conjSkewElemRoutings k).filter (fun σ ↦ toConjSkewElemSubgraph σ = U),
        routingWeight G φ σ =
      (-1 : ℂ) ^ (#U.edges + U.cycleCount) * (2 : ℂ) ^ U.cycleCount *
        (∏ e ∈ U.edges, (G.edgeGainNormSq φ e : ℂ)) *
        (∏ C ∈ U.cycles, (G.cycleGainRe φ C : ℂ)) := by
  classical
  let base : Sym2 (Equiv.Perm V) → Equiv.Perm V := fun C ↦
    if hC : C ∈ U.cycles then (hU.2.1 C hC).choose else 1
  have hbase : ∀ C ∈ U.cycles, G.IsConjSkewDicycle (base C) ∧ C = s(base C, (base C)⁻¹) :=
    fun C hC ↦ by
    simp only [base, hC, ↓reduceDIte]
    exact (hU.2.1 C hC).choose_spec
  let orientA : Finset (Sym2 (Equiv.Perm V)) → Sym2 (Equiv.Perm V) → Equiv.Perm V :=
    fun A C ↦ if C ∈ A then (base C)⁻¹ else base C
  have horientA : ∀ A, ∀ C ∈ U.cycles,
      G.IsConjSkewDicycle (orientA A C) ∧ C = s(orientA A C, (orientA A C)⁻¹) := fun A C hC ↦ by
    by_cases hCA : C ∈ A
    · simp only [orientA, hCA, ↓reduceIte]
      exact ⟨(hbase C hC).1.inv, by rw [inv_inv, Sym2.eq_swap]; exact (hbase C hC).2⟩
    · simp only [orientA, hCA, ↓reduceIte]
      exact hbase C hC
  let build : Finset (Sym2 (Equiv.Perm V)) → Equiv.Perm V := fun A ↦
    (exists_conjSkewElemRouting_of_subset hU (orientA A) (horientA A)).choose
  have hbuild : ∀ A, build A ∈ G.conjSkewElemRoutings k ∧
      (build A).cycleFactorsFinset = U.edges.image swapEdge ∪ U.cycles.image (orientA A) ∧
      toConjSkewElemSubgraph (build A) = U := fun A ↦
    (exists_conjSkewElemRouting_of_subset hU (orientA A) (horientA A)).choose_spec
  have hnd : ∀ e ∈ U.edges, ¬ e.IsDiag := fun e he ↦ G.not_isDiag_of_mem_edgeSet (hU.1 e he)
  have hdisj_union : ∀ A, Disjoint (U.edges.image swapEdge) (U.cycles.image (orientA A)) := by
    intro A
    refine Finset.disjoint_left.mpr fun c he hc ↦ ?_
    obtain ⟨e, he', rfl⟩ := Finset.mem_image.mp he
    obtain ⟨C, hC, hEq⟩ := Finset.mem_image.mp hc
    have h2 := card_support_swapEdge (hnd e he')
    rw [← hEq] at h2
    linarith [(horientA A C hC).1.three_le_card_support]
  have hinj_edges : Set.InjOn swapEdge (U.edges : Set (Sym2 V)) := by
    intro e₁ he₁ e₂ he₂ hEq
    exact sym2_eq_of_toFinset_eq <| by
      rw [← support_swapEdge (hnd e₁ he₁), ← support_swapEdge (hnd e₂ he₂), hEq]
  have hinj_cycles : ∀ A, Set.InjOn (orientA A) (U.cycles : Set (Sym2 (Equiv.Perm V))) := by
    intro A C₁ hC₁ C₂ hC₂ hEq
    have h1 := (horientA A C₁ hC₁).2
    have h2 := (horientA A C₂ hC₂).2
    rw [h1, h2, hEq]
  have hwt_build : ∀ A : Finset (Sym2 (Equiv.Perm V)),
      routingWeight G φ (build A) =
        (-1 : ℂ) ^ (#U.edges + U.cycleCount) *
          (∏ e ∈ U.edges, (G.edgeGainNormSq φ e : ℂ)) *
          (∏ C ∈ U.cycles, G.dicycleGain φ (orientA A C)) := by
    intro A
    rw [routingWeight_eq_prod_cycleFactorsFinset, (hbuild A).2.1,
      Finset.prod_union (hdisj_union A), Finset.prod_image hinj_edges,
      Finset.prod_image (hinj_cycles A)]
    have hprod_e :
        ∏ e ∈ U.edges,
            ((-1 : ℂ) ^ #(swapEdge e).supportFinset * (Equiv.Perm.sign (swapEdge e) : ℂ) *
              G.dicycleGain φ (swapEdge e)) =
          (-1 : ℂ) ^ #U.edges * ∏ e ∈ U.edges, (G.edgeGainNormSq φ e : ℂ) := by
      have hterm : ∀ e ∈ U.edges,
          (-1 : ℂ) ^ #(swapEdge e).supportFinset * (Equiv.Perm.sign (swapEdge e) : ℂ) *
              G.dicycleGain φ (swapEdge e) =
            (-1 : ℂ) * (G.edgeGainNormSq φ e : ℂ) := by
        intro e he
        rw [cycle_factor_sign (isCycle_swapEdge (hnd e he))]
        congr 1
        revert he
        induction e using Sym2.ind with
        | _ u v =>
          intro he
          have hadj : G.Adj u v := hU.1 s(u, v) he
          have huv : u ≠ v := G.ne_of_adj hadj
          rw [dicycleGain_def, swapEdge, Sym2.lift_mk, Equiv.Perm.supportFinset_swap huv,
            Finset.prod_pair huv, Equiv.swap_apply_left, Equiv.swap_apply_right,
            G.hermitianAdjMatrix_apply_of_adj φ hadj,
            G.hermitianAdjMatrix_apply_of_adj φ hadj.symm,
            hφ.edgeGainNormSq_mk hadj]
          have hsymm : (⟨(v, u), hadj.symm⟩ : G.Dart) = (⟨(u, v), hadj⟩ : G.Dart).symm := rfl
          rw [hsymm, hφ.map_symm ⟨(u, v), hadj⟩, Complex.star_def, Complex.mul_conj']
          push_cast
          rfl
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const]
    have hprod_c :
        ∏ C ∈ U.cycles,
            ((-1 : ℂ) ^ #(orientA A C).supportFinset * (Equiv.Perm.sign (orientA A C) : ℂ) *
              G.dicycleGain φ (orientA A C)) =
          (-1 : ℂ) ^ U.cycleCount * ∏ C ∈ U.cycles, G.dicycleGain φ (orientA A C) := by
      have hterm : ∀ C ∈ U.cycles,
          (-1 : ℂ) ^ #(orientA A C).supportFinset * (Equiv.Perm.sign (orientA A C) : ℂ) *
              G.dicycleGain φ (orientA A C) =
            (-1 : ℂ) * G.dicycleGain φ (orientA A C) := by
        intro C hC
        rw [cycle_factor_sign (horientA A C hC).1.isCycle]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
        ConjSkewElemSubgraph.cycleCount_def]
    rw [hprod_e, hprod_c, pow_add]
    ring
  have hbij :
      ∑ σ ∈ (G.conjSkewElemRoutings k).filter (fun σ ↦ toConjSkewElemSubgraph σ = U),
          routingWeight G φ σ =
        ∑ A ∈ U.cycles.powerset, routingWeight G φ (build A) := by
    symm
    refine Finset.sum_nbij build
      (fun A _ ↦ Finset.mem_filter.mpr ⟨(hbuild A).1, (hbuild A).2.2⟩) ?_ ?_
      (fun _ _ ↦ rfl)
    · intro A₁ hA₁ A₂ hA₂ hEq
      have hmem_iff : ∀ A, ∀ C ∈ U.cycles, (base C)⁻¹ ∈ (build A).cycleFactorsFinset ↔ C ∈ A :=
        fun A C hC ↦ by
          rw [(hbuild A).2.1]
          simp only [Finset.mem_union, Finset.mem_image]
          refine ⟨?_, fun hCA ↦ Or.inr ⟨C, hC, by simp [orientA, hCA]⟩⟩
          rintro (⟨e, he, hE⟩ | ⟨C', hC', hE⟩)
          · have h2 := card_support_swapEdge (hnd e he)
            rw [hE, Equiv.Perm.supportFinset_inv] at h2
            linarith [(hbase C hC).1.three_le_card_support]
          · have hCeq : C' = C := by
              by_contra hne
              have hd := hU.2.2.2.1 hC' hC hne
              have h1 : conjSkewElemCycleSupport C' = (orientA A C').supportFinset := by
                conv_lhs => rw [(horientA A C' hC').2]
                exact conjSkewElemCycleSupport_pair_inv _
              have h2 : conjSkewElemCycleSupport C = (base C)⁻¹.supportFinset := by
                conv_lhs => rw [(hbase C hC).2]
                rw [conjSkewElemCycleSupport_pair_inv, Equiv.Perm.supportFinset_inv]
              rw [h1, h2, hE] at hd
              exact not_disjoint_self_of_pos
                (by rw [Equiv.Perm.supportFinset_inv]; linarith [(hbase C
                    hC).1.three_le_card_support])
                hd
            rcases hCeq with rfl
            by_contra hnot
            simp only [orientA, hnot, ↓reduceIte] at hE
            exact (hbase C' hC').1.inv_ne_self hE.symm
      ext C
      by_cases hC : C ∈ U.cycles
      · rw [← hmem_iff A₁ C hC, ← hmem_iff A₂ C hC, hEq]
      · simp [show C ∉ A₁ from fun h ↦ hC (Finset.mem_powerset.mp hA₁ h),
          show C ∉ A₂ from fun h ↦ hC (Finset.mem_powerset.mp hA₂ h)]
    · intro σ hσ
      obtain ⟨hσ_mem, hto⟩ := Finset.mem_filter.mp hσ
      let A := U.cycles.filter (fun C ↦ (base C)⁻¹ ∈ σ.cycleFactorsFinset)
      refine ⟨A, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
      have hcf_eq : (build A).cycleFactorsFinset = σ.cycleFactorsFinset := by
        rw [(hbuild A).2.1]
        ext c
        simp only [Finset.mem_union, Finset.mem_image]
        refine ⟨?_, fun hc ↦ ?_⟩
        · rintro (⟨e, he, rfl⟩ | ⟨C, hC, rfl⟩)
          · exact (mem_toConjSkewElemSubgraph_edges_iff.mp (hto ▸ he)).2
          · by_cases hCA : C ∈ A
            · simp only [orientA, hCA, ↓reduceIte]
              exact (Finset.mem_filter.mp hCA).2
            · simp only [orientA, hCA, ↓reduceIte]
              obtain ⟨c', hc', _, hCeq⟩ := mem_toConjSkewElemSubgraph_cycles_iff.mp (hto.symm ▸ hC)
              rw [(hbase C hC).2] at hCeq
              rcases Sym2.eq_iff.mp hCeq with ⟨h1, _⟩ | ⟨h1, _⟩
              · rwa [h1]
              · exact (hCA (Finset.mem_filter.mpr ⟨hC, h1 ▸ hc'⟩)).elim
        · have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
          have h2le := hcyc.two_le_card_supportFinset
          by_cases h2 : #c.supportFinset = 2
          · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < #c.supportFinset)
            have hswap : swapEdge s(u, c u) = c := (isCycle_eq_swap_of_card_two hcyc h2 hu).symm
            exact Or.inl ⟨s(u, c u), hto ▸ mem_toConjSkewElemSubgraph_edges_iff.mpr
              ⟨by simpa [Sym2.mk_isDiag_iff] using (Equiv.Perm.mem_supportFinset_iff.mp hu).symm,
                hswap.symm ▸ hc⟩, hswap⟩
          · have hC : s(c, c⁻¹) ∈ U.cycles :=
              hto ▸ mem_toConjSkewElemSubgraph_cycles_iff.mpr ⟨c, hc, by omega, rfl⟩
            refine Or.inr ⟨s(c, c⁻¹), hC, ?_⟩
            let b := base s(c, c⁻¹)
            have hb : G.IsConjSkewDicycle b ∧ s(c, c⁻¹) = s(b, b⁻¹) := hbase _ hC
            rcases Sym2.eq_iff.mp hb.2 with ⟨h1, _⟩ | ⟨h1, _⟩
            · have hnot : s(c, c⁻¹) ∉ A := fun hm' ↦ by
                have hinv : b⁻¹ ∈ σ.cycleFactorsFinset := (Finset.mem_filter.mp hm').2
                have hd := (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ
                  hinv hc (by rw [h1]; exact hb.1.inv_ne_self)).disjoint_supportFinset
                rw [Equiv.Perm.supportFinset_inv, ← h1] at hd
                exact not_disjoint_self_of_pos (by omega) hd
              simp only [orientA, hnot, ↓reduceIte]
              exact h1.symm
            · have hmemA : s(c, c⁻¹) ∈ A := Finset.mem_filter.mpr ⟨hC, h1 ▸ hc⟩
              simp only [orientA, hmemA, ↓reduceIte]
              exact h1.symm
      rw [← Equiv.Perm.cycleFactorsFinset_noncommProd (build A),
        ← Equiv.Perm.cycleFactorsFinset_noncommProd σ]
      congr 1
  have hprod_sum :
      ∑ A ∈ U.cycles.powerset, ∏ C ∈ U.cycles, G.dicycleGain φ (orientA A C) =
        (2 : ℂ) ^ U.cycleCount * ∏ C ∈ U.cycles, (G.cycleGainRe φ C : ℂ) := by
    have hsplit_prod :
        ∏ C ∈ U.cycles, (G.dicycleGain φ (base C) + G.dicycleGain φ (base C)⁻¹) =
          ∑ A ∈ U.cycles.powerset, ∏ C ∈ U.cycles, G.dicycleGain φ (orientA A C) := by
      rw [Finset.prod_add]
      refine Finset.sum_nbij (fun A ↦ U.cycles \ A) (fun _ _ ↦ Finset.mem_powerset.mpr
        (Finset.sdiff_subset)) (fun A₁ hA₁ A₂ hA₂ hEq ↦ by
          dsimp only at hEq
          have h1 := Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hA₁)
          have h2 := Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hA₂)
          rw [← h1, hEq, h2])
        (fun B hB ↦ ⟨U.cycles \ B, Finset.mem_powerset.mpr Finset.sdiff_subset,
          Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hB)⟩) fun A hA ↦ ?_
      have hA_sub : A ⊆ U.cycles := Finset.mem_powerset.mp hA
      have hsdiff_sub : U.cycles \ A ⊆ U.cycles := Finset.sdiff_subset
      have hfilt : U.cycles.filter (· ∈ U.cycles \ A) = U.cycles \ A :=
        Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hsdiff_sub)
      have hfilt_not : U.cycles.filter (· ∉ U.cycles \ A) = A := by
        ext C
        simp only [Finset.mem_filter, Finset.mem_sdiff, not_and, not_not]
        exact ⟨fun ⟨hC, himp⟩ ↦ himp hC, fun hCA ↦ ⟨hA_sub hCA, fun _ ↦ hCA⟩⟩
      rw [← Finset.prod_filter_mul_prod_filter_not U.cycles (· ∈ U.cycles \ A)
        (fun C ↦ G.dicycleGain φ (orientA (U.cycles \ A) C)), hfilt, hfilt_not, mul_comm]
      have h1 : ∏ C ∈ A, G.dicycleGain φ (orientA (U.cycles \ A) C) =
          ∏ C ∈ A, G.dicycleGain φ (base C) := by
        refine Finset.prod_congr rfl fun C hC ↦ ?_
        have hnot : C ∉ U.cycles \ A := fun hs ↦ (Finset.mem_sdiff.mp hs).2 hC
        simp [orientA, hnot]
      have h2 : ∏ C ∈ U.cycles \ A, G.dicycleGain φ (orientA (U.cycles \ A) C) =
          ∏ C ∈ U.cycles \ A, G.dicycleGain φ (base C)⁻¹ := by
        refine Finset.prod_congr rfl fun C hC ↦ ?_
        simp [orientA, hC]
      rw [h1, h2]
    rw [← hsplit_prod]
    have hpair : ∏ C ∈ U.cycles, (G.dicycleGain φ (base C) + G.dicycleGain φ (base C)⁻¹) =
        ∏ C ∈ U.cycles, ((2 : ℂ) * (G.cycleGainRe φ C : ℂ)) := by
      refine Finset.prod_congr rfl fun C hC ↦ ?_
      have hCeq : s(base C, (base C)⁻¹) = C := (hbase C hC).2.symm
      rw [hφ.dicycleGain_add_inv (base C), hCeq]
    rw [hpair, Finset.prod_mul_distrib, Finset.prod_const, ConjSkewElemSubgraph.cycleCount_def]
  rw [hbij, Finset.sum_congr rfl fun A _ ↦ hwt_build A, ← Finset.mul_sum, hprod_sum]
  ring

/-- **Conjugate Skew Gain Sachs Coefficient Theorem**: for a finite simple graph `G`, a conjugate
skew gain `φ : G.Dart → ℂ`, and any `k : ℕ`, the coefficient `a_k(G, φ)` of `X ^ (|V| - k)` in
`det (X I - H(G, φ))` equals
`∑ U ∈ G.conjSkewElemSubgraphs k, (-1)^(|E_U| + c(U)) * 2^c(U) * ∏ e ∈ E_U, |φ(e)|^2 *
∏ C ∈ C_U, Re(φ(C))` (where `a_k(G, φ) = 0` and `G.conjSkewElemSubgraphs k = ∅` when `|V| < k`). -/
theorem IsConjSkewGain.skewCharpolyCoeff_hermitianAdjMatrix {G : SimpleGraph V}
    {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ) (k : ℕ) :
    (G.hermitianAdjMatrix φ).skewCharpolyCoeff k =
      ∑ U ∈ G.conjSkewElemSubgraphs k,
        (-1 : ℂ) ^ (#U.edges + U.cycleCount) * (2 : ℂ) ^ U.cycleCount *
          (∏ e ∈ U.edges, (G.edgeGainNormSq φ e : ℂ)) *
          (∏ C ∈ U.cycles, (G.cycleGainRe φ C : ℂ)) := by
  classical
  by_cases hk : k ≤ Fintype.card V
  · rw [Matrix.skewCharpolyCoeff_eq_sum_minors _ hk, sum_minors_eq_sum_conjSkewElemRoutings φ k]
    rw [← Finset.sum_fiberwise_of_maps_to (g := toConjSkewElemSubgraph)
      (t := G.conjSkewElemSubgraphs k)
      (fun σ hσ ↦
        mem_conjSkewElemSubgraphs_iff.mpr (isConjSkewElemSubgraph_toConjSkewElemSubgraph hσ))]
    exact Finset.sum_congr rfl fun U hU ↦
      sum_fiber_routingWeight hφ (mem_conjSkewElemSubgraphs_iff.mp hU)
  · have hgt : Fintype.card V < k := Nat.lt_of_not_le hk
    rw [Matrix.skewCharpolyCoeff_of_gt _ hgt]
    symm
    refine Finset.sum_eq_zero fun U hU ↦ False.elim ?_
    have hcard : k ≤ Fintype.card V :=
      (mem_conjSkewElemSubgraphs_iff.mp hU).2.2.2.2.2 ▸ Finset.card_le_univ _
    omega

/-- At `k = 0`, the characteristic polynomial coefficient `a_0(G, φ)` equals `1`. -/
theorem IsConjSkewGain.skewCharpolyCoeff_hermitianAdjMatrix_zero {G : SimpleGraph V}
    {φ : G.Dart → ℂ} (_hφ : G.IsConjSkewGain φ) :
    (G.hermitianAdjMatrix φ).skewCharpolyCoeff 0 = 1 :=
  Matrix.skewCharpolyCoeff_zero _

/-- At `k = 1`, the characteristic polynomial coefficient `a_1(G, φ)` equals `0` since `G` is
loopless. -/
theorem IsConjSkewGain.skewCharpolyCoeff_hermitianAdjMatrix_one {G : SimpleGraph V}
    {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ) :
    (G.hermitianAdjMatrix φ).skewCharpolyCoeff 1 = 0 := by
  rw [hφ.skewCharpolyCoeff_hermitianAdjMatrix 1]
  refine Finset.sum_eq_zero fun U hU ↦ False.elim ?_
  have hU' := mem_conjSkewElemSubgraphs_iff.mp hU
  have hpos : 0 < #(U.edges.biUnion Sym2.toFinset ∪ U.cycles.biUnion conjSkewElemCycleSupport) := by
    rw [hU'.2.2.2.2.2]
    decide
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_union, Finset.mem_biUnion] at hv
  rcases hv with ⟨e, he, _⟩ | ⟨C, hC, _⟩
  · have hsub :
        e.toFinset ⊆ U.edges.biUnion Sym2.toFinset ∪ U.cycles.biUnion conjSkewElemCycleSupport :=
      Finset.subset_union_left.trans' (Finset.subset_biUnion_of_mem Sym2.toFinset he)
    have h2 : e.toFinset.card = 2 :=
      Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (hU'.1 e he))
    have hle := Finset.card_le_card hsub
    rw [h2, hU'.2.2.2.2.2] at hle
    omega
  · obtain ⟨c, hc, rfl⟩ := hU'.2.1 C hC
    have hsub :
        c.supportFinset ⊆ U.edges.biUnion Sym2.toFinset ∪ U.cycles.biUnion
            conjSkewElemCycleSupport := by
      rw [← conjSkewElemCycleSupport_pair_inv c]
      exact Finset.subset_union_right.trans'
        (Finset.subset_biUnion_of_mem conjSkewElemCycleSupport hC)
    have hle := Finset.card_le_card hsub
    rw [hU'.2.2.2.2.2] at hle
    linarith [hc.three_le_card_support]

/-- At `k = 2`, the characteristic polynomial coefficient `a_2(G, φ)` equals
`- ∑ e ∈ G.edgeFinset, |φ(e)|^2`. -/
theorem IsConjSkewGain.skewCharpolyCoeff_hermitianAdjMatrix_two {G : SimpleGraph V}
    {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ) [DecidableRel G.Adj] :
    (G.hermitianAdjMatrix φ).skewCharpolyCoeff 2 =
      -∑ e ∈ G.edgeFinset, (G.edgeGainNormSq φ e : ℂ) := by
  classical
  rw [hφ.skewCharpolyCoeff_hermitianAdjMatrix 2, ← Finset.sum_neg_distrib]
  symm
  refine Finset.sum_nbij (fun e : Sym2 V ↦ ({ edges := {e}, cycles := ∅ } : ConjSkewElemSubgraph V))
    (fun e he ↦ ?_)
    (fun _ _ _ _ hEq ↦ Finset.singleton_injective (congrArg ConjSkewElemSubgraph.edges hEq))
    (fun U hU ↦ ?_) (fun e _ ↦ by simp [ConjSkewElemSubgraph.cycleCount_def])
  · rw [mem_conjSkewElemSubgraphs_iff]
    have he' : e ∈ G.edgeSet := (G.mem_edgeFinset).mp (Finset.mem_coe.mp he)
    refine ⟨fun _ h ↦ (Finset.mem_singleton.mp h).symm ▸ he',
      fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ h₁ _ h₂ hne ↦
        (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)).elim,
      fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ _ _ h ↦ (Finset.notMem_empty _ h).elim, ?_⟩
    simpa using Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet he')
  · have hU' := mem_conjSkewElemSubgraphs_iff.mp (Finset.mem_coe.mp hU)
    have hcyc_empty : U.cycles = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun C hC ↦ by
      obtain ⟨c, hc, rfl⟩ := hU'.2.1 C hC
      have hsub :
          c.supportFinset ⊆ U.edges.biUnion Sym2.toFinset ∪
            U.cycles.biUnion conjSkewElemCycleSupport := by
        rw [← conjSkewElemCycleSupport_pair_inv c]
        exact Finset.subset_union_right.trans'
          (Finset.subset_biUnion_of_mem conjSkewElemCycleSupport hC)
      have hle := Finset.card_le_card hsub
      rw [hU'.2.2.2.2.2] at hle
      linarith [hc.three_le_card_support]
    have hcard_bi : #(U.edges.biUnion Sym2.toFinset) = 2 := by
      simpa [hcyc_empty] using hU'.2.2.2.2.2
    have hpd : (U.edges : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset :=
      fun _ h₁ _ h₂ hne ↦ hU'.2.2.1 h₁ h₂ hne
    have hsum2 : ∑ e ∈ U.edges, #e.toFinset = 2 := by
      rw [← Finset.card_biUnion hpd, hcard_bi]
    have htwo : ∑ e ∈ U.edges, #e.toFinset = 2 * #U.edges := by
      rw [Finset.sum_congr rfl fun e he ↦
        Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (hU'.1 e he)),
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hcard1 : #U.edges = 1 := by omega
    obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hcard1
    refine ⟨e,
      Finset.mem_coe.mpr (G.mem_edgeFinset.mpr (hU'.1 e (he_eq ▸ Finset.mem_singleton_self e))),
      ConjSkewElemSubgraph.ext he_eq.symm hcyc_empty.symm⟩

/-- The finite set of undirected `3`-cycles (triangles) `s(c, c⁻¹)` of `G`. -/
noncomputable def conjSkewTrianglesElem (G : SimpleGraph V) : Finset (Sym2 (Equiv.Perm V)) :=
  (@Finset.filter _ (fun c : Equiv.Perm V ↦ G.IsConjSkewDicycle c ∧ #c.supportFinset = 3)
    (Classical.decPred _) Finset.univ).image (fun c ↦ s(c, c⁻¹))

/-- Definitional unfolding of `SimpleGraph.conjSkewTrianglesElem`. -/
theorem conjSkewTrianglesElem_def (G : SimpleGraph V) :
    G.conjSkewTrianglesElem =
      (@Finset.filter _ (fun c : Equiv.Perm V ↦ G.IsConjSkewDicycle c ∧ #c.supportFinset = 3)
        (Classical.decPred _) Finset.univ).image (fun c ↦ s(c, c⁻¹)) :=
  rfl

/-- Membership characterization for `SimpleGraph.conjSkewTrianglesElem`. -/
@[simp, grind =]
theorem mem_conjSkewTrianglesElem_iff {G : SimpleGraph V} {C : Sym2 (Equiv.Perm V)} :
    C ∈ G.conjSkewTrianglesElem ↔
        ∃ c, G.IsConjSkewDicycle c ∧ #c.supportFinset = 3 ∧ C = s(c, c⁻¹) := by
  simp only [conjSkewTrianglesElem_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact ⟨fun ⟨c, ⟨hc, h3⟩, hEq⟩ ↦ ⟨c, hc, h3, hEq.symm⟩,
    fun ⟨c, hc, h3, hEq⟩ ↦ ⟨c, ⟨hc, h3⟩, hEq.symm⟩⟩

/-- At `k = 3`, the characteristic polynomial coefficient `a_3(G, φ)` equals
`-2 * ∑ C ∈ G.conjSkewTrianglesElem, Re(φ(C))`. -/
theorem IsConjSkewGain.skewCharpolyCoeff_hermitianAdjMatrix_three {G : SimpleGraph V}
    {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ) :
    (G.hermitianAdjMatrix φ).skewCharpolyCoeff 3 =
      -2 * ∑ C ∈ G.conjSkewTrianglesElem, (G.cycleGainRe φ C : ℂ) := by
  classical
  rw [hφ.skewCharpolyCoeff_hermitianAdjMatrix 3, Finset.mul_sum]
  symm
  refine Finset.sum_nbij
    (fun C : Sym2 (Equiv.Perm V) ↦ ({ edges := ∅, cycles := {C} } : ConjSkewElemSubgraph V))
    (fun C hC ↦ ?_)
    (fun _ _ _ _ hEq ↦ Finset.singleton_injective (congrArg ConjSkewElemSubgraph.cycles hEq))
    (fun U hU ↦ ?_) (fun C _ ↦ by simp [ConjSkewElemSubgraph.cycleCount_def])
  · rw [mem_conjSkewElemSubgraphs_iff]
    obtain ⟨c, hc, h3, rfl⟩ := mem_conjSkewTrianglesElem_iff.mp (Finset.mem_coe.mp hC)
    refine ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun C' hC' ↦ ⟨c, hc, Finset.mem_singleton.mp hC'⟩,
      fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ h₁ _ h₂ hne ↦
        (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)).elim,
      fun _ h ↦ (Finset.notMem_empty _ h).elim, ?_⟩
    simpa [conjSkewElemCycleSupport_pair_inv] using h3
  · have hU' := mem_conjSkewElemSubgraphs_iff.mp (Finset.mem_coe.mp hU)
    have hedges_empty : U.edges = ∅ := by
      by_contra hne
      obtain ⟨e, he⟩ := Finset.ne_empty_iff_nonempty.mp hne
      have hsub :
          e.toFinset ⊆ U.edges.biUnion Sym2.toFinset ∪
            U.cycles.biUnion conjSkewElemCycleSupport :=
        Finset.subset_union_left.trans' (Finset.subset_biUnion_of_mem Sym2.toFinset he)
      have hcard_e : e.toFinset.card = 2 :=
        Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (hU'.1 e he))
      have hcompl : ((U.edges.biUnion Sym2.toFinset ∪ U.cycles.biUnion conjSkewElemCycleSupport) \
          e.toFinset).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub, hU'.2.2.2.2.2, hcard_e]
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < #((U.edges.biUnion Sym2.toFinset ∪
        U.cycles.biUnion conjSkewElemCycleSupport) \ e.toFinset))
      obtain ⟨hvU, hve⟩ := Finset.mem_sdiff.mp hv
      rcases Finset.mem_union.mp hvU with hvE | hvC
      · obtain ⟨e', he', hve'⟩ := Finset.mem_biUnion.mp hvE
        have hene : e' ≠ e := fun hEq ↦ hve (hEq ▸ hve')
        have hsub2 :
            e'.toFinset ⊆ U.edges.biUnion Sym2.toFinset ∪
              U.cycles.biUnion conjSkewElemCycleSupport :=
          Finset.subset_union_left.trans' (Finset.subset_biUnion_of_mem Sym2.toFinset he')
        have hdisj : Disjoint e.toFinset e'.toFinset := hU'.2.2.1 he he' hene.symm
        have hcard2 : (e.toFinset ∪ e'.toFinset).card = 4 := by
          rw [Finset.card_union_of_disjoint hdisj, hcard_e,
            Sym2.card_toFinset_of_not_isDiag e' (G.not_isDiag_of_mem_edgeSet (hU'.1 e' he'))]
        have hle := Finset.card_le_card (Finset.union_subset hsub hsub2)
        rw [hcard2, hU'.2.2.2.2.2] at hle
        omega
      · obtain ⟨C, hC, hvC'⟩ := Finset.mem_biUnion.mp hvC
        obtain ⟨c, hc, rfl⟩ := hU'.2.1 C hC
        have hsubC :
            c.supportFinset ⊆ U.edges.biUnion Sym2.toFinset ∪
              U.cycles.biUnion conjSkewElemCycleSupport := by
          rw [← conjSkewElemCycleSupport_pair_inv c]
          exact Finset.subset_union_right.trans'
            (Finset.subset_biUnion_of_mem conjSkewElemCycleSupport hC)
        have hdisj : Disjoint e.toFinset c.supportFinset := by
          simpa [conjSkewElemCycleSupport_pair_inv] using hU'.2.2.2.2.1 he hC
        have hle := Finset.card_le_card (Finset.union_subset hsub hsubC)
        rw [Finset.card_union_of_disjoint hdisj, hcard_e, hU'.2.2.2.2.2] at hle
        linarith [hc.three_le_card_support]
    have hcyc_ne : U.cycles.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hemp
      have hcard0 := hU'.2.2.2.2.2
      simp [hedges_empty, hemp] at hcard0
    obtain ⟨C, hC⟩ := hcyc_ne
    obtain ⟨c, hc, rfl⟩ := hU'.2.1 C hC
    have hsubC :
        c.supportFinset ⊆ U.edges.biUnion Sym2.toFinset ∪
          U.cycles.biUnion conjSkewElemCycleSupport := by
      rw [← conjSkewElemCycleSupport_pair_inv c]
      exact Finset.subset_union_right.trans'
        (Finset.subset_biUnion_of_mem conjSkewElemCycleSupport hC)
    have hleC := Finset.card_le_card hsubC
    rw [hU'.2.2.2.2.2] at hleC
    have h3 : #c.supportFinset = 3 := by linarith [hc.three_le_card_support]
    have hcyc_eq : U.cycles = {s(c, c⁻¹)} := by
      ext C'
      rw [Finset.mem_singleton]
      refine ⟨fun hC' ↦ ?_, fun hEq ↦ hEq ▸ hC⟩
      by_contra hne
      obtain ⟨c', hc', rfl⟩ := hU'.2.1 C' hC'
      have hsubC' :
          c'.supportFinset ⊆ U.edges.biUnion Sym2.toFinset ∪
            U.cycles.biUnion conjSkewElemCycleSupport := by
        rw [← conjSkewElemCycleSupport_pair_inv c']
        exact Finset.subset_union_right.trans'
          (Finset.subset_biUnion_of_mem conjSkewElemCycleSupport hC')
      have hdisj : Disjoint c'.supportFinset c.supportFinset := by
        simpa [conjSkewElemCycleSupport_pair_inv] using hU'.2.2.2.1 hC' hC hne
      have hle := Finset.card_le_card (Finset.union_subset hsubC' hsubC)
      rw [Finset.card_union_of_disjoint hdisj, hU'.2.2.2.2.2] at hle
      linarith [hc'.three_le_card_support, hc.three_le_card_support]
    exact ⟨s(c, c⁻¹), Finset.mem_coe.mpr (mem_conjSkewTrianglesElem_iff.mpr ⟨c, hc, h3, rfl⟩),
      ConjSkewElemSubgraph.ext hedges_empty.symm hcyc_eq.symm⟩

end SachsTheorem

/-! ### Concrete Witnesses on `K₃` -/

section Witnesses

/-- On `K₃`, the balanced non-real gain `witnessBalancedFinThree` gives `a₂ = -12`. -/
theorem skewCharpolyCoeff_two_witnessBalancedFinThree :
    ((completeGraph (Fin 3)).hermitianAdjMatrix witnessBalancedFinThree).skewCharpolyCoeff 2 =
      (-12 : ℂ) := by
  rw [isConjSkewGain_witnessBalancedFinThree.skewCharpolyCoeff_hermitianAdjMatrix_two]
  have he :
      (completeGraph (Fin 3)).edgeFinset =
        {s((0 : Fin 3), 1), s((0 : Fin 3), 2), s((1 : Fin 3), 2)} := by
    decide
  have h01 : s((0 : Fin 3), 1) ∉ ({s((0 : Fin 3), 2), s((1 : Fin 3), 2)} : Finset _) := by
    decide
  have h02 : s((0 : Fin 3), 2) ∉ ({s((1 : Fin 3), 2)} : Finset _) := by decide
  rw [he, Finset.sum_insert h01, Finset.sum_insert h02, Finset.sum_singleton]
  have hn01 : (completeGraph (Fin 3)).edgeGainNormSq witnessBalancedFinThree s(0, 1) = 4 := by
    rw [isConjSkewGain_witnessBalancedFinThree.edgeGainNormSq_mk
      (by decide : (completeGraph (Fin 3)).Adj 0 1)]
    rw [norm_witnessBalancedFinThree]
    norm_num
  have hn02 : (completeGraph (Fin 3)).edgeGainNormSq witnessBalancedFinThree s(0, 2) = 4 := by
    rw [isConjSkewGain_witnessBalancedFinThree.edgeGainNormSq_mk
      (by decide : (completeGraph (Fin 3)).Adj 0 2)]
    rw [norm_witnessBalancedFinThree]
    norm_num
  have hn12 : (completeGraph (Fin 3)).edgeGainNormSq witnessBalancedFinThree s(1, 2) = 4 := by
    rw [isConjSkewGain_witnessBalancedFinThree.edgeGainNormSq_mk
      (by decide : (completeGraph (Fin 3)).Adj 1 2)]
    rw [norm_witnessBalancedFinThree]
    norm_num
  rw [hn01, hn02, hn12]
  norm_num

/-- On `K₃`, the balanced gain `witnessBalancedFinThree` attains `a₃ = -16` (whereas the unbalanced
gain `witnessUnbalancedFinThree` with `Re(8i) = 0` attains `a₃ = 0`). -/
theorem skewCharpolyCoeff_three_witnessBalancedFinThree :
    ((completeGraph (Fin 3)).hermitianAdjMatrix witnessBalancedFinThree).skewCharpolyCoeff 3 =
      (-16 : ℂ) := by
  have hdet :
      ((completeGraph (Fin 3)).hermitianAdjMatrix witnessBalancedFinThree).det = 16 := by
    let H := (completeGraph (Fin 3)).hermitianAdjMatrix witnessBalancedFinThree
    have hH_det : H.det = H 0 1 * H 1 2 * H 2 0 + H 0 2 * H 2 1 * H 1 0 := by
      dsimp [H]
      rw [Matrix.det_fin_three, diag_hermitianAdjMatrix, diag_hermitianAdjMatrix,
        diag_hermitianAdjMatrix]
      ring
    have he01 : H 0 1 = 2 * Complex.I := by
      dsimp [H]
      rw [hermitianAdjMatrix_apply_of_adj _ _ (by decide), witnessBalancedFinThree_zero_one]
    have he10 : H 1 0 = -2 * Complex.I := by
      have hsym := (isConjSkewGain_witnessBalancedFinThree.isHermitian_hermitianAdjMatrix).apply 1 0
      change star (H 0 1) = H 1 0 at hsym; rw [← hsym, he01]; simp
    have he12 : H 1 2 = 2 * Complex.I := by
      dsimp [H]
      rw [hermitianAdjMatrix_apply_of_adj _ _ (by decide), witnessBalancedFinThree_one_two]
    have he21 : H 2 1 = -2 * Complex.I := by
      have hsym := (isConjSkewGain_witnessBalancedFinThree.isHermitian_hermitianAdjMatrix).apply 2 1
      change star (H 1 2) = H 2 1 at hsym; rw [← hsym, he12]; simp
    have he02 : H 0 2 = -2 := by
      dsimp [H]
      rw [hermitianAdjMatrix_apply_of_adj _ _ (by decide), witnessBalancedFinThree_zero_two]
    have he20 : H 2 0 = -2 := by
      have hsym := (isConjSkewGain_witnessBalancedFinThree.isHermitian_hermitianAdjMatrix).apply 2 0
      change star (H 0 2) = H 2 0 at hsym; rw [← hsym, he02]; simp
    rw [hH_det, he01, he12, he20, he02, he21, he10]
    calc 2 * Complex.I * (2 * Complex.I) * (-2) + (-2) * (-2 * Complex.I) * (-2 * Complex.I)
        = (-16 : ℂ) * (Complex.I * Complex.I) := by ring
      _ = 16 := by rw [Complex.I_mul_I]; ring
  rw [Matrix.skewCharpolyCoeff_of_le _ (by decide), Fintype.card_fin, Nat.sub_self]
  have hdet_sign := Matrix.det_eq_sign_charpoly_coeff
    ((completeGraph (Fin 3)).hermitianAdjMatrix witnessBalancedFinThree)
  rw [Fintype.card_fin, hdet] at hdet_sign
  norm_num at hdet_sign
  linear_combination hdet_sign

/-- On `K₃`, the unbalanced gain `witnessUnbalancedFinThree` (whose `3`-cycle gain is `8i`) has
vanishing constant term `a₃ = 0`. -/
theorem skewCharpolyCoeff_three_witnessUnbalancedFinThree :
    ((completeGraph (Fin 3)).hermitianAdjMatrix witnessUnbalancedFinThree).skewCharpolyCoeff 3 =
      (0 : ℂ) := by
  have hdet :
      ((completeGraph (Fin 3)).hermitianAdjMatrix witnessUnbalancedFinThree).det = 0 := by
    let H := (completeGraph (Fin 3)).hermitianAdjMatrix witnessUnbalancedFinThree
    have hH_det : H.det = H 0 1 * H 1 2 * H 2 0 + H 0 2 * H 2 1 * H 1 0 := by
      dsimp [H]
      rw [Matrix.det_fin_three, diag_hermitianAdjMatrix, diag_hermitianAdjMatrix,
        diag_hermitianAdjMatrix]
      ring
    have he01 : H 0 1 = 2 * Complex.I := by
      dsimp [H]
      rw [hermitianAdjMatrix_apply_of_adj _ _ (by decide),
        witnessUnbalancedFinThree_of_lt (by decide)]
    have he12 : H 1 2 = 2 * Complex.I := by
      dsimp [H]
      rw [hermitianAdjMatrix_apply_of_adj _ _ (by decide),
        witnessUnbalancedFinThree_of_lt (by decide)]
    have he20 : H 2 0 = -2 * Complex.I := by
      dsimp [H]
      rw [hermitianAdjMatrix_apply_of_adj _ _ (by decide),
        witnessUnbalancedFinThree_of_not_lt (by decide)]
    have he10 : H 1 0 = -2 * Complex.I := by
      dsimp [H]
      rw [hermitianAdjMatrix_apply_of_adj _ _ (by decide),
        witnessUnbalancedFinThree_of_not_lt (by decide)]
    have he21 : H 2 1 = -2 * Complex.I := by
      dsimp [H]
      rw [hermitianAdjMatrix_apply_of_adj _ _ (by decide),
        witnessUnbalancedFinThree_of_not_lt (by decide)]
    have he02 : H 0 2 = 2 * Complex.I := by
      dsimp [H]
      rw [hermitianAdjMatrix_apply_of_adj _ _ (by decide),
        witnessUnbalancedFinThree_of_lt (by decide)]
    rw [hH_det, he01, he12, he20, he02, he21, he10]
    ring
  rw [Matrix.skewCharpolyCoeff_of_le _ (by decide), Fintype.card_fin, Nat.sub_self]
  have hdet_sign := Matrix.det_eq_sign_charpoly_coeff
    ((completeGraph (Fin 3)).hermitianAdjMatrix witnessUnbalancedFinThree)
  rw [Fintype.card_fin, hdet] at hdet_sign
  norm_num at hdet_sign
  exact hdet_sign

end Witnesses

end SimpleGraph
