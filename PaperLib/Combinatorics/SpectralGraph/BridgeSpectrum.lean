module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import TauCeti.Combinatorics.SimpleGraph.Charpoly.Sum

/-!
# Adjacency Eigenspaces, Bipartite Spectral Symmetry, and Bridge-Join Characteristic Polynomials

This module develops reusable spectral graph theory on top of
`PaperLib.Combinatorics.SimpleGraph.Spectrum` and Mathlib's `SimpleGraph.Coloring`,
`SimpleGraph.Colorable`, `SimpleGraph.IsTree`, and `SimpleGraph.sum` APIs:

1. **Adjacency eigenspaces and spectrum multisets**: `SimpleGraph.eigenspace`,
   `SimpleGraph.spectrumMultiset`, `SimpleGraph.eigenvalueMultiplicity`, isomorphism invariance,
   equality of geometric and algebraic multiplicities, eigenvector characterization of spectral
   membership, and elementary characteristic polynomials for empty, single-vertex, `pathGraph 2`,
   and disjoint-sum graphs.
2. **Bipartite spectral symmetry**: for canonical `Bool`-colorings `c : G.Coloring Bool` and
   `G.Colorable 2`, the sign-flip involution `SimpleGraph.Coloring.bipartiteSignVec` anticommutes
   with `G.adjMatrix ℝ`, inducing `G.eigenspace θ ≃ₗ[ℝ] G.eigenspace (-θ)` and proving symmetric
   eigenvalue multiplicities.
3. **Bridge joins and Cvetković–Doob–Sachs recurrence**: joining `G` and `H` by a single bridge
   edge between `a` and `b` gives `SimpleGraph.bridgeJoin G H a b`, preserving trees and
   `2`-colorability, with exact vertex degrees and the characteristic polynomial identity
   `χ(bridgeJoin G H a b) = χ(G) χ(H) - χ(G - a) χ(H - b)` over any commutative ring `R`.
4. **Concrete witnesses**: `bridgeJoin` of two single-vertex graphs is isomorphic to `pathGraph 2`
   with characteristic polynomial `X ^ 2 - 1`; `pathGraph 2` is `2`-colorable with symmetric
   eigenvalues `±1`; `K₃` (`⊤ : SimpleGraph (Fin 3)`) is not `2`-colorable and fails spectral
   symmetry (`2` has multiplicity `1` while `-2` has multiplicity `0`).

## Main declarations

- **Eigenspaces & spectrum multiset**: `SimpleGraph.eigenspace`, `SimpleGraph.mem_eigenspace_iff`,
  `SimpleGraph.mem_eigenspace_iff_sum_neighborFinset`, `SimpleGraph.Iso.mem_eigenspace_comp_iff`,
  `SimpleGraph.Iso.eigenspaceLinearEquiv`, `SimpleGraph.spectrumMultiset`,
  `SimpleGraph.spectrumMultiset_eq_map_adjEigenvalues`, `SimpleGraph.eigenvalueMultiplicity`,
  `SimpleGraph.count_spectrumMultiset_eq_eigenvalueMultiplicity`,
  `SimpleGraph.Iso.spectrumMultiset_eq`, `SimpleGraph.Iso.eigenvalueMultiplicity_eq`,
  `SimpleGraph.finrank_eigenspace_eq_eigenvalueMultiplicity`,
  `SimpleGraph.mem_spectrumMultiset_iff_exists_eigenvector`.
- **Elementary characteristic polynomials**: `SimpleGraph.charpoly_adjMatrix_of_isEmpty`,
  `SimpleGraph.charpoly_adjMatrix_of_unique`, `SimpleGraph.charpoly_adjMatrix_pathGraph_two`,
  `SimpleGraph.charpoly_adjMatrix_sum`.
- **Bipartite spectral symmetry**: `SimpleGraph.Coloring.bipartiteSign`,
  `SimpleGraph.Coloring.bipartiteSignVec`, `SimpleGraph.Coloring.adjMatrix_mulVec_bipartiteSignVec`,
  `SimpleGraph.Coloring.bipartiteSignVec_mem_eigenspace_neg_iff`,
  `SimpleGraph.Coloring.eigenspaceEquivNeg`, `SimpleGraph.Coloring.eigenvalueMultiplicity_neg`,
  `SimpleGraph.Colorable.eigenvalueMultiplicity_neg`,
  `SimpleGraph.Colorable.neg_mem_spectrumMultiset_iff`,
  `SimpleGraph.Colorable.spectrumMultiset_map_neg`.
- **Bridge join & Cvetković–Doob–Sachs recurrence**: `SimpleGraph.bridgeJoin`,
  `SimpleGraph.bridgeJoinSymmIso`, `SimpleGraph.Iso.bridgeJoin`,
  `SimpleGraph.bridgeJoin_isTree`, `SimpleGraph.bridgeJoinColoringBool`,
  `SimpleGraph.bridgeJoin_colorable_two`, `SimpleGraph.degree_bridgeJoin_inl`,
  `SimpleGraph.degree_bridgeJoin_inr`, `SimpleGraph.charpoly_adjMatrix_bridgeJoin`,
  `SimpleGraph.Iso.charpoly_adjMatrix_eq_of_bridgeJoin`.
- **Concrete witnesses**: `SimpleGraph.bridgeJoinBotUnitIsoPathGraphTwo`,
  `SimpleGraph.charpoly_adjMatrix_bridgeJoin_bot_unit`, `SimpleGraph.colorable_two_pathGraph_two`,
  `SimpleGraph.not_colorable_two_top_fin_three`, `SimpleGraph.charpoly_adjMatrix_top_fin_three`,
  `SimpleGraph.two_mem_spectrumMultiset_top_fin_three`,
  `SimpleGraph.neg_two_notMem_spectrumMultiset_top_fin_three`.

## References

* Ahmet Batal, *A characterization of always solvable trees in the Lights Out game using the
  activation types of vertices*, arXiv:2008.08541 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Adjacency Eigenspaces, Spectrum Multiset, and Elementary Characteristic Polynomials -/

section EigenspaceAndSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The real adjacency eigenspace of a finite simple graph `G` for eigenvalue `θ : ℝ`, defined as
the kernel of `(G.adjMatrix ℝ).toLin' - θ • LinearMap.id`. -/
noncomputable def eigenspace (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) :
    Submodule ℝ (V → ℝ) :=
  LinearMap.ker ((G.adjMatrix ℝ).toLin' - θ • LinearMap.id)

/-- Definitional expansion of `SimpleGraph.eigenspace`. -/
theorem eigenspace_def (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) :
    G.eigenspace θ = LinearMap.ker ((G.adjMatrix ℝ).toLin' - θ • LinearMap.id) := by rfl

/-- A vector `v : V → ℝ` lies in `G.eigenspace θ` if and only if `G.adjMatrix ℝ *ᵥ v = θ • v`. -/
@[simp, grind =]
theorem mem_eigenspace_iff (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) (v : V → ℝ) :
    v ∈ G.eigenspace θ ↔ G.adjMatrix ℝ *ᵥ v = θ • v := by
  simp [eigenspace_def, LinearMap.mem_ker, sub_eq_zero]

/-- Coordinatewise characterization of `G.eigenspace θ`: at every vertex `a`, the sum of `v` over
`G.neighborFinset a` equals `θ * v a`. -/
theorem mem_eigenspace_iff_sum_neighborFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : ℝ) (v : V → ℝ) :
    v ∈ G.eigenspace θ ↔ ∀ a, ∑ b ∈ G.neighborFinset a, v b = θ * v a := by
  rw [mem_eigenspace_iff, funext_iff]; simp [adjMatrix_mulVec_apply]

/-- The real adjacency spectrum of a finite simple graph `G`, recorded as the multiset of real
roots of `(G.adjMatrix ℝ).charpoly`. -/
noncomputable def spectrumMultiset (G : SimpleGraph V) [DecidableRel G.Adj] : Multiset ℝ :=
  ((G.adjMatrix ℝ).charpoly).roots

/-- Definitional expansion of `SimpleGraph.spectrumMultiset`. -/
theorem spectrumMultiset_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.spectrumMultiset = ((G.adjMatrix ℝ).charpoly).roots := by rfl

/-- `G.spectrumMultiset` coincides with the multiset of ordered real Hermitian eigenvalues
`G.adjEigenvalues`. -/
theorem spectrumMultiset_eq_map_adjEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.spectrumMultiset = Multiset.map G.adjEigenvalues Finset.univ.val :=
  G.roots_charpoly_adjMatrix_real

/-- The total cardinality (with multiplicity) of `G.spectrumMultiset` equals `Fintype.card V`. -/
@[simp, grind =]
theorem card_spectrumMultiset (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.spectrumMultiset.card = Fintype.card V := by
  rw [spectrumMultiset_eq_map_adjEigenvalues, Multiset.card_map]; simp

/-- A real number `θ` lies in `G.spectrumMultiset` if and only if it is a root of
`(G.adjMatrix ℝ).charpoly`. -/
theorem mem_spectrumMultiset_iff_eval_charpoly_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : ℝ) :
    θ ∈ G.spectrumMultiset ↔ ((G.adjMatrix ℝ).charpoly).eval θ = 0 := by
  rw [spectrumMultiset_def, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    Polynomial.IsRoot.def]

/-- The algebraic multiplicity of `θ : ℝ` as an adjacency eigenvalue of a finite simple graph `G`.
-/
noncomputable def eigenvalueMultiplicity (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) : ℕ :=
  G.spectrumMultiset.count θ

/-- Definitional expansion of `SimpleGraph.eigenvalueMultiplicity`. -/
theorem eigenvalueMultiplicity_def (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) :
    G.eigenvalueMultiplicity θ = G.spectrumMultiset.count θ := by rfl

/-- Counting `θ` in `G.spectrumMultiset` recovers `G.eigenvalueMultiplicity θ`. -/
@[simp, grind =]
theorem count_spectrumMultiset_eq_eigenvalueMultiplicity (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : ℝ) :
    G.spectrumMultiset.count θ = G.eigenvalueMultiplicity θ := by rfl

/-- `G.eigenvalueMultiplicity θ` equals the number of indices `i` with `G.adjEigenvalues i = θ`. -/
theorem eigenvalueMultiplicity_eq_card_filter_adjEigenvalues (G : SimpleGraph V)
    [DecidableRel G.Adj] (θ : ℝ) :
    G.eigenvalueMultiplicity θ = (Finset.univ.filter fun i ↦ G.adjEigenvalues i = θ).card := by
  rw [eigenvalueMultiplicity_def, spectrumMultiset_eq_map_adjEigenvalues, Multiset.count_map]
  simpa [Finset.card_def, Finset.filter_val] using
    congrArg Multiset.card (Multiset.filter_congr (p := fun i ↦ θ = G.adjEigenvalues i)
      (q := fun i ↦ G.adjEigenvalues i = θ) fun _ _ ↦ eq_comm)

section IsoSpectral

variable {W : Type*} [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Pulling back a vector along a graph isomorphism `e : G ≃g H` preserves adjacency eigenspaces. -/
theorem Iso.mem_eigenspace_comp_iff (e : G ≃g H) (θ : ℝ) (v : W → ℝ) :
    v ∘ e ∈ G.eigenspace θ ↔ v ∈ H.eigenspace θ := by
  rw [mem_eigenspace_iff_sum_neighborFinset, mem_eigenspace_iff_sum_neighborFinset]
  have hsum (a : V) :
      ∑ b ∈ G.neighborFinset a, v (e b) = ∑ c ∈ H.neighborFinset (e a), v c :=
    Finset.sum_equiv e.toEquiv (fun i ↦ by simp [e.map_rel_iff]) fun _ _ ↦ rfl
  simp_rw [Function.comp_apply, hsum]
  exact (e.surjective.forall (p := fun y ↦ ∑ c ∈ H.neighborFinset y, v c = θ * v y)).symm

/-- A graph isomorphism `e : G ≃g H` induces an explicit linear equivalence
`G.eigenspace θ ≃ₗ[ℝ] H.eigenspace θ` by transport along `e.symm`. -/
noncomputable def Iso.eigenspaceLinearEquiv (e : G ≃g H) (θ : ℝ) :
    G.eigenspace θ ≃ₗ[ℝ] H.eigenspace θ where
  toFun u := ⟨u.val ∘ e.symm, (e.symm.mem_eigenspace_comp_iff θ u.val).mpr u.property⟩
  invFun v := ⟨v.val ∘ e, (e.mem_eigenspace_comp_iff θ v.val).mpr v.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv u := Subtype.ext (funext fun a ↦ by simp)
  right_inv v := Subtype.ext (funext fun w ↦ by simp)

@[simp, grind =]
theorem Iso.eigenspaceLinearEquiv_apply (e : G ≃g H) (θ : ℝ) (u : G.eigenspace θ) (w : W) :
    (e.eigenspaceLinearEquiv θ u : W → ℝ) w = u.val (e.symm w) := by rfl

@[simp, grind =]
theorem Iso.eigenspaceLinearEquiv_symm_apply (e : G ≃g H) (θ : ℝ) (v : H.eigenspace θ) (a : V) :
    ((e.eigenspaceLinearEquiv θ).symm v : V → ℝ) a = v.val (e a) := by rfl

/-- Isomorphic finite simple graphs have equal real adjacency spectrum multisets. -/
theorem Iso.spectrumMultiset_eq (e : G ≃g H) : G.spectrumMultiset = H.spectrumMultiset := by
  rw [spectrumMultiset_def, spectrumMultiset_def, e.charpoly_adjMatrix_eq ℝ]

/-- Isomorphic finite simple graphs have equal eigenvalue multiplicities at every `θ : ℝ`. -/
theorem Iso.eigenvalueMultiplicity_eq (e : G ≃g H) (θ : ℝ) :
    G.eigenvalueMultiplicity θ = H.eigenvalueMultiplicity θ := by
  rw [eigenvalueMultiplicity_def, eigenvalueMultiplicity_def, e.spectrumMultiset_eq]

end IsoSpectral

private noncomputable def eigenspaceEquivEuclideanEigenspace (G : SimpleGraph V)
    [DecidableRel G.Adj] (θ : ℝ) :
    G.eigenspace θ ≃ₗ[ℝ]
      Module.End.eigenspace (Matrix.toEuclideanLin (G.adjMatrix ℝ)) θ where
  toFun u := ⟨WithLp.toLp 2 u.val, by
    rw [Module.End.mem_eigenspace_iff]
    have hu := (G.mem_eigenspace_iff θ u.val).mp u.property
    exact WithLp.ofLp_injective 2 (by simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hu)⟩
  invFun w := ⟨w.val.ofLp, by
    rw [mem_eigenspace_iff]
    have hw := congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.mp w.property)
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hw⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- Because `G.adjMatrix ℝ` is real symmetric, the geometric multiplicity
`Module.finrank ℝ (G.eigenspace θ)` coincides with the algebraic multiplicity
`G.eigenvalueMultiplicity θ`. -/
theorem finrank_eigenspace_eq_eigenvalueMultiplicity (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : ℝ) :
    Module.finrank ℝ (G.eigenspace θ) = G.eigenvalueMultiplicity θ := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_adjMatrix_real
  have hcard := hT.card_filter_eigenvalues_eq (finrank_euclideanSpace (𝕜 := ℝ) (ι := V)) θ
  rw [(eigenspaceEquivEuclideanEigenspace G θ).finrank_eq, ← hcard,
    eigenvalueMultiplicity_eq_card_filter_adjEigenvalues]
  simp [adjEigenvalues_def, Matrix.IsHermitian.eigenvalues₀]

/-- `θ` belongs to `G.spectrumMultiset` if and only if its eigenvalue multiplicity is positive. -/
theorem mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity (G : SimpleGraph V)
    [DecidableRel G.Adj] (θ : ℝ) :
    θ ∈ G.spectrumMultiset ↔ 0 < G.eigenvalueMultiplicity θ := by
  rw [eigenvalueMultiplicity_def, Multiset.count_pos]

/-- A real number `θ` lies in `G.spectrumMultiset` if and only if `G` admits a nonzero real
eigenvector for `θ`. -/
theorem mem_spectrumMultiset_iff_exists_eigenvector (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : ℝ) :
    θ ∈ G.spectrumMultiset ↔ ∃ v : V → ℝ, v ≠ 0 ∧ v ∈ G.eigenspace θ := by
  rw [mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity,
    ← finrank_eigenspace_eq_eigenvalueMultiplicity, Module.finrank_pos_iff,
    Submodule.nontrivial_iff_ne_bot, Submodule.ne_bot_iff]
  exact ⟨fun ⟨v, hv, hne⟩ ↦ ⟨v, hne, hv⟩, fun ⟨v, hne, hv⟩ ↦ ⟨v, hv, hne⟩⟩

end EigenspaceAndSpectrum

section ElementaryCharpoly

/-- Over any commutative ring `R`, the monic adjacency characteristic polynomial of a graph on an
empty vertex type equals `1`. -/
theorem charpoly_adjMatrix_of_isEmpty {V : Type*} [Fintype V] [DecidableEq V] [IsEmpty V]
    (G : SimpleGraph V) (R : Type*) [CommRing R] [DecidableRel G.Adj] :
    (G.adjMatrix R).charpoly = 1 :=
  Matrix.charpoly_isEmpty

/-- Over any commutative ring `R`, the monic adjacency characteristic polynomial of any simple
graph on a single-vertex (`Unique`) type equals `X`. -/
@[simp]
theorem charpoly_adjMatrix_of_unique {V : Type*} [Fintype V] [DecidableEq V] [Unique V]
    (G : SimpleGraph V) (R : Type*) [CommRing R] [DecidableRel G.Adj] :
    (G.adjMatrix R).charpoly = Polynomial.X := by
  have hzero : G.adjMatrix R = 0 := by
    ext i j; cases Subsingleton.elim i j; simp [adjMatrix_apply]
  rw [hzero, Matrix.charpoly_zero, Fintype.card_unique, pow_one]

/-- Over any commutative ring `R`, the monic adjacency characteristic polynomial of `pathGraph 2`
equals `X ^ 2 - 1`. -/
theorem charpoly_adjMatrix_pathGraph_two (R : Type*) [CommRing R] :
    ((pathGraph 2).adjMatrix R).charpoly = Polynomial.X ^ 2 - 1 := by
  rw [charpoly_adjMatrix_pathGraph_add_two R 0, charpoly_adjMatrix_pathGraph_one,
    charpoly_adjMatrix_pathGraph_zero]
  ring

end ElementaryCharpoly

/-! ### 2. Bipartite Spectral Symmetry -/

section BipartiteSymmetry

namespace Coloring

variable {V : Type*} {G : SimpleGraph V}

/-- The `±1` vertex sign assigned by a canonical `Bool`-coloring `c : G.Coloring Bool`: `1` on
`true`-colored vertices and `-1` on `false`-colored vertices. -/
def bipartiteSign (c : G.Coloring Bool) (v : V) : ℝ :=
  if c v then 1 else -1

/-- Definitional expansion of `SimpleGraph.Coloring.bipartiteSign`. -/
theorem bipartiteSign_def (c : G.Coloring Bool) (v : V) :
    c.bipartiteSign v = if c v then 1 else -1 := by rfl

@[simp]
theorem bipartiteSign_true (c : G.Coloring Bool) {v : V} (hv : c v = true) :
    c.bipartiteSign v = 1 := by simp [bipartiteSign_def, hv]

@[simp]
theorem bipartiteSign_false (c : G.Coloring Bool) {v : V} (hv : c v = false) :
    c.bipartiteSign v = -1 := by simp [bipartiteSign_def, hv]

@[simp, grind =]
theorem bipartiteSign_mul_self (c : G.Coloring Bool) (v : V) :
    c.bipartiteSign v * c.bipartiteSign v = 1 := by cases h : c v <;> simp [h]

@[simp, grind =]
theorem bipartiteSign_sq (c : G.Coloring Bool) (v : V) :
    c.bipartiteSign v ^ 2 = 1 := by rw [sq, bipartiteSign_mul_self]

/-- Adjacent vertices in a `Bool`-colored graph carry opposite signs under `bipartiteSign`. -/
theorem bipartiteSign_of_adj (c : G.Coloring Bool) {u v : V} (h : G.Adj u v) :
    c.bipartiteSign v = -c.bipartiteSign u := by
  have hne : c u ≠ c v := c.valid h
  cases hu : c u <;> cases hv : c v <;> simp_all

/-- `bipartiteSign` takes only nonzero values (`±1`). -/
theorem bipartiteSign_ne_zero (c : G.Coloring Bool) (v : V) : c.bipartiteSign v ≠ 0 := by
  cases h : c v <;> simp [h]

/-- The diagonal `±1` sign-flip linear involution on `V → ℝ` induced by a `Bool`-coloring
`c : G.Coloring Bool`. -/
def bipartiteSignVec (c : G.Coloring Bool) : (V → ℝ) ≃ₗ[ℝ] (V → ℝ) where
  toFun v a := c.bipartiteSign a * v a
  invFun v a := c.bipartiteSign a * v a
  map_add' _ _ := funext fun _ ↦ by simp [mul_add]
  map_smul' _ _ := funext fun _ ↦ by simp [mul_left_comm]
  left_inv _ := funext fun _ ↦ by simp [← mul_assoc]
  right_inv _ := funext fun _ ↦ by simp [← mul_assoc]

@[simp, grind =]
theorem bipartiteSignVec_apply (c : G.Coloring Bool) (v : V → ℝ) (a : V) :
    c.bipartiteSignVec v a = c.bipartiteSign a * v a := by rfl

@[simp, grind =]
theorem bipartiteSignVec_symm (c : G.Coloring Bool) :
    c.bipartiteSignVec.symm = c.bipartiteSignVec := by rfl

/-- `c.bipartiteSignVec` is an involution on `V → ℝ`. -/
theorem bipartiteSignVec_involutive (c : G.Coloring Bool) :
    Function.Involutive c.bipartiteSignVec :=
  c.bipartiteSignVec.left_inv

@[simp]
theorem bipartiteSignVec_bipartiteSignVec (c : G.Coloring Bool) (v : V → ℝ) :
    c.bipartiteSignVec (c.bipartiteSignVec v) = v :=
  c.bipartiteSignVec.left_inv v

/-- The sign-flip involution `c.bipartiteSignVec` preserves the standard dot product on `V → ℝ`. -/
theorem dotProduct_bipartiteSignVec [Fintype V] (c : G.Coloring Bool) (u v : V → ℝ) :
    c.bipartiteSignVec u ⬝ᵥ c.bipartiteSignVec v = u ⬝ᵥ v := by
  simp only [dotProduct, bipartiteSignVec_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  calc
    c.bipartiteSign a * u a * (c.bipartiteSign a * v a)
        = (c.bipartiteSign a * c.bipartiteSign a) * (u a * v a) := by ring
    _ = u a * v a := by rw [bipartiteSign_mul_self, one_mul]

/-- The sign-flip involution `c.bipartiteSignVec` anticommutes with `G.adjMatrix ℝ`. -/
theorem adjMatrix_mulVec_bipartiteSignVec [Fintype V] [DecidableRel G.Adj]
    (c : G.Coloring Bool) (v : V → ℝ) :
    G.adjMatrix ℝ *ᵥ c.bipartiteSignVec v = -c.bipartiteSignVec (G.adjMatrix ℝ *ᵥ v) := by
  ext a
  simp only [adjMatrix_mulVec_apply, Pi.neg_apply, bipartiteSignVec_apply, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hab : G.Adj a b := by simpa using hb
  rw [c.bipartiteSign_of_adj hab]; ring

section FiniteEigenspace

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- `c.bipartiteSignVec v` is a `(-θ)`-eigenvector of `G` if and only if `v` is a `θ`-eigenvector
of `G`. -/
theorem bipartiteSignVec_mem_eigenspace_neg_iff (c : G.Coloring Bool) (θ : ℝ) (v : V → ℝ) :
    c.bipartiteSignVec v ∈ G.eigenspace (-θ) ↔ v ∈ G.eigenspace θ := by
  rw [mem_eigenspace_iff, mem_eigenspace_iff, c.adjMatrix_mulVec_bipartiteSignVec, neg_smul]
  refine ⟨fun h ↦ c.bipartiteSignVec.injective ?_, fun h ↦ by rw [h, map_smul]⟩
  simpa [map_smul] using neg_inj.mp h

/-- A `Bool`-coloring `c : G.Coloring Bool` induces an explicit linear equivalence
`G.eigenspace θ ≃ₗ[ℝ] G.eigenspace (-θ)` via `c.bipartiteSignVec`. -/
noncomputable def eigenspaceEquivNeg (c : G.Coloring Bool) (θ : ℝ) :
    G.eigenspace θ ≃ₗ[ℝ] G.eigenspace (-θ) where
  toFun u := ⟨c.bipartiteSignVec u.val,
      (c.bipartiteSignVec_mem_eigenspace_neg_iff θ u.val).mpr u.property⟩
  invFun w := ⟨c.bipartiteSignVec w.val, by
    simpa using (c.bipartiteSignVec_mem_eigenspace_neg_iff (-θ) w.val).mpr (by simp [w.property])⟩
  map_add' _ _ := Subtype.ext (map_add c.bipartiteSignVec _ _)
  map_smul' r u := Subtype.ext (map_smul c.bipartiteSignVec r u.val)
  left_inv u := Subtype.ext (c.bipartiteSignVec_bipartiteSignVec u.val)
  right_inv w := Subtype.ext (c.bipartiteSignVec_bipartiteSignVec w.val)

@[simp, grind =]
theorem eigenspaceEquivNeg_apply (c : G.Coloring Bool) (θ : ℝ) (u : G.eigenspace θ) :
    (c.eigenspaceEquivNeg θ u : V → ℝ) = c.bipartiteSignVec u.val := by rfl

@[simp, grind =]
theorem eigenspaceEquivNeg_symm_apply (c : G.Coloring Bool) (θ : ℝ) (w : G.eigenspace (-θ)) :
    ((c.eigenspaceEquivNeg θ).symm w : V → ℝ) = c.bipartiteSignVec w.val := by rfl

/-- Every `Bool`-colored finite simple graph has symmetric real adjacency eigenvalue
multiplicities: `G.eigenvalueMultiplicity (-θ) = G.eigenvalueMultiplicity θ`. -/
theorem eigenvalueMultiplicity_neg (c : G.Coloring Bool) (θ : ℝ) :
    G.eigenvalueMultiplicity (-θ) = G.eigenvalueMultiplicity θ := by
  rw [← G.finrank_eigenspace_eq_eigenvalueMultiplicity (-θ),
    ← G.finrank_eigenspace_eq_eigenvalueMultiplicity θ]
  exact (c.eigenspaceEquivNeg θ).finrank_eq.symm

end FiniteEigenspace

end Coloring

namespace Colorable

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every `2`-colorable (bipartite) finite simple graph has symmetric real adjacency eigenvalue
multiplicities: `G.eigenvalueMultiplicity (-θ) = G.eigenvalueMultiplicity θ`. -/
theorem eigenvalueMultiplicity_neg (hG : G.Colorable 2) (θ : ℝ) :
    G.eigenvalueMultiplicity (-θ) = G.eigenvalueMultiplicity θ := by
  obtain ⟨c⟩ := hG
  exact (G.recolorOfEquiv finTwoEquiv c).eigenvalueMultiplicity_neg θ

/-- In any `2`-colorable finite simple graph, `-θ` belongs to `G.spectrumMultiset` if and only if
`θ` does. -/
theorem neg_mem_spectrumMultiset_iff (hG : G.Colorable 2) (θ : ℝ) :
    -θ ∈ G.spectrumMultiset ↔ θ ∈ G.spectrumMultiset := by
  rw [mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity,
    mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity, hG.eigenvalueMultiplicity_neg]

/-- The real adjacency spectrum multiset of a `2`-colorable finite simple graph is invariant under
negation. -/
theorem spectrumMultiset_map_neg (hG : G.Colorable 2) :
    G.spectrumMultiset.map Neg.neg = G.spectrumMultiset := by
  ext θ
  have hcount := Multiset.count_map_eq_count' Neg.neg G.spectrumMultiset neg_injective (-θ)
  rw [neg_neg] at hcount
  rw [hcount, count_spectrumMultiset_eq_eigenvalueMultiplicity,
    count_spectrumMultiset_eq_eigenvalueMultiplicity, hG.eigenvalueMultiplicity_neg]

end Colorable

end BipartiteSymmetry

/-! ### 3. Bridge Join and Cvetković–Doob–Sachs Characteristic Polynomial Recurrence -/

section BridgeJoin

variable {V W : Type*}

/-- The bridge join `bridgeJoin G H a b` on `V ⊕ W`, obtained from the disjoint union `G ⊕g H` by
adding a single bridge edge between `.inl a` and `.inr b`. -/
def bridgeJoin (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W) : SimpleGraph (V ⊕ W) :=
  (G ⊕g H) ⊔ edge (.inl a) (.inr b)

/-- Definitional expansion of `SimpleGraph.bridgeJoin`. -/
theorem bridgeJoin_def (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W) :
    bridgeJoin G H a b = (G ⊕g H) ⊔ edge (.inl a) (.inr b) := by rfl

/-- Decidability of adjacency in `bridgeJoin G H a b`. -/
instance instDecidableRelBridgeJoinAdj [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {a : V} {b : W} : DecidableRel (bridgeJoin G H a b).Adj := by
  rw [bridgeJoin_def]; infer_instance

section BridgeJoinBasic

variable (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W)

@[simp, grind =]
theorem bridgeJoin_adj_inl_inl (u v : V) :
    (bridgeJoin G H a b).Adj (.inl u) (.inl v) ↔ G.Adj u v := by simp [bridgeJoin_def, edge_adj]

@[simp, grind =]
theorem bridgeJoin_adj_inr_inr (w z : W) :
    (bridgeJoin G H a b).Adj (.inr w) (.inr z) ↔ H.Adj w z := by simp [bridgeJoin_def, edge_adj]

@[simp, grind =]
theorem bridgeJoin_adj_inl_inr (u : V) (w : W) :
    (bridgeJoin G H a b).Adj (.inl u) (.inr w) ↔ u = a ∧ w = b := by
  simp [bridgeJoin_def, edge_adj]

@[simp, grind =]
theorem bridgeJoin_adj_inr_inl (w : W) (u : V) :
    (bridgeJoin G H a b).Adj (.inr w) (.inl u) ↔ u = a ∧ w = b := by
  simp [bridgeJoin_def, edge_adj, and_comm]

/-- Symmetry isomorphism `bridgeJoin G H a b ≃g bridgeJoin H G b a` swapping the two summands. -/
def bridgeJoinSymmIso : bridgeJoin G H a b ≃g bridgeJoin H G b a where
  toEquiv := Equiv.sumComm V W
  map_rel_iff' {x y} := by rcases x with u | w <;> rcases y with v | z <;> simp [and_comm]

@[simp, grind =]
theorem bridgeJoinSymmIso_apply_inl (u : V) :
    bridgeJoinSymmIso G H a b (.inl u) = .inr u := by rfl

@[simp, grind =]
theorem bridgeJoinSymmIso_apply_inr (w : W) :
    bridgeJoinSymmIso G H a b (.inr w) = .inl w := by rfl

@[simp, grind =]
theorem bridgeJoinSymmIso_symm_apply_inl (w : W) :
    (bridgeJoinSymmIso G H a b).symm (.inl w) = .inr w := by rfl

@[simp, grind =]
theorem bridgeJoinSymmIso_symm_apply_inr (u : V) :
    (bridgeJoinSymmIso G H a b).symm (.inr u) = .inl u := by rfl

end BridgeJoinBasic

section BridgeJoinIso

variable {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
  {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}

/-- Functorial graph isomorphism `bridgeJoin G₁ H₁ a b ≃g bridgeJoin G₂ H₂ (eG a) (eH b)` induced
by factor isomorphisms `eG : G₁ ≃g G₂` and `eH : H₁ ≃g H₂`. -/
def Iso.bridgeJoin (eG : G₁ ≃g G₂) (eH : H₁ ≃g H₂) (a : V₁) (b : W₁) :
    SimpleGraph.bridgeJoin G₁ H₁ a b ≃g SimpleGraph.bridgeJoin G₂ H₂ (eG a) (eH b) where
  toEquiv := Equiv.sumCongr eG.toEquiv eH.toEquiv
  map_rel_iff' {x y} := by
    rcases x with u | w <;> rcases y with v | z <;> simp [eG.map_rel_iff, eH.map_rel_iff]

@[simp, grind =]
theorem Iso.bridgeJoin_apply_inl (eG : G₁ ≃g G₂) (eH : H₁ ≃g H₂) (a : V₁) (b : W₁) (u : V₁) :
    eG.bridgeJoin eH a b (.inl u) = .inl (eG u) := by rfl

@[simp, grind =]
theorem Iso.bridgeJoin_apply_inr (eG : G₁ ≃g G₂) (eH : H₁ ≃g H₂) (a : V₁) (b : W₁) (w : W₁) :
    eG.bridgeJoin eH a b (.inr w) = .inr (eH w) := by rfl

end BridgeJoinIso

private lemma sum_reachable_inl_iff {G : SimpleGraph V} {H : SimpleGraph W} {u : V} {y : V ⊕ W} :
    (G ⊕g H).Reachable (.inl u) y ↔ ∃ v : V, y = .inl v ∧ G.Reachable u v := by
  refine ⟨fun ⟨p⟩ ↦ ?_, fun ⟨v, hv, hr⟩ ↦ hv ▸ hr.map Embedding.sumInl.toHom⟩
  have aux : ∀ {x z : V ⊕ W} (p : (G ⊕g H).Walk x z) (u' : V), x = .inl u' →
      ∃ v : V, z = .inl v ∧ G.Reachable u' v := by
    intro x z p
    induction p with
    | nil => exact fun u' hx ↦ ⟨u', hx, .refl _⟩
    | @cons _ y _ hadj _ ih =>
      intro u' hx; subst hx; rcases y with c | c
      · obtain ⟨v, hv, hr⟩ := ih c rfl
        exact ⟨v, hv, (sum_adj_inl.mp hadj).reachable.trans hr⟩
      · exact (not_adj_sum_inl_inr u' c hadj).elim
  exact aux p u rfl

private lemma isBridge_sum_inl {G : SimpleGraph V} (H : SimpleGraph W) {u v : V}
    (hbr : G.IsBridge s(u, v)) :
    (G ⊕g H).IsBridge s(.inl u, .inl v) := by
  refine isBridge_iff.mpr fun hr ↦ ?_
  have hdel : (G ⊕g H).deleteEdges {s(.inl u, .inl v)} ≤ G.deleteEdges {s(u, v)} ⊕g H := by
    rintro (x | x) (y | y) h
    · obtain ⟨h1, h2⟩ := deleteEdges_adj.mp h
      refine sum_adj_inl.mpr (deleteEdges_adj.mpr ⟨sum_adj_inl.mp h1, fun heq ↦ h2 ?_⟩)
      simpa [Sym2.eq_iff] using heq
    · exact (not_adj_sum_inl_inr x y (deleteEdges_le _ h)).elim
    · exact (not_adj_sum_inl_inr y x (deleteEdges_le _ h).symm).elim
    · exact deleteEdges_le _ h
  obtain ⟨v', hv', hrG⟩ := sum_reachable_inl_iff.mp (hr.mono hdel)
  cases hv'; exact isBridge_iff.mp hbr hrG

private lemma isAcyclic_sum {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsAcyclic) (hH : H.IsAcyclic) : (G ⊕g H).IsAcyclic := by
  refine isAcyclic_iff_forall_adj_isBridge.mpr ?_
  rintro (u | u) (v | v) hadj
  · exact isBridge_sum_inl H (isAcyclic_iff_forall_adj_isBridge.mp hG hadj)
  · exact (not_adj_sum_inl_inr u v hadj).elim
  · exact (not_adj_sum_inl_inr v u hadj.symm).elim
  · refine isBridge_iff.mpr fun ⟨p⟩ ↦ ?_
    have hr' : ((H ⊕g G).deleteEdges {s(.inl u, .inl v)}).Reachable (.inl u) (.inl v) := by
      refine ⟨p.map { toFun := Sum.swap, map_rel' := fun {x y} h ↦ ?_ }⟩
      obtain ⟨h1, h2⟩ := deleteEdges_adj.mp h
      refine deleteEdges_adj.mpr ⟨Iso.sumComm.map_adj_iff.mpr h1, fun heq ↦ h2 ?_⟩
      rw [Set.mem_singleton_iff] at heq ⊢
      rcases x with x | x <;> rcases y with y | y <;>
        simp only [Sum.swap_inl, Sum.swap_inr, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq] at heq ⊢ <;> tauto
    exact isBridge_iff.mp (isBridge_sum_inl G (isAcyclic_iff_forall_adj_isBridge.mp hH hadj)) hr'

/-- Joining two trees by a single bridge edge produces a tree. -/
theorem bridgeJoin_isTree {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) (a : V) (b : W) :
    (bridgeJoin G H a b).IsTree := by
  rw [bridgeJoin_def]
  exact ⟨hG.connected.sum_sup_edge hH.connected,
    (isAcyclic_sum hG.isAcyclic hH.isAcyclic).sup_edge_of_not_reachable
      (not_reachable_sum_inl_inr a b)⟩

/-- Canonical `Bool`-coloring of `bridgeJoin G H a b` constructed from `Bool`-colorings `cG` of
`G` and `cH` of `H`, flipping `cH` whenever `cG a = cH b` so the bridge endpoints receive distinct
colors. -/
def bridgeJoinColoringBool {G : SimpleGraph V} {H : SimpleGraph W}
    (cG : G.Coloring Bool) (cH : H.Coloring Bool) (a : V) (b : W) :
    (bridgeJoin G H a b).Coloring Bool :=
  Coloring.mk
    (Sum.elim cG fun w ↦ xor (cG a == cH b) (cH w))
    (by
      rintro (u | w) (v | z) h
      · exact cG.valid ((bridgeJoin_adj_inl_inl G H a b u v).mp h)
      · obtain ⟨rfl, rfl⟩ := (bridgeJoin_adj_inl_inr G H a b u z).mp h
        cases h1 : cG u <;> cases h2 : cH z <;> simp [h1, h2]
      · obtain ⟨rfl, rfl⟩ := (bridgeJoin_adj_inr_inl G H a b w v).mp h
        cases h1 : cG v <;> cases h2 : cH w <;> simp [h1, h2]
      · have hne := cH.valid ((bridgeJoin_adj_inr_inr G H a b w z).mp h)
        cases cG a == cH b <;> cases h1 : cH w <;> cases h2 : cH z <;> simp_all)

@[simp, grind =]
theorem bridgeJoinColoringBool_inl {G : SimpleGraph V} {H : SimpleGraph W}
    (cG : G.Coloring Bool) (cH : H.Coloring Bool) (a : V) (b : W) (u : V) :
    bridgeJoinColoringBool cG cH a b (.inl u) = cG u := by rfl

@[simp, grind =]
theorem bridgeJoinColoringBool_inr {G : SimpleGraph V} {H : SimpleGraph W}
    (cG : G.Coloring Bool) (cH : H.Coloring Bool) (a : V) (b : W) (w : W) :
    bridgeJoinColoringBool cG cH a b (.inr w) = xor (cG a == cH b) (cH w) := by rfl

/-- Joining two `2`-colorable graphs by a single bridge edge preserves `2`-colorability. -/
theorem bridgeJoin_colorable_two {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Colorable 2) (hH : H.Colorable 2) (a : V) (b : W) :
    (bridgeJoin G H a b).Colorable 2 := by
  obtain ⟨cG⟩ := hG; obtain ⟨cH⟩ := hH
  simpa using (bridgeJoinColoringBool (G.recolorOfEquiv finTwoEquiv cG)
    (H.recolorOfEquiv finTwoEquiv cH) a b).colorable

section BridgeJoinDegrees

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Neighbor finset of a left vertex `.inl u` in `bridgeJoin G H a b`. -/
theorem neighborFinset_bridgeJoin_inl (a : V) (b : W) (u : V) :
    (bridgeJoin G H a b).neighborFinset (.inl u) =
      if u = a then insert (.inr b) ((G.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩)
      else (G.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩ := by
  ext (v | w) <;> by_cases hua : u = a <;> simp [hua]

/-- Neighbor finset of a right vertex `.inr w` in `bridgeJoin G H a b`. -/
theorem neighborFinset_bridgeJoin_inr (a : V) (b : W) (w : W) :
    (bridgeJoin G H a b).neighborFinset (.inr w) =
      if w = b then insert (.inl a) ((H.neighborFinset w).map ⟨Sum.inr, Sum.inr_injective⟩)
      else (H.neighborFinset w).map ⟨Sum.inr, Sum.inr_injective⟩ := by
  ext (v | z) <;> by_cases hwb : w = b <;> simp [hwb]

/-- Degree of a left vertex `.inl u` in `bridgeJoin G H a b`: `G.degree u + 1` at `u = a` and
`G.degree u` otherwise. -/
theorem degree_bridgeJoin_inl (a : V) (b : W) (u : V) :
    (bridgeJoin G H a b).degree (.inl u) = if u = a then G.degree u + 1 else G.degree u := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_bridgeJoin_inl]
  split_ifs with hua
  · rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, card_neighborFinset_eq_degree]
  · rw [Finset.card_map, card_neighborFinset_eq_degree]

/-- Degree of a right vertex `.inr w` in `bridgeJoin G H a b`: `H.degree w + 1` at `w = b` and
`H.degree w` otherwise. -/
theorem degree_bridgeJoin_inr (a : V) (b : W) (w : W) :
    (bridgeJoin G H a b).degree (.inr w) = if w = b then H.degree w + 1 else H.degree w := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_bridgeJoin_inr]
  split_ifs with hwb
  · rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, card_neighborFinset_eq_degree]
  · rw [Finset.card_map, card_neighborFinset_eq_degree]

end BridgeJoinDegrees

section BridgeJoinCharpoly

private def equivUnitSumSubtypeNe {α : Type*} [DecidableEq α] (a : α) :
    α ≃ Unit ⊕ ↑({x : α | x ≠ a} : Set α) where
  toFun x := if h : x = a then .inl () else .inr ⟨x, h⟩
  invFun
    | .inl () => a
    | .inr y => y.val
  left_inv x := by by_cases h : x = a <;> simp [h]
  right_inv
    | .inl () => by simp
    | .inr y => by have hy : (y : α) ≠ a := y.property; simp [hy]

private lemma det_updateRow_single {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (A : Matrix α α R) (a : α) (c : R) :
    (A.updateRow a (Pi.single a c)).det =
      c * (A.submatrix (Subtype.val : ↑({x : α | x ≠ a} : Set α) → α) Subtype.val).det := by
  let e := equivUnitSumSubtypeNe a
  have hreindex :
      Matrix.reindex e e (A.updateRow a (Pi.single a c)) =
        Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ c) 0
          (Matrix.of fun (i : ↑({x : α | x ≠ a} : Set α)) (_ : Unit) ↦ A i.val a)
          (A.submatrix Subtype.val Subtype.val) := by
    ext (⟨⟩ | i) (⟨⟩ | j)
    · simp [e, equivUnitSumSubtypeNe]
    · have hj : (j : α) ≠ a := j.property; simp [e, equivUnitSumSubtypeNe, hj]
    · have hi : (i : α) ≠ a := i.property; simp [e, equivUnitSumSubtypeNe, hi]
    · have hi : (i : α) ≠ a := i.property; simp [e, equivUnitSumSubtypeNe, hi]
  rw [← Matrix.det_reindex_self e, hreindex, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique]
  rfl

private lemma charmatrix_induce_ne {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (G : SimpleGraph α) [DecidableRel G.Adj] (a : α) :
    ((G.induce {x : α | x ≠ a}).adjMatrix R).charmatrix =
      (G.adjMatrix R).charmatrix.submatrix
        (Subtype.val : ↑({x : α | x ≠ a} : Set α) → α) Subtype.val := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp [Matrix.charmatrix_apply_eq]
  · have hne : (i : α) ≠ (j : α) := fun h ↦ hij (Subtype.ext h)
    simp [Matrix.charmatrix_apply_ne, hij, hne, adjMatrix_apply]

/-- **Cvetković–Doob–Sachs bridge recurrence**: over any commutative ring `R`, the monic adjacency
characteristic polynomial of `bridgeJoin G H a b` satisfies
`χ(bridgeJoin G H a b) = χ(G) * χ(H) - χ(G - a) * χ(H - b)`. -/
theorem charpoly_adjMatrix_bridgeJoin {R : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] [CommRing R] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (a : V) (b : W) :
    ((bridgeJoin G H a b).adjMatrix R).charpoly =
      (G.adjMatrix R).charpoly * (H.adjMatrix R).charpoly -
        ((G.induce {v | v ≠ a}).adjMatrix R).charpoly *
          ((H.induce {w | w ≠ b}).adjMatrix R).charpoly := by
  let M : Matrix (V ⊕ W) (V ⊕ W) R[X] := ((bridgeJoin G H a b).adjMatrix R).charmatrix
  let r₁ : V ⊕ W → R[X] := Sum.elim ((G.adjMatrix R).charmatrix a) (fun _ ↦ 0)
  let r₂ : V ⊕ W → R[X] := Pi.single (Sum.inr b) (-1 : R[X])
  have hrow : M (.inl a) = r₁ + r₂ := by
    ext (v | w)
    · rcases eq_or_ne a v with rfl | hav
      · simp [M, r₁, r₂, Matrix.charmatrix_apply_eq]
      · simp [M, r₁, r₂, Matrix.charmatrix_apply_ne, hav, adjMatrix_apply]
    · rcases eq_or_ne w b with rfl | hwb
      · simp [M, r₁, r₂, Matrix.charmatrix_apply_ne, adjMatrix_apply]
      · simp [M, r₁, r₂, Matrix.charmatrix_apply_ne, hwb, adjMatrix_apply]
  have hsplit : M.det = (M.updateRow (.inl a) r₁).det + (M.updateRow (.inl a) r₂).det := by
    conv_lhs => rw [← Matrix.updateRow_eq_self M (.inl a), hrow]
    exact Matrix.det_updateRow_add M (.inl a) r₁ r₂
  have hM1 : M.updateRow (.inl a) r₁ =
      Matrix.fromBlocks (G.adjMatrix R).charmatrix 0
        (Matrix.of fun w u ↦ if u = a ∧ w = b then (-1 : R[X]) else 0)
        (H.adjMatrix R).charmatrix := by
    ext (u | w) (v | z)
    · rcases eq_or_ne a u with rfl | hau
      · simp [r₁]
      · rcases eq_or_ne u v with rfl | huv
        · simp [M, hau.symm, Matrix.charmatrix_apply_eq]
        · simp [M, hau.symm, huv, Matrix.charmatrix_apply_ne, adjMatrix_apply]
    · rcases eq_or_ne a u with rfl | hau
      · simp [r₁]
      · simp [M, hau.symm, Matrix.charmatrix_apply_ne, adjMatrix_apply]
    · by_cases hcond : v = a ∧ w = b
      · rcases hcond with ⟨rfl, rfl⟩
        simp [M, Matrix.charmatrix_apply_ne, adjMatrix_apply]
      · simp [M, hcond, Matrix.charmatrix_apply_ne, adjMatrix_apply]
    · rcases eq_or_ne w z with rfl | hwz
      · simp [M, Matrix.charmatrix_apply_eq]
      · simp [M, hwz, Matrix.charmatrix_apply_ne, adjMatrix_apply]
  let M₂ : Matrix (V ⊕ W) (V ⊕ W) R[X] := M.updateRow (.inl a) r₂
  let σ : Equiv.Perm (V ⊕ W) := Equiv.swap (Sum.inl a) (Sum.inr b)
  have hM2_swap : (M₂.submatrix σ id).det = -M₂.det := by
    have hne : (Sum.inl a : V ⊕ W) ≠ Sum.inr b := by simp
    rw [Matrix.det_permute, show (Equiv.Perm.sign σ : R[X]) = -1 by
      simp [σ, Equiv.Perm.sign_swap hne], neg_one_mul]
  have hM3 : M₂.submatrix σ id =
      Matrix.fromBlocks
        ((G.adjMatrix R).charmatrix.updateRow a (Pi.single a (-1 : R[X])))
        (Matrix.of fun u z ↦ if u = a then (H.adjMatrix R).charmatrix b z else 0)
        0
        ((H.adjMatrix R).charmatrix.updateRow b (Pi.single b (-1 : R[X]))) := by
    ext (u | w) (v | z)
    · rcases eq_or_ne a u with rfl | hau
      · rcases eq_or_ne a v with rfl | hav
        · simp [M₂, σ, M, Matrix.charmatrix_apply_ne, adjMatrix_apply]
        · simp [M₂, σ, M, hav.symm, Matrix.charmatrix_apply_ne, adjMatrix_apply]
      · have hσ : σ (.inl u) = .inl u := Equiv.swap_apply_of_ne_of_ne (by simp [hau.symm]) (by simp)
        rcases eq_or_ne u v with rfl | huv
        · simp [M₂, hσ, M, hau.symm, Matrix.charmatrix_apply_eq]
        · simp [M₂, hσ, M, hau.symm, huv, Matrix.charmatrix_apply_ne, adjMatrix_apply]
    · rcases eq_or_ne a u with rfl | hau
      · rcases eq_or_ne b z with rfl | hbz
        · simp [M₂, σ, M, Matrix.charmatrix_apply_eq]
        · simp [M₂, σ, M, hbz, Matrix.charmatrix_apply_ne, adjMatrix_apply]
      · have hσ : σ (.inl u) = .inl u := Equiv.swap_apply_of_ne_of_ne (by simp [hau.symm]) (by simp)
        simp [M₂, hσ, M, hau.symm, Matrix.charmatrix_apply_ne, adjMatrix_apply]
    · rcases eq_or_ne b w with rfl | hbw
      · simp [M₂, σ, r₂]
      · have hσ : σ (.inr w) = .inr w := Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hbw.symm])
        simp [M₂, hσ, M, hbw.symm, Matrix.charmatrix_apply_ne, adjMatrix_apply]
    · rcases eq_or_ne b w with rfl | hbw
      · rcases eq_or_ne b z with rfl | hbz
        · simp [M₂, σ, r₂]
        · simp [M₂, σ, r₂, hbz.symm]
      · have hσ : σ (.inr w) = .inr w := Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hbw.symm])
        rcases eq_or_ne w z with rfl | hwz
        · simp [M₂, hσ, M, hbw.symm, Matrix.charmatrix_apply_eq]
        · simp [M₂, hσ, M, hbw.symm, hwz, Matrix.charmatrix_apply_ne, adjMatrix_apply]
  have hdet1 : (M.updateRow (.inl a) r₁).det =
      (G.adjMatrix R).charpoly * (H.adjMatrix R).charpoly := by
    rw [hM1, Matrix.det_fromBlocks_zero₁₂, Matrix.charpoly, Matrix.charpoly]
  have hdet2 : M₂.det =
      -(((G.induce {v | v ≠ a}).adjMatrix R).charpoly *
        ((H.induce {w | w ≠ b}).adjMatrix R).charpoly) := by
    rw [show M₂.det = -(M₂.submatrix σ id).det by rw [hM2_swap, neg_neg], hM3,
      Matrix.det_fromBlocks_zero₂₁, det_updateRow_single, det_updateRow_single,
      ← charmatrix_induce_ne G a, ← charmatrix_induce_ne H b, Matrix.charpoly, Matrix.charpoly]
    ring
  change M.det = _
  rw [hsplit, hdet1, hdet2, sub_eq_add_neg]

/-- Graph isomorphisms on the two factors preserve the characteristic polynomial of a bridge join.
-/
theorem Iso.charpoly_adjMatrix_eq_of_bridgeJoin {V₁ V₂ W₁ W₂ R : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂] [CommRing R]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (eG : G₁ ≃g G₂) (eH : H₁ ≃g H₂) (a : V₁) (b : W₁) :
    ((SimpleGraph.bridgeJoin G₁ H₁ a b).adjMatrix R).charpoly =
      ((SimpleGraph.bridgeJoin G₂ H₂ (eG a) (eH b)).adjMatrix R).charpoly :=
  (eG.bridgeJoin eH a b).charpoly_adjMatrix_eq R

end BridgeJoinCharpoly

end BridgeJoin

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Joining two single-vertex graphs `⊥ : SimpleGraph Unit` by a bridge yields a graph isomorphic
to `pathGraph 2`. -/
def bridgeJoinBotUnitIsoPathGraphTwo :
    bridgeJoin (⊥ : SimpleGraph Unit) (⊥ : SimpleGraph Unit) () () ≃g pathGraph 2 where
  toEquiv :=
    { toFun | .inl () => 0 | .inr () => 1
      invFun i := if i = 0 then .inl () else .inr ()
      left_inv | .inl () => rfl | .inr () => rfl
      right_inv i := by fin_cases i <;> rfl }
  map_rel_iff' {x y} := by rcases x with ⟨⟩ | ⟨⟩ <;> rcases y with ⟨⟩ | ⟨⟩ <;> simp [pathGraph_adj]

/-- Over any commutative ring `R`, the bridge join of two single-vertex graphs has adjacency
characteristic polynomial `X ^ 2 - 1`. -/
theorem charpoly_adjMatrix_bridgeJoin_bot_unit (R : Type*) [CommRing R] :
    ((bridgeJoin (⊥ : SimpleGraph Unit) (⊥ : SimpleGraph Unit) () ()).adjMatrix R).charpoly =
      Polynomial.X ^ 2 - 1 := by
  have : IsEmpty ↑({v : Unit | v ≠ ()} : Set Unit) := ⟨fun ⟨x, hx⟩ ↦ hx (Subsingleton.elim x ())⟩
  rw [charpoly_adjMatrix_bridgeJoin, charpoly_adjMatrix_of_unique, charpoly_adjMatrix_of_isEmpty]
  ring

/-- Positive witness for `Colorable 2` on the nontrivial carrier `Fin 2`: `pathGraph 2` is
`2`-colorable. -/
theorem colorable_two_pathGraph_two : (pathGraph 2).Colorable 2 := by
  simpa using (pathGraph.bicoloring 2).colorable

private lemma spectrumMultiset_pathGraph_two : (pathGraph 2).spectrumMultiset = {1, -1} := by
  have hpoly : ((pathGraph 2).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (-1 : ℝ)) := by
    rw [charpoly_adjMatrix_pathGraph_two]; simp only [map_one, map_neg]; ring
  rw [spectrumMultiset_def, hpoly, Polynomial.roots_mul
    (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl

/-- `1` is a simple adjacency eigenvalue of `pathGraph 2`. -/
theorem eigenvalueMultiplicity_pathGraph_two_one :
    (pathGraph 2).eigenvalueMultiplicity 1 = 1 := by
  rw [eigenvalueMultiplicity_def, spectrumMultiset_pathGraph_two]; norm_num

/-- `-1` is a simple adjacency eigenvalue of `pathGraph 2`, witnessing bipartite spectral symmetry.
-/
theorem eigenvalueMultiplicity_pathGraph_two_neg_one :
    (pathGraph 2).eigenvalueMultiplicity (-1) = 1 := by
  rw [colorable_two_pathGraph_two.eigenvalueMultiplicity_neg 1,
    eigenvalueMultiplicity_pathGraph_two_one]

/-- `1` belongs to `(pathGraph 2).spectrumMultiset`. -/
theorem one_mem_spectrumMultiset_pathGraph_two : (1 : ℝ) ∈ (pathGraph 2).spectrumMultiset := by
  rw [mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity,
    eigenvalueMultiplicity_pathGraph_two_one]
  exact Nat.zero_lt_one

/-- `-1` belongs to `(pathGraph 2).spectrumMultiset`. -/
theorem neg_one_mem_spectrumMultiset_pathGraph_two : (-1 : ℝ) ∈ (pathGraph 2).spectrumMultiset :=
  (colorable_two_pathGraph_two.neg_mem_spectrumMultiset_iff 1).mpr
    one_mem_spectrumMultiset_pathGraph_two

/-- Negative witness for `Colorable 2` on the nontrivial carrier `Fin 3`: the complete graph `K₃`
(`⊤ : SimpleGraph (Fin 3)`) is not `2`-colorable. -/
theorem not_colorable_two_top_fin_three : ¬ (⊤ : SimpleGraph (Fin 3)).Colorable 2 := by
  intro h
  have hcard := h.card_le_of_pairwise_adj (id : Fin 3 → Fin 3) fun i j hij ↦ hij
  norm_num at hcard

/-- Over any commutative ring `R`, the monic adjacency characteristic polynomial of `K₃`
(`⊤ : SimpleGraph (Fin 3)`) is `(X - 2) * (X + 1) ^ 2`. -/
theorem charpoly_adjMatrix_top_fin_three (R : Type*) [CommRing R] :
    ((⊤ : SimpleGraph (Fin 3)).adjMatrix R).charpoly =
      (Polynomial.X - 2) * (Polynomial.X + 1) ^ 2 := by
  rw [charpoly_adjMatrix_eq_neg_one_pow_mul_signedAdjCharpoly, Fintype.card_fin]
  have hs : (⊤ : SimpleGraph (Fin 3)).signedAdjCharpoly R =
      -Polynomial.X ^ 3 + 3 * Polynomial.X + 2 := by
    simpa [signedAdjCharpoly_map] using
      congrArg (Polynomial.map (Int.castRingHom R)) signedAdjCharpoly_completeGraph_fin_three
  rw [hs]; ring

private lemma spectrumMultiset_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).spectrumMultiset = {2, -1, -1} := by
  have hpoly : ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (2 : ℝ)) *
        ((Polynomial.X - Polynomial.C (-1 : ℝ)) * (Polynomial.X - Polynomial.C (-1 : ℝ))) := by
    rw [charpoly_adjMatrix_top_fin_three]; simp only [map_ofNat, map_neg, map_one]; ring
  rw [spectrumMultiset_def, hpoly,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))),
    Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl

/-- `2` has multiplicity `1` in the adjacency spectrum of `K₃`. -/
theorem eigenvalueMultiplicity_top_fin_three_two :
    (⊤ : SimpleGraph (Fin 3)).eigenvalueMultiplicity 2 = 1 := by
  rw [eigenvalueMultiplicity_def, spectrumMultiset_top_fin_three]; norm_num

/-- `-2` has multiplicity `0` in the adjacency spectrum of `K₃`, demonstrating failure of spectral
symmetry on a non-bipartite graph. -/
theorem eigenvalueMultiplicity_top_fin_three_neg_two :
    (⊤ : SimpleGraph (Fin 3)).eigenvalueMultiplicity (-2) = 0 := by
  rw [eigenvalueMultiplicity_def, spectrumMultiset_top_fin_three]; norm_num

/-- `2` belongs to `(⊤ : SimpleGraph (Fin 3)).spectrumMultiset`. -/
theorem two_mem_spectrumMultiset_top_fin_three :
    (2 : ℝ) ∈ (⊤ : SimpleGraph (Fin 3)).spectrumMultiset := by
  rw [mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity,
    eigenvalueMultiplicity_top_fin_three_two]
  exact Nat.zero_lt_one

/-- `-2` does not belong to `(⊤ : SimpleGraph (Fin 3)).spectrumMultiset`. -/
theorem neg_two_notMem_spectrumMultiset_top_fin_three :
    (-2 : ℝ) ∉ (⊤ : SimpleGraph (Fin 3)).spectrumMultiset := by
  rw [mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity,
    eigenvalueMultiplicity_top_fin_three_neg_two]
  exact Nat.not_lt_zero 0

end Witnesses

end SimpleGraph
