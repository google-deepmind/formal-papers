module

public import PaperLib.Combinatorics.Hypergraph.SpectralTensor
public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Adjacency Matrices and Matrix Cospectrality of Uniform Hypergraphs

Defines the canonical unnormalized codegree adjacency matrix `Hypergraph.unnormalizedAdjMatrix`
(Feng–Li 1996) and the `(k - 1)`-normalized real adjacency matrix `Hypergraph.adjMatrix`
(Banerjee 2021) of a simple hypergraph `H : Hypergraph V` on `[Fintype V] [DecidableEq V]`,
along with matrix cospectrality `Hypergraph.AreMatrixCospectral`.

## Main declarations

* `Hypergraph.unnormalizedAdjMatrix`, `Hypergraph.unnormalizedAdjMatrix_def`,
  `Hypergraph.unnormalizedAdjMatrix_apply`, `Hypergraph.isSymm_unnormalizedAdjMatrix`,
  `Hypergraph.sum_unnormalizedAdjMatrix_eq`, `Hypergraph.unnormalizedAdjMatrix_of_isUniform_two`.
* `Hypergraph.adjMatrix`, `Hypergraph.adjMatrix_def`, `Hypergraph.adjMatrix_apply`,
  `Hypergraph.adjMatrix_eq_smul_unnormalized`, `Hypergraph.isSymm_adjMatrix`,
  `Hypergraph.sum_adjMatrix_eq_degree`.
* `Hypergraph.AreMatrixCospectral`, `Hypergraph.areMatrixCospectral_def`,
  `Hypergraph.areMatrixCospectral_iff`, `Hypergraph.AreMatrixCospectral.refl`,
  `Hypergraph.AreMatrixCospectral.symm`, `Hypergraph.AreMatrixCospectral.trans`,
  `Hypergraph.AreMatrixCospectral.card_eq`,
  `Hypergraph.areMatrixCospectral_iff_unnormalized_real`,
  `Hypergraph.areMatrixCospectral_iff_unnormalized_int`,
  `Hypergraph.AreMatrixCospectral.of_equiv`, `TauCeti.UniformHypergraph.Iso.areMatrixCospectral`.
* `Hypergraph.exists_areMatrixCospectral_of_equiv_fin_three`,
  `Hypergraph.exists_not_areMatrixCospectral_fin_three`: positive and negative witnesses.

## References

* Aida Abiad, Antonina P. Khramova, *Constructing cospectral hypergraphs*, arXiv:2211.06087
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset Matrix

namespace Hypergraph

section UnnormalizedAndNormalized

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The unnormalized codegree adjacency matrix of `H` over `R`: entry `(i, j)` counts hyperedges
in `H.edgeFinset` containing both `i` and `j` when `i ≠ j`, and is `0` on the diagonal `i = j`. -/
noncomputable def unnormalizedAdjMatrix (R : Type*) [Semiring R] (H : Hypergraph V) :
    Matrix V V R :=
  Matrix.of fun i j ↦
    if i = j then 0
    else ((by classical exact (H.edgeFinset.filter fun e ↦ i ∈ e ∧ j ∈ e).card : ℕ) : R)

/-- Definitional unfolding of `Hypergraph.unnormalizedAdjMatrix`. -/
theorem unnormalizedAdjMatrix_def (R : Type*) [Semiring R] (H : Hypergraph V) :
    H.unnormalizedAdjMatrix R = Matrix.of fun i j ↦
      if i = j then 0
      else ((by classical exact (H.edgeFinset.filter fun e ↦ i ∈ e ∧ j ∈ e).card : ℕ) : R) :=
  rfl

/-- Entry formula for `Hypergraph.unnormalizedAdjMatrix`. -/
@[simp, grind =]
theorem unnormalizedAdjMatrix_apply (R : Type*) [Semiring R] (H : Hypergraph V) (i j : V) :
    H.unnormalizedAdjMatrix R i j =
      if i = j then 0
      else ((by classical exact (H.edgeFinset.filter fun e ↦ i ∈ e ∧ j ∈ e).card : ℕ) : R) :=
  rfl

/-- Every diagonal entry of `H.unnormalizedAdjMatrix R` vanishes. -/
theorem unnormalizedAdjMatrix_self (R : Type*) [Semiring R] (H : Hypergraph V) (i : V) :
    H.unnormalizedAdjMatrix R i i = 0 := by
  simp

/-- Base-change functoriality of `unnormalizedAdjMatrix` along any ring homomorphism `f : R →+* S`.
-/
theorem map_unnormalizedAdjMatrix {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (H : Hypergraph V) : (H.unnormalizedAdjMatrix R).map f = H.unnormalizedAdjMatrix S := by
  ext i j
  simp only [Matrix.map_apply, unnormalizedAdjMatrix_apply]
  split_ifs <;> simp

/-- `H.unnormalizedAdjMatrix R` is symmetric. -/
theorem isSymm_unnormalizedAdjMatrix (R : Type*) [Semiring R] (H : Hypergraph V) :
    (H.unnormalizedAdjMatrix R).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, unnormalizedAdjMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    congr 1; congr 1
    classical
    ext e; simp [and_comm]

/-- For an `r`-uniform hypergraph, the row sum of `H.unnormalizedAdjMatrix ℕ` at `i` equals
`(r - 1) * H.degree i`. -/
theorem sum_unnormalizedAdjMatrix_eq {r : ℕ} {H : Hypergraph V} (hU : H.IsUniform r)
    (i : V) :
    ∑ j : V, H.unnormalizedAdjMatrix ℕ i j = (r - 1) * H.degree i := by
  classical
  have hterm : ∀ j : V, H.unnormalizedAdjMatrix ℕ i j =
      ∑ e ∈ H.incEdgeFinset i, if j ∈ e.erase i then 1 else 0 := fun j ↦ by
    rw [unnormalizedAdjMatrix_apply, Nat.cast_id]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Finset.mem_erase, ne_eq, not_true_eq_false, false_and]
      exact (Finset.sum_eq_zero fun _ _ ↦ rfl).symm
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, ↓reduceIte, Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext e
      simp only [Finset.mem_filter, mem_edgeFinset, mem_incEdgeFinset, Finset.mem_erase, ne_eq]
      exact ⟨fun ⟨he, hi, hj⟩ ↦ ⟨⟨he, hi⟩, hji, hj⟩, fun ⟨⟨he, hi⟩, _, hj⟩ ↦ ⟨he, hi, hj⟩⟩
  simp_rw [hterm]
  rw [Finset.sum_comm, ← H.card_incEdgeFinset i, Finset.card_eq_sum_ones, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hie : i ∈ e := (mem_incEdgeFinset.mp he).2
  have hcard := hU.card_eq_of_mem_edgeFinset (mem_edgeFinset.mpr (mem_incEdgeFinset.mp he).1)
  rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.card_erase_of_mem hie, hcard, mul_one]

/-- On a `2`-uniform hypergraph, `H.unnormalizedAdjMatrix R i j` (`i ≠ j`) is the `0`/`1`
hyperedge indicator `if ({i, j} : Set V) ∈ E(H) then 1 else 0`. -/
theorem unnormalizedAdjMatrix_of_isUniform_two (R : Type*) [Semiring R] {H : Hypergraph V}
    (hU : H.IsUniform 2) {i j : V} (hij : i ≠ j) :
    H.unnormalizedAdjMatrix R i j =
      by classical exact if ({i, j} : Set V) ∈ E(H) then 1 else 0 := by
  classical
  rw [unnormalizedAdjMatrix_apply]; simp only [hij, ↓reduceIte]
  have hset : H.edgeFinset.filter (fun e ↦ i ∈ e ∧ j ∈ e) =
      if ({i, j} : Set V) ∈ E(H) then {({i, j} : Finset V)} else ∅ := by
    by_cases he : ({i, j} : Set V) ∈ E(H)
    · simp only [he, ↓reduceIte]; ext e
      simp only [Finset.mem_filter, mem_edgeFinset, Finset.mem_singleton]
      refine ⟨fun ⟨heE, hi, hj⟩ ↦ ?_, fun h ↦ by
        subst h; refine ⟨by simpa using he, by simp, by simp⟩⟩
      have hcard : #e = 2 := hU.card_eq_of_mem_edgeFinset (mem_edgeFinset.mpr heE)
      have hsub : ({i, j} : Finset V) ⊆ e := fun v hv ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> assumption
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hij, hcard])).symm
    · simp only [he, ↓reduceIte]; ext e
      simp only [Finset.mem_filter, mem_edgeFinset, Finset.notMem_empty, iff_false, not_and]
      intro heE hi hj
      have hcard : #e = 2 := hU.card_eq_of_mem_edgeFinset (mem_edgeFinset.mpr heE)
      have hsub : ({i, j} : Finset V) ⊆ e := fun v hv ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> assumption
      have heq : ({i, j} : Finset V) = e :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hij, hcard])
      exact he (by simpa [← Finset.coe_pair, heq] using heE)
  by_cases he : ({i, j} : Set V) ∈ E(H) <;> simp [hset, he]

/-- Banerjee's normalized real adjacency matrix of a `k`-uniform hypergraph: `0` on the diagonal
and `#{e ∈ H.edgeFinset | i, j ∈ e} / (k - 1)` off the diagonal (`0` if `k ≤ 1`). -/
noncomputable def adjMatrix (k : ℕ) (H : Hypergraph V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if i = j then 0
    else ((by classical exact (H.edgeFinset.filter fun e ↦ i ∈ e ∧ j ∈ e).card : ℕ) : ℝ) /
      ((k - 1 : ℕ) : ℝ)

/-- Definitional unfolding of `Hypergraph.adjMatrix`. -/
theorem adjMatrix_def (k : ℕ) (H : Hypergraph V) :
    H.adjMatrix k = Matrix.of fun i j ↦
      if i = j then 0
      else ((by classical exact (H.edgeFinset.filter fun e ↦ i ∈ e ∧ j ∈ e).card : ℕ) : ℝ) /
        ((k - 1 : ℕ) : ℝ) :=
  rfl

/-- Entry formula for `Hypergraph.adjMatrix`. -/
@[simp, grind =]
theorem adjMatrix_apply (k : ℕ) (H : Hypergraph V) (i j : V) :
    H.adjMatrix k i j =
      if i = j then 0
      else ((by classical exact (H.edgeFinset.filter fun e ↦ i ∈ e ∧ j ∈ e).card : ℕ) : ℝ) /
        ((k - 1 : ℕ) : ℝ) :=
  rfl

/-- Every diagonal entry of `H.adjMatrix k` vanishes. -/
theorem adjMatrix_self (k : ℕ) (H : Hypergraph V) (i : V) : H.adjMatrix k i i = 0 := by simp

/-- Expresses `H.adjMatrix k` as `((k - 1 : ℕ) : ℝ)⁻¹ • H.unnormalizedAdjMatrix ℝ`. -/
theorem adjMatrix_eq_smul_unnormalized (k : ℕ) (H : Hypergraph V) :
    H.adjMatrix k = (((k - 1 : ℕ) : ℝ)⁻¹) • H.unnormalizedAdjMatrix ℝ := by
  ext i j
  simp only [adjMatrix_apply, Matrix.smul_apply, smul_eq_mul, unnormalizedAdjMatrix_apply]
  split_ifs <;> simp [div_eq_inv_mul]

/-- At `k = 2`, `H.adjMatrix 2` agrees with `H.unnormalizedAdjMatrix ℝ`. -/
@[simp]
theorem adjMatrix_two_eq_unnormalized (H : Hypergraph V) :
    H.adjMatrix 2 = H.unnormalizedAdjMatrix ℝ := by
  simp [adjMatrix_eq_smul_unnormalized]

/-- `H.adjMatrix k` is symmetric. -/
theorem isSymm_adjMatrix (k : ℕ) (H : Hypergraph V) : (H.adjMatrix k).IsSymm := by
  rw [adjMatrix_eq_smul_unnormalized]
  exact (H.isSymm_unnormalizedAdjMatrix ℝ).smul _

/-- Every entry of `H.adjMatrix k` is nonnegative. -/
theorem adjMatrix_nonneg (k : ℕ) (H : Hypergraph V) (i j : V) : 0 ≤ H.adjMatrix k i j := by
  rw [adjMatrix_apply]; split_ifs
  · exact le_rfl
  · positivity

/-- For a `k`-uniform hypergraph with `2 ≤ k`, the `i`-th row sum of `H.adjMatrix k` equals the
vertex degree `(H.degree i : ℝ)`. -/
theorem sum_adjMatrix_eq_degree {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V} (hU : H.IsUniform k)
    (i : V) : ∑ j : V, H.adjMatrix k i j = (H.degree i : ℝ) := by
  have hne : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [adjMatrix_eq_smul_unnormalized, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  have hsum : (∑ j : V, H.unnormalizedAdjMatrix ℝ i j) =
      (((k - 1) * H.degree i : ℕ) : ℝ) := by
    have heq := congrArg (Nat.cast (R := ℝ)) (sum_unnormalizedAdjMatrix_eq hU i)
    have hmap : ∀ j : V, H.unnormalizedAdjMatrix ℝ i j =
        (H.unnormalizedAdjMatrix ℕ i j : ℝ) := fun j ↦ by
      rw [← map_unnormalizedAdjMatrix (Nat.castRingHom ℝ), Matrix.map_apply]
      rfl
    simpa [hmap] using heq
  rw [hsum, Nat.cast_mul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

end UnnormalizedAndNormalized

section MatrixCospectrality

private lemma charpoly_smul_comp_C_mul_X {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (c : R) (M : Matrix V V R) :
    (c • M).charpoly.comp (Polynomial.C c * Polynomial.X) =
      Polynomial.C (c ^ Fintype.card V) * M.charpoly := by
  let f : Polynomial R →+* Polynomial R :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C c * Polynomial.X)
  change f ((Matrix.charmatrix (c • M)).det) = _
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  have hfX : f Polynomial.X = Polynomial.C c * Polynomial.X := Polynomial.eval₂_X _ _
  have hfC : ∀ r : R, f (Polynomial.C r) = Polynomial.C r := fun r ↦ by simp [f]
  have hmat : (Matrix.charmatrix (c • M)).map f = Polynomial.C c • Matrix.charmatrix M := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.map_apply, Matrix.charmatrix_apply_eq, Matrix.smul_apply, smul_eq_mul,
        map_sub, hfX, hfC, map_mul]
      ring
    · simp only [Matrix.map_apply, Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.smul_apply,
        smul_eq_mul, map_neg, hfC, map_mul]
      ring
  rw [hmat, Matrix.det_smul, ← map_pow Polynomial.C]
  rfl

private lemma charpoly_smul_eq_iff {V W R : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] [Field R] {c : R} (hc : c ≠ 0) (A : Matrix V V R)
    (B : Matrix W W R) : (c • A).charpoly = (c • B).charpoly ↔ A.charpoly = B.charpoly := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hdeg := congrArg Polynomial.natDegree h
    simp only [Matrix.charpoly_natDegree_eq_dim] at hdeg
    have hcomp := congrArg (fun p : Polynomial R ↦ p.comp (Polynomial.C c * Polynomial.X)) h
    rw [charpoly_smul_comp_C_mul_X, charpoly_smul_comp_C_mul_X, hdeg] at hcomp
    exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (pow_ne_zero _ hc)) hcomp
  · have hdeg := congrArg Polynomial.natDegree h
    simp only [Matrix.charpoly_natDegree_eq_dim] at hdeg
    let ci : R := c⁻¹
    have hmul :
        ((c • A).charpoly).comp (Polynomial.C c * Polynomial.X) =
          ((c • B).charpoly).comp (Polynomial.C c * Polynomial.X) := by
      rw [charpoly_smul_comp_C_mul_X, charpoly_smul_comp_C_mul_X, hdeg, h]
    have hback := congrArg (fun p : Polynomial R ↦ p.comp (Polynomial.C ci * Polynomial.X)) hmul
    simp only [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      ← mul_assoc, ← Polynomial.C_mul, show c * ci = 1 from mul_inv_cancel₀ hc, map_one,
      one_mul, Polynomial.comp_X] at hback
    exact hback

variable {V W U : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U]

/-- Two finite hypergraphs `G` and `H` are **matrix cospectral** of order `k` if their adjacency
matrices `G.adjMatrix k` and `H.adjMatrix k` have the same characteristic polynomial. -/
def AreMatrixCospectral (k : ℕ) (G : Hypergraph V) (H : Hypergraph W) : Prop :=
  (G.adjMatrix k).charpoly = (H.adjMatrix k).charpoly

/-- Definitional unfolding of `Hypergraph.AreMatrixCospectral`. -/
theorem areMatrixCospectral_def (k : ℕ) (G : Hypergraph V) (H : Hypergraph W) :
    G.AreMatrixCospectral k H = ((G.adjMatrix k).charpoly = (H.adjMatrix k).charpoly) := rfl

/-- Characterization of `Hypergraph.AreMatrixCospectral`. -/
@[simp, grind =]
theorem areMatrixCospectral_iff (k : ℕ) (G : Hypergraph V) (H : Hypergraph W) :
    G.AreMatrixCospectral k H ↔ (G.adjMatrix k).charpoly = (H.adjMatrix k).charpoly := Iff.rfl

/-- Matrix cospectrality is reflexive. -/
theorem AreMatrixCospectral.refl (k : ℕ) (G : Hypergraph V) : G.AreMatrixCospectral k G := rfl

/-- Matrix cospectrality is symmetric. -/
@[symm]
theorem AreMatrixCospectral.symm {k : ℕ} {G : Hypergraph V} {H : Hypergraph W}
    (h : G.AreMatrixCospectral k H) : H.AreMatrixCospectral k G := Eq.symm h

/-- Matrix cospectrality is transitive. -/
@[trans]
theorem AreMatrixCospectral.trans {k : ℕ} {G : Hypergraph V} {H : Hypergraph W}
    {K : Hypergraph U} (hGH : G.AreMatrixCospectral k H) (hHK : H.AreMatrixCospectral k K) :
    G.AreMatrixCospectral k K := Eq.trans hGH hHK

/-- Matrix cospectral hypergraphs have the same number of vertices. -/
theorem AreMatrixCospectral.card_eq {k : ℕ} {G : Hypergraph V} {H : Hypergraph W}
    (h : G.AreMatrixCospectral k H) : Fintype.card V = Fintype.card W := by
  simpa [Matrix.charpoly_natDegree_eq_dim] using congrArg Polynomial.natDegree h

/-- For `2 ≤ k`, matrix cospectrality is equivalent to equality of the characteristic polynomials
of the unnormalized real codegree matrices (`1 / (k - 1)` scaling invariance). -/
theorem areMatrixCospectral_iff_unnormalized_real {k : ℕ} (hk : 2 ≤ k) (G : Hypergraph V)
    (H : Hypergraph W) :
    G.AreMatrixCospectral k H ↔
      (G.unnormalizedAdjMatrix ℝ).charpoly = (H.unnormalizedAdjMatrix ℝ).charpoly := by
  have hc : (((k - 1 : ℕ) : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  rw [areMatrixCospectral_iff, adjMatrix_eq_smul_unnormalized, adjMatrix_eq_smul_unnormalized]
  exact charpoly_smul_eq_iff hc _ _

/-- For `2 ≤ k`, matrix cospectrality is equivalent to equality of the integer characteristic
polynomials of `unnormalizedAdjMatrix ℤ`. -/
theorem areMatrixCospectral_iff_unnormalized_int {k : ℕ} (hk : 2 ≤ k) (G : Hypergraph V)
    (H : Hypergraph W) :
    G.AreMatrixCospectral k H ↔
      (G.unnormalizedAdjMatrix ℤ).charpoly = (H.unnormalizedAdjMatrix ℤ).charpoly := by
  rw [areMatrixCospectral_iff_unnormalized_real hk,
    ← map_unnormalizedAdjMatrix (Int.castRingHom ℝ) G,
    ← map_unnormalizedAdjMatrix (Int.castRingHom ℝ) H,
    Matrix.charpoly_map, Matrix.charpoly_map]
  exact (Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective).eq_iff

/-- Any vertex bijection `e : V ≃ W` mapping hyperedges of `G` onto hyperedges of `H` induces a
matrix-cospectrality certificate (`H.adjMatrix k = (G.adjMatrix k).reindex e e`). -/
theorem AreMatrixCospectral.of_equiv {k : ℕ} {G : Hypergraph V} {H : Hypergraph W}
    (e : V ≃ W)
    (he : ∀ s : Finset V, (s : Set V) ∈ E(G) ↔ ((s.map e.toEmbedding : Finset W) : Set W) ∈ E(H)) :
    G.AreMatrixCospectral k H := by
  classical
  have hmat : H.adjMatrix k = (G.adjMatrix k).reindex e e := by
    ext i j
    simp only [adjMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hij' : e.symm i ≠ e.symm j := fun h ↦ hij (e.symm.injective h)
      simp only [hij, hij', ↓reduceIte]
      congr 1; congr 1
      refine Finset.card_bij (fun s _ ↦ s.map e.symm.toEmbedding) ?_
        (fun _ _ _ _ h ↦ (Finset.mapEmbedding e.symm.toEmbedding).injective h) ?_
      · intro s hs
        simp only [Finset.mem_filter, mem_edgeFinset] at hs ⊢
        have hmap : (s.map e.symm.toEmbedding).map e.toEmbedding = s := by ext w; simp
        exact ⟨(he _).mpr (by simpa [hmap] using hs.1),
          Finset.mem_map.mpr ⟨i, hs.2.1, rfl⟩, Finset.mem_map.mpr ⟨j, hs.2.2, rfl⟩⟩
      · intro t ht
        simp only [Finset.mem_filter, mem_edgeFinset] at ht
        refine ⟨t.map e.toEmbedding, ?_, by ext v; simp⟩
        simp only [Finset.mem_filter, mem_edgeFinset]
        exact ⟨(he t).mp (by simpa using ht.1),
          Finset.mem_map.mpr ⟨e.symm i, ht.2.1, by simp⟩,
          Finset.mem_map.mpr ⟨e.symm j, ht.2.2, by simp⟩⟩
  rw [areMatrixCospectral_iff, hmat, Matrix.charpoly_reindex]

end MatrixCospectrality

section Witnesses

/-- Positive witness: isomorphic `3`-uniform hypergraphs on `Fin 4` are matrix cospectral. -/
theorem exists_areMatrixCospectral_of_equiv_fin_three :
    ∃ (G H : Hypergraph (Fin 4)) (e : Fin 4 ≃ Fin 4),
      G.IsUniform 3 ∧ H.IsUniform 3 ∧ G ≠ H ∧ G.AreMatrixCospectral 3 H ∧
      ∀ s : Finset (Fin 4), (s : Set (Fin 4)) ∈ E(G) ↔
        ((s.map e.toEmbedding : Finset (Fin 4)) : Set (Fin 4)) ∈ E(H) := by
  let eG : Finset (Fin 4) := {0, 1, 2}
  let eH : Finset (Fin 4) := {1, 2, 3}
  let G : Hypergraph (Fin 4) :=
    { vertexSet := Set.univ, edgeSet := {(eG : Set (Fin 4))},
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  let H : Hypergraph (Fin 4) :=
    { vertexSet := Set.univ, edgeSet := {(eH : Set (Fin 4))},
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 3
  have he : ∀ s : Finset (Fin 4),
      (s : Set (Fin 4)) ∈ E(G) ↔ ((s.map σ.toEmbedding : Finset (Fin 4)) : Set (Fin 4)) ∈ E(H) := by
    intro s
    have hmem : (s : Set (Fin 4)) ∈ E(G) ↔ s = eG := by
      change (s : Set (Fin 4)) ∈ {(eG : Set (Fin 4))} ↔ s = eG
      rw [Set.mem_singleton_iff, Finset.coe_inj]
    have hmemH : ((s.map σ.toEmbedding : Finset (Fin 4)) : Set (Fin 4)) ∈ E(H) ↔
        s.map σ.toEmbedding = eH := by
      change ((s.map σ.toEmbedding : Finset (Fin 4)) : Set (Fin 4)) ∈ {(eH : Set (Fin 4))} ↔ _
      rw [Set.mem_singleton_iff, Finset.coe_inj]
    rw [hmem, hmemH]
    have himg : eG.map σ.toEmbedding = eH := by decide
    refine ⟨fun hs ↦ hs ▸ himg, fun hs ↦ ?_⟩
    exact (Finset.mapEmbedding σ.toEmbedding).injective (hs.trans himg.symm)
  refine ⟨G, H, σ, ?_, ?_, ?_, AreMatrixCospectral.of_equiv σ he, he⟩
  · rintro e rfl; exact ⟨eG.finite_toSet, by rw [Set.ncard_coe_finset]; decide⟩
  · rintro e rfl; exact ⟨eH.finite_toSet, by rw [Set.ncard_coe_finset]; decide⟩
  · intro hGH
    have hmem : (eG : Set (Fin 4)) ∈ E(H) := hGH ▸ (rfl : (eG : Set (Fin 4)) ∈ E(G))
    have h0 : (0 : Fin 4) ∈ (eH : Set (Fin 4)) := by
      have : (eG : Set (Fin 4)) = (eH : Set (Fin 4)) := hmem
      rw [← this]; simp [eG]
    simp [eH] at h0

/-- Negative witness: the empty and single-edge `3`-uniform hypergraphs on `Fin 3` are not matrix
cospectral. -/
theorem exists_not_areMatrixCospectral_fin_three :
    ∃ G H : Hypergraph (Fin 3),
      G.IsUniform 3 ∧ H.IsUniform 3 ∧ ¬ G.AreMatrixCospectral 3 H := by
  let e₀ : Finset (Fin 3) := {0, 1, 2}
  let G : Hypergraph (Fin 3) :=
    { vertexSet := Set.univ, edgeSet := ∅,
      subset_vertexSet_of_mem_edgeSet' := fun _ h ↦ h.elim }
  let H : Hypergraph (Fin 3) :=
    { vertexSet := Set.univ, edgeSet := {(e₀ : Set (Fin 3))},
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  refine ⟨G, H, fun _ h ↦ h.elim, ?_, fun hcos ↦ ?_⟩
  · rintro e rfl; exact ⟨e₀.finite_toSet, by rw [Set.ncard_coe_finset]; decide⟩
  · have hint := (areMatrixCospectral_iff_unnormalized_int (by decide) G H).mp hcos
    have hdet := congrArg (fun p : Polynomial ℤ ↦ (-1 : ℤ) ^ Fintype.card (Fin 3) * p.coeff 0) hint
    rw [← Matrix.det_eq_sign_charpoly_coeff, ← Matrix.det_eq_sign_charpoly_coeff] at hdet
    have hG0 : G.unnormalizedAdjMatrix ℤ = 0 := by
      ext i j; simp only [unnormalizedAdjMatrix_apply, Matrix.zero_apply]
      split_ifs with hij
      · rfl
      · have he : G.edgeFinset = ∅ := by ext e; simp [G]
        simp [he]
    have hH_mat : H.unnormalizedAdjMatrix ℤ = Matrix.of fun i j : Fin 3 ↦
        if i = j then (0 : ℤ) else 1 := by
      ext i j; simp only [unnormalizedAdjMatrix_apply, Matrix.of_apply]
      have hfilt : ∀ i j : Fin 3, H.edgeFinset.filter (fun e ↦ i ∈ e ∧ j ∈ e) = {e₀} := by
        intro a b; ext e
        simp only [Finset.mem_filter, mem_edgeFinset, Finset.mem_singleton]
        have ha : a ∈ e₀ := by fin_cases a <;> decide
        have hb : b ∈ e₀ := by fin_cases b <;> decide
        exact ⟨fun ⟨he, _, _⟩ ↦ Finset.coe_injective (by simpa [H] using he),
          fun h ↦ by subst h; exact ⟨rfl, ha, hb⟩⟩
      fin_cases i <;> fin_cases j <;> simp [hfilt]
    have hdetH : (Matrix.of fun i j : Fin 3 ↦ if i = j then (0 : ℤ) else 1).det = 2 := by
      rw [Matrix.det_fin_three]; decide
    rw [hG0, Matrix.det_zero, hH_mat, hdetH] at hdet
    norm_num at hdet

end Witnesses

end Hypergraph

namespace TauCeti.UniformHypergraph

/-- Isomorphic finite `r`-uniform hypergraphs have matrix-cospectral spanning `Hypergraph`
representations. -/
theorem Iso.areMatrixCospectral {r k : ℕ} {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    (φ : F.Iso H) : F.toHypergraph.AreMatrixCospectral k H.toHypergraph := by
  refine Hypergraph.AreMatrixCospectral.of_equiv φ.toEquiv fun s ↦ ?_
  rw [TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet,
    TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet, φ.map_mem_edges_iff]

end TauCeti.UniformHypergraph
