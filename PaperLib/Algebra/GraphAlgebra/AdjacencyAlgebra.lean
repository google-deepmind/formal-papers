module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Adjacency Algebras of Simple Graphs, Diameter Bounds, and Hoffman's Polynomial Theorem

This module develops the commutative algebraic theory of adjacency matrices of finite simple graphs
over commutative semirings, commutative rings, and fields:

1. **Adjacency algebras and all-ones matrices**: the unital `R`-subalgebra
   `G.adjacencyAlgebra R = R[A_G] ⊆ Matrix V V R` and `SimpleGraph.allOnesMatrix V R`.
2. **Polynomial presentation and functoriality**: `Polynomial.aeval (G.adjMatrix R)` range,
   commutativity, symmetry, quotient equivalence
   `(R[X] ⧸ ker(aeval A_G)) ≃ₐ[R] G.adjacencyAlgebra R`, and `Iso.adjacencyAlgebraAlgEquiv`.
3. **Walk-distance vanishing, geodesic independence, and Biggs's bound**: vanishing below graph
   distance, positive walk count at distance `d`, linear independence of `(1, A_G, …, A_G^d)` over
   cancellative `ℕ`-torsion-free semirings and `ℕ`-torsion-free rings (with Boolean semiring
   sharpness counterexample), and `G.diam + 1 ≤ Module.finrank K (G.adjacencyAlgebra K) ≤ |V|`.
4. **Hoffman's polynomial theorem and complete graphs**: `allOnesMatrix V ℝ ∈ G.adjacencyAlgebra ℝ`
   iff `G` is connected and regular, complete-graph quadratic law
   `A_⊤^2 = (n - 2) • A_⊤ + (n - 1) • 1`, `finrank = 2` on `[Nontrivial V]`, and `Fin 3` witnesses.

## Main declarations

* `SimpleGraph.allOnesMatrix`, `SimpleGraph.adjacencyAlgebra`: all-ones matrix `J_V` and unital
  adjacency subalgebra `R[A_G] ⊆ Matrix V V R`.
* `SimpleGraph.aeval_adjMatrix_range_eq_adjacencyAlgebra`,
  `SimpleGraph.mem_adjacencyAlgebra_iff_exists_polynomial`,
  `SimpleGraph.instCommSemiringAdjacencyAlgebra`, `SimpleGraph.instCommRingAdjacencyAlgebra`,
  `SimpleGraph.isSymm_of_mem_adjacencyAlgebra`,
  `SimpleGraph.quotientKerAevalAdjMatrixAlgEquiv`: polynomial range, commutativity, symmetry, and
  first-isomorphism presentation.
* `SimpleGraph.Iso.adjacencyAlgebraAlgEquiv`: canonical `R`-algebra equivalence induced by a graph
  isomorphism `G ≃g H`, with functoriality on `adjMatrix`, `refl`, `symm`, and `trans`.
* `SimpleGraph.adjMatrix_pow_apply_eq_zero_of_lt_dist`,
  `SimpleGraph.exists_pos_natCast_adjMatrix_pow_dist`,
  `SimpleGraph.adjMatrix_pow_dist_apply_ne_zero`,
  `SimpleGraph.linearIndependent_adjMatrix_pow_of_reachable`,
  `SimpleGraph.linearIndependent_adjMatrix_pow_of_reachable_of_nsmul_eq_zero`,
  `SimpleGraph.instFiniteAdjacencyAlgebra`, `SimpleGraph.finrank_adjacencyAlgebra_le_card`,
  `SimpleGraph.diam_add_one_le_finrank_adjacencyAlgebra`,
  `SimpleGraph.diam_add_one_le_finrank_adjacencyAlgebra_and_le_card`: walk-distance vanishing,
  geodesic linear independence, and Biggs's diameter-dimension inequalities.
* `SimpleGraph.allOnesMatrix_mem_adjacencyAlgebra_iff`,
  `SimpleGraph.adjMatrix_top_eq_allOnesMatrix_sub_one`, `SimpleGraph.adjMatrix_top_sq`,
  `SimpleGraph.finrank_adjacencyAlgebra_top`: Hoffman's polynomial theorem and complete-graph
  quadratic dimension laws, with concrete `Fin 3` witnesses.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace SimpleGraph

/-! ### All-ones matrix and adjacency algebra definitions -/

section Definitions

/-- The square all-ones matrix `J_V ∈ Matrix V V R` with every entry equal to `1`. -/
def allOnesMatrix (V R : Type*) [One R] : Matrix V V R :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `SimpleGraph.allOnesMatrix`. -/
theorem allOnesMatrix_def (V R : Type*) [One R] :
    allOnesMatrix V R = Matrix.of fun _ _ ↦ 1 :=
  rfl

/-- Every entry of `allOnesMatrix V R` equals `1`. -/
@[simp, grind =]
theorem allOnesMatrix_apply (V R : Type*) [One R] (u v : V) :
    allOnesMatrix V R u v = 1 :=
  rfl

/-- The all-ones matrix `allOnesMatrix V R` is fixed by transposition. -/
@[simp]
theorem transpose_allOnesMatrix (V R : Type*) [One R] :
    (allOnesMatrix V R)ᵀ = allOnesMatrix V R := by ext; rfl

/-- The all-ones matrix `allOnesMatrix V R` is symmetric. -/
@[simp]
theorem isSymm_allOnesMatrix (V R : Type*) [One R] :
    (allOnesMatrix V R).IsSymm :=
  transpose_allOnesMatrix V R

/-- Any submatrix of `allOnesMatrix V R` has every entry equal to `1`. -/
@[simp]
theorem submatrix_allOnesMatrix {V W₁ W₂ R : Type*} [One R] (f : W₁ → V) (g : W₂ → V) :
    (allOnesMatrix V R).submatrix f g = Matrix.of fun _ _ ↦ 1 := by ext; rfl

/-- Reindexing `allOnesMatrix V R` along an equivalence `e : V ≃ W` yields `allOnesMatrix W R`. -/
theorem reindex_allOnesMatrix {V W R : Type*} [One R] (e : V ≃ W) :
    Matrix.reindex e e (allOnesMatrix V R) = allOnesMatrix W R := by ext; rfl

/-- Over any semiring `R` on a finite vertex set `V`, `J_V * J_V = (Fintype.card V : R) • J_V`. -/
theorem allOnesMatrix_mul_allOnesMatrix (V R : Type*) [Semiring R] [Fintype V] :
    allOnesMatrix V R * allOnesMatrix V R = (Fintype.card V : R) • allOnesMatrix V R := by
  ext u v
  simp [Matrix.mul_apply]

variable (R : Type*) [CommSemiring R] {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The adjacency algebra `𝒜_R(G) = R[A_G] ⊆ Matrix V V R` of a finite simple graph `G` over a
commutative semiring `R`, defined as the unital `R`-subalgebra generated by `G.adjMatrix R`. -/
def adjacencyAlgebra : Subalgebra R (Matrix V V R) :=
  Algebra.adjoin R {G.adjMatrix R}

/-- Definitional unfolding of `SimpleGraph.adjacencyAlgebra`. -/
theorem adjacencyAlgebra_def :
    G.adjacencyAlgebra R = Algebra.adjoin R {G.adjMatrix R} :=
  rfl

/-- The adjacency matrix `G.adjMatrix R` belongs to `G.adjacencyAlgebra R`. -/
@[simp]
theorem adjMatrix_mem_adjacencyAlgebra :
    G.adjMatrix R ∈ G.adjacencyAlgebra R :=
  Algebra.self_mem_adjoin_singleton R (G.adjMatrix R)

/-- The bundled generator `G.adjMatrix R` as an element of `G.adjacencyAlgebra R`. -/
def adjMatrixElem : G.adjacencyAlgebra R :=
  ⟨G.adjMatrix R, G.adjMatrix_mem_adjacencyAlgebra R⟩

/-- Definitional unfolding of `SimpleGraph.adjMatrixElem`. -/
theorem adjMatrixElem_def :
    G.adjMatrixElem R = ⟨G.adjMatrix R, G.adjMatrix_mem_adjacencyAlgebra R⟩ :=
  rfl

/-- The underlying matrix of `G.adjMatrixElem R` is `G.adjMatrix R`. -/
@[simp, grind =]
theorem coe_adjMatrixElem :
    (G.adjMatrixElem R : Matrix V V R) = G.adjMatrix R :=
  rfl

end Definitions

/-! ### Polynomial presentation, commutativity, symmetry, and isomorphism invariance -/

section BasicProperties

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

section Semiring

variable (R : Type*) [CommSemiring R] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The adjacency algebra `G.adjacencyAlgebra R` coincides with the range of polynomial evaluation
`Polynomial.aeval (G.adjMatrix R) : R[X] →ₐ[R] Matrix V V R`. -/
theorem aeval_adjMatrix_range_eq_adjacencyAlgebra :
    (Polynomial.aeval (R := R) (G.adjMatrix R)).range = G.adjacencyAlgebra R :=
  (Algebra.adjoin_singleton_eq_range_aeval R (G.adjMatrix R)).symm

variable {R G}

/-- A matrix `M` belongs to `G.adjacencyAlgebra R` if and only if `M = p(A_G)` for some polynomial
`p ∈ R[X]`. -/
@[grind =]
theorem mem_adjacencyAlgebra_iff_exists_polynomial {M : Matrix V V R} :
    M ∈ G.adjacencyAlgebra R ↔ ∃ p : R[X], Polynomial.aeval (G.adjMatrix R) p = M := by
  rw [← G.aeval_adjMatrix_range_eq_adjacencyAlgebra R, AlgHom.mem_range]

/-- Any two matrices in `G.adjacencyAlgebra R` commute under matrix multiplication. -/
theorem mul_comm_of_mem_adjacencyAlgebra {M N : Matrix V V R}
    (hM : M ∈ G.adjacencyAlgebra R) (hN : N ∈ G.adjacencyAlgebra R) :
    M * N = N * M :=
  (Algebra.commute_of_mem_adjoin_singleton_of_commute hN
    (Algebra.commute_of_mem_adjoin_self hM).symm).eq

/-- The adjacency algebra `G.adjacencyAlgebra R` over a commutative semiring `R` is a commutative
semiring. -/
instance instCommSemiringAdjacencyAlgebra : CommSemiring (G.adjacencyAlgebra R) where
  mul_comm a b := Subtype.ext (mul_comm_of_mem_adjacencyAlgebra a.prop b.prop)

/-- Every matrix belonging to `G.adjacencyAlgebra R` is symmetric (`Mᵀ = M`). -/
theorem isSymm_of_mem_adjacencyAlgebra {M : Matrix V V R} (hM : M ∈ G.adjacencyAlgebra R) :
    M.IsSymm := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hM
  · intro X hX
    rcases Set.mem_singleton_iff.mp hX with rfl
    exact G.isSymm_adjMatrix
  · intro r
    change (Matrix.scalar V r).IsSymm
    ext u v
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, eq_comm]
  · intro A B _ _ hA hB
    exact hA.add hB
  · intro A B hA_mem hB_mem hA hB
    rw [Matrix.IsSymm, Matrix.transpose_mul, hB.eq, hA.eq]
    exact mul_comm_of_mem_adjacencyAlgebra hB_mem hA_mem

end Semiring

section Ring

variable (R : Type*) [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The adjacency algebra `G.adjacencyAlgebra R` over a commutative ring `R` is a commutative
ring. -/
instance instCommRingAdjacencyAlgebra : CommRing (G.adjacencyAlgebra R) where
  mul_comm a b := Subtype.ext (mul_comm_of_mem_adjacencyAlgebra a.prop b.prop)

/-- Over a commutative ring `R`, the First Isomorphism Theorem for `R`-algebras gives a canonical
`R`-algebra isomorphism `(R[X] ⧸ ker(aeval A_G)) ≃ₐ[R] G.adjacencyAlgebra R`. -/
noncomputable def quotientKerAevalAdjMatrixAlgEquiv :
    (R[X] ⧸ RingHom.ker (Polynomial.aeval (R := R) (G.adjMatrix R)).toRingHom) ≃ₐ[R]
      G.adjacencyAlgebra R :=
  (Ideal.quotientKerEquivRange (Polynomial.aeval (R := R) (G.adjMatrix R))).trans
    (Subalgebra.equivOfEq _ _ (G.aeval_adjMatrix_range_eq_adjacencyAlgebra R))

/-- Definitional unfolding of `SimpleGraph.quotientKerAevalAdjMatrixAlgEquiv`. -/
theorem quotientKerAevalAdjMatrixAlgEquiv_def :
    G.quotientKerAevalAdjMatrixAlgEquiv R =
      (Ideal.quotientKerEquivRange (Polynomial.aeval (R := R) (G.adjMatrix R))).trans
        (Subalgebra.equivOfEq _ _ (G.aeval_adjMatrix_range_eq_adjacencyAlgebra R)) :=
  rfl

/-- Under `G.quotientKerAevalAdjMatrixAlgEquiv R`, the coset of `p : R[X]` maps to `aeval A_G p`. -/
@[simp]
theorem coe_quotientKerAevalAdjMatrixAlgEquiv_mk (p : R[X]) :
    (G.quotientKerAevalAdjMatrixAlgEquiv R
        (Ideal.Quotient.mk (RingHom.ker (Polynomial.aeval (R := R) (G.adjMatrix R)).toRingHom) p) :
        Matrix V V R) =
      Polynomial.aeval (G.adjMatrix R) p :=
  rfl

/-- Under `G.quotientKerAevalAdjMatrixAlgEquiv R`, the coset of `Polynomial.X` maps to
`G.adjMatrixElem R`. -/
@[simp]
theorem quotientKerAevalAdjMatrixAlgEquiv_mk_X :
    G.quotientKerAevalAdjMatrixAlgEquiv R
        (Ideal.Quotient.mk (RingHom.ker (Polynomial.aeval (R := R) (G.adjMatrix R)).toRingHom)
          Polynomial.X) =
      G.adjMatrixElem R := by
  ext i j
  rw [coe_quotientKerAevalAdjMatrixAlgEquiv_mk, Polynomial.aeval_X]
  rfl

end Ring

section Isomorphism

variable (R : Type*) [CommSemiring R] {G : SimpleGraph V} [DecidableRel G.Adj]
  {H : SimpleGraph W} [DecidableRel H.Adj]

/-- Matrix reindexing along a graph isomorphism `φ : G ≃g H` maps `G.adjacencyAlgebra R` onto
`H.adjacencyAlgebra R`. -/
theorem Iso.map_adjacencyAlgebra (φ : G ≃g H) :
    Subalgebra.map (Matrix.reindexAlgEquiv R R φ.toEquiv).toAlgHom (G.adjacencyAlgebra R) =
      H.adjacencyAlgebra R := by
  rw [adjacencyAlgebra_def, adjacencyAlgebra_def, AlgHom.map_adjoin_singleton]
  exact congrArg (fun M ↦ Algebra.adjoin R {M}) (φ.reindex_adjMatrix R)

/-- A graph isomorphism `φ : G ≃g H` induces a canonical `R`-algebra isomorphism
`G.adjacencyAlgebra R ≃ₐ[R] H.adjacencyAlgebra R` via matrix reindexing along `φ`. -/
def Iso.adjacencyAlgebraAlgEquiv (φ : G ≃g H) :
    G.adjacencyAlgebra R ≃ₐ[R] H.adjacencyAlgebra R :=
  ((Matrix.reindexAlgEquiv R R φ.toEquiv).subalgebraMap (G.adjacencyAlgebra R)).trans
    (Subalgebra.equivOfEq _ _ (φ.map_adjacencyAlgebra R))

/-- Definitional unfolding of `SimpleGraph.Iso.adjacencyAlgebraAlgEquiv`. -/
theorem Iso.adjacencyAlgebraAlgEquiv_def (φ : G ≃g H) :
    φ.adjacencyAlgebraAlgEquiv R =
      ((Matrix.reindexAlgEquiv R R φ.toEquiv).subalgebraMap (G.adjacencyAlgebra R)).trans
        (Subalgebra.equivOfEq _ _ (φ.map_adjacencyAlgebra R)) :=
  rfl

/-- The underlying matrix of `φ.adjacencyAlgebraAlgEquiv R x` is obtained by reindexing `x` along
`φ`. -/
@[simp, grind =]
theorem Iso.coe_adjacencyAlgebraAlgEquiv (φ : G ≃g H) (x : G.adjacencyAlgebra R) :
    (φ.adjacencyAlgebraAlgEquiv R x : Matrix W W R) =
      Matrix.reindex φ.toEquiv φ.toEquiv (x : Matrix V V R) :=
  rfl

/-- Entrywise evaluation of `φ.adjacencyAlgebraAlgEquiv R x` at `(w₁, w₂)`. -/
@[simp, grind =]
theorem Iso.adjacencyAlgebraAlgEquiv_apply_coe (φ : G ≃g H) (x : G.adjacencyAlgebra R)
    (w₁ w₂ : W) :
    (φ.adjacencyAlgebraAlgEquiv R x : Matrix W W R) w₁ w₂ =
      (x : Matrix V V R) (φ.symm w₁) (φ.symm w₂) :=
  rfl

/-- `φ.adjacencyAlgebraAlgEquiv R` sends the generator `G.adjMatrixElem R` to
`H.adjMatrixElem R`. -/
@[simp]
theorem Iso.adjacencyAlgebraAlgEquiv_adjMatrix (φ : G ≃g H) :
    φ.adjacencyAlgebraAlgEquiv R (G.adjMatrixElem R) = H.adjMatrixElem R := by
  ext w₁ w₂
  exact congrFun (congrFun (φ.reindex_adjMatrix R) w₁) w₂

/-- The identity graph isomorphism induces `AlgEquiv.refl` on `G.adjacencyAlgebra R`. -/
@[simp]
theorem Iso.adjacencyAlgebraAlgEquiv_refl :
    (Iso.refl : G ≃g G).adjacencyAlgebraAlgEquiv R = AlgEquiv.refl := by ext; rfl

/-- The inverse of `φ.adjacencyAlgebraAlgEquiv R` is `φ.symm.adjacencyAlgebraAlgEquiv R`. -/
@[simp]
theorem Iso.adjacencyAlgebraAlgEquiv_symm (φ : G ≃g H) :
    (φ.adjacencyAlgebraAlgEquiv R).symm = φ.symm.adjacencyAlgebraAlgEquiv R := by
  refine AlgEquiv.ext fun y ↦ (φ.adjacencyAlgebraAlgEquiv R).injective ?_
  rw [AlgEquiv.apply_symm_apply]
  ext w₁ w₂
  simp

/-- `Iso.adjacencyAlgebraAlgEquiv` respects composition of graph isomorphisms. -/
theorem Iso.adjacencyAlgebraAlgEquiv_trans {U : Type*} [Fintype U] [DecidableEq U]
    {K : SimpleGraph U} [DecidableRel K.Adj] (φ : G ≃g H) (ψ : H ≃g K) :
    Iso.adjacencyAlgebraAlgEquiv R (φ.trans ψ : G ≃g K) =
      (φ.adjacencyAlgebraAlgEquiv R).trans (ψ.adjacencyAlgebraAlgEquiv R) := by ext; rfl

end Isomorphism

end BasicProperties

/-! ### Walk-distance vanishing, geodesic linear independence, and Biggs's diameter bound -/

section DiameterBound

section WalkDistance

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- If `v` is reachable from `u` in `G` and `m < G.dist u v`, then the `(u, v)` entry of
`(G.adjMatrix R) ^ m` vanishes over any semiring `R`. -/
theorem adjMatrix_pow_apply_eq_zero_of_lt_dist (R : Type*) [Semiring R] {u v : V}
    (h : G.Reachable u v) {m : ℕ} (hm : m < G.dist u v) :
    ((G.adjMatrix R) ^ m) u v = 0 := by
  rw [G.adjMatrix_pow_apply_eq_card_walk]
  have hempty : IsEmpty {p : G.Walk u v | p.length = m} := by
    refine ⟨fun ⟨p, hp⟩ ↦ ?_⟩
    have hdist_eq : (G.dist u v : ℕ∞) = G.edist u v := h.coe_dist_eq_edist
    have hed_le : G.edist u v ≤ p.length := p.edist_le
    change p.length = m at hp
    rw [← hdist_eq, hp, Nat.cast_le] at hed_le
    exact not_le_of_gt hm hed_le
  simp

/-- If `v` is reachable from `u` in `G` at distance `d = G.dist u v`, then
`((G.adjMatrix R) ^ d) u v` is the cast to `R` of a positive natural number `N ≥ 1` (the count of
shortest `u`–`v` walks). -/
theorem exists_pos_natCast_adjMatrix_pow_dist (R : Type*) [Semiring R] {u v : V}
    (h : G.Reachable u v) :
    ∃ N : ℕ, 1 ≤ N ∧ ((G.adjMatrix R) ^ G.dist u v) u v = (N : R) := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  refine ⟨Fintype.card {q : G.Walk u v | q.length = G.dist u v}, ?_,
    G.adjMatrix_pow_apply_eq_card_walk (G.dist u v) u v⟩
  exact @Fintype.card_pos _ _ ⟨⟨p, hp⟩⟩

/-- Over a nontrivial semiring `R` with torsion-free `ℕ`-action (`n • r = 0 → r = 0` for `1 ≤ n`),
if `v` is reachable from `u` in `G`, then `((G.adjMatrix R) ^ G.dist u v) u v ≠ 0`. -/
theorem adjMatrix_pow_dist_apply_ne_zero (R : Type*) [Semiring R] [Nontrivial R]
    (htf : ∀ ⦃n : ℕ⦄ ⦃r : R⦄, 1 ≤ n → n • r = 0 → r = 0) {u v : V}
    (h : G.Reachable u v) :
    ((G.adjMatrix R) ^ G.dist u v) u v ≠ 0 := by
  obtain ⟨N, hN, heq⟩ := G.exists_pos_natCast_adjMatrix_pow_dist R h
  rw [heq, ← nsmul_one]
  exact fun h0 ↦ one_ne_zero (htf hN h0)

end WalkDistance

private lemma reachable_and_dist_getVert_of_length_eq_dist {V : Type*} (G : SimpleGraph V)
    {u v : V} {p : G.Walk u v} (hp : p.length = G.dist u v) {j : ℕ} (hj : j ≤ G.dist u v) :
    G.Reachable u (p.getVert j) ∧ G.dist u (p.getVert j) = j := by
  refine ⟨(p.take j).reachable, ?_⟩
  have hlen : (p.take j).length = j := by rw [Walk.take_length, hp, Nat.min_eq_left hj]
  exact (length_eq_dist_of_subwalk hp (p.isSubwalk_take j)).symm.trans hlen

section GeodesicIndependence

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Geodesic prefix linear independence (cancellative semiring form)**: over any cancellative
`ℕ`-torsion-free commutative semiring `R`, if `v` is reachable from `u` in `G` at distance
`d = G.dist u v`, then `(1, A_G, A_G^2, …, A_G^d)` is `R`-linearly independent in
`G.adjacencyAlgebra R`. -/
theorem linearIndependent_adjMatrix_pow_of_reachable (R : Type*) [CommSemiring R] [IsCancelAdd R]
    [IsAddTorsionFree R] {u v : V} (h : G.Reachable u v) :
    LinearIndependent R
      (fun i : Fin (G.dist u v + 1) ↦
        (⟨(G.adjMatrix R) ^ (i : ℕ), pow_mem (G.adjMatrix_mem_adjacencyAlgebra R) i⟩ :
          G.adjacencyAlgebra R)) := by
  have hmat : LinearIndependent R
      (fun i : Fin (G.dist u v + 1) ↦ (G.adjMatrix R) ^ (i : ℕ)) := by
    rw [Fintype.linearIndependent_iffₛ]
    intro f g hfg
    obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
    let d := G.dist u v
    suffices hall : ∀ k : ℕ, k ≤ d →
        f ⟨d - k, Nat.lt_succ_of_le (Nat.sub_le d k)⟩ =
          g ⟨d - k, Nat.lt_succ_of_le (Nat.sub_le d k)⟩ by
      intro i
      have hi : i.val ≤ d := Nat.le_of_lt_succ i.is_lt
      have hfin : (⟨d - (d - i.val), Nat.lt_succ_of_le (Nat.sub_le d (d - i.val))⟩ :
          Fin (d + 1)) = i := Fin.ext (Nat.sub_sub_self hi)
      simpa [hfin] using hall (d - i.val) (Nat.sub_le d i.val)
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      let m := d - k
      have hm_le : m ≤ d := Nat.sub_le d k
      let i₀ : Fin (d + 1) := ⟨m, Nat.lt_succ_of_le hm_le⟩
      have hi₀_val : (i₀ : ℕ) = m := rfl
      obtain ⟨hreach_w, hdist_w⟩ := G.reachable_and_dist_getVert_of_length_eq_dist hp hm_le
      have heval := congrFun (congrFun hfg u) (p.getVert m)
      rw [Matrix.sum_apply, Matrix.sum_apply,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at heval
      have htail : ∑ j ∈ Finset.univ.erase i₀,
            (f j • (G.adjMatrix R) ^ (j : ℕ)) u (p.getVert m) =
          ∑ j ∈ Finset.univ.erase i₀,
            (g j • (G.adjMatrix R) ^ (j : ℕ)) u (p.getVert m) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : (j : ℕ) ≠ m := by
          rw [← hi₀_val]
          exact Fin.ext_iff.ne.mp (Finset.mem_erase.mp hj).1
        rcases lt_or_gt_of_ne hjm with hlt | hgt
        · have hzero := G.adjMatrix_pow_apply_eq_zero_of_lt_dist R hreach_w (hdist_w.symm ▸ hlt)
          rw [Matrix.smul_apply, Matrix.smul_apply, hzero, smul_zero, smul_zero]
        · have hj_le : (j : ℕ) ≤ d := Nat.le_of_lt_succ j.is_lt
          let k' := d - (j : ℕ)
          have hk'_lt : k' < k := by
            have h1 : d - k < (j : ℕ) := hgt
            have h2 : k' = d - (j : ℕ) := rfl
            omega
          have hj_eq : (⟨d - k', Nat.lt_succ_of_le (Nat.sub_le d k')⟩ : Fin (d + 1)) = j :=
            Fin.ext (Nat.sub_sub_self hj_le)
          have hfg_j : f j = g j := by
            rw [← hj_eq]
            exact ih k' hk'_lt (Nat.sub_le d j)
          rw [hfg_j]
      rw [htail] at heval
      have hhead := add_right_cancel heval
      obtain ⟨N, hN, hpow_N⟩ := G.exists_pos_natCast_adjMatrix_pow_dist R hreach_w
      rw [hdist_w] at hpow_N
      rw [Matrix.smul_apply, Matrix.smul_apply, hi₀_val, hpow_N, smul_eq_mul, smul_eq_mul,
        mul_comm (f i₀), mul_comm (g i₀), ← nsmul_eq_mul, ← nsmul_eq_mul] at hhead
      exact eq_of_nsmul_eq_nsmul_of_addCommute (Nat.pos_of_ne_zero (by omega)).ne'
        (AddCommute.all _ _) hhead
  exact LinearIndependent.of_comp (G.adjacencyAlgebra R).val.toLinearMap hmat

/-- **Geodesic prefix linear independence (commutative ring form)**: over any commutative ring `R`
with torsion-free `ℕ`-action (`∀ n ≥ 1, n • r = 0 → r = 0`), if `v` is reachable from `u` in `G`
at distance `d = G.dist u v`, then `(1, A_G, A_G^2, …, A_G^d)` is `R`-linearly independent in
`G.adjacencyAlgebra R`. -/
theorem linearIndependent_adjMatrix_pow_of_reachable_of_nsmul_eq_zero (R : Type*) [CommRing R]
    (htf : ∀ ⦃n : ℕ⦄ ⦃r : R⦄, 1 ≤ n → n • r = 0 → r = 0) {u v : V}
    (h : G.Reachable u v) :
    LinearIndependent R
      (fun i : Fin (G.dist u v + 1) ↦
        (⟨(G.adjMatrix R) ^ (i : ℕ), pow_mem (G.adjMatrix_mem_adjacencyAlgebra R) i⟩ :
          G.adjacencyAlgebra R)) := by
  have htfInst : IsAddTorsionFree R :=
    { eq_of_nsmul_eq_nsmul_of_addCommute := fun {n} hn {a b} _ hab ↦ by
        have hsub : n • (a - b) = 0 := by rw [nsmul_sub, hab, sub_self]
        exact sub_eq_zero.mp (htf (Nat.one_le_iff_ne_zero.mpr hn) hsub) }
  exact G.linearIndependent_adjMatrix_pow_of_reachable R h

end GeodesicIndependence

section BoolSemiringCounterexample

/-- Auxiliary copy of `Bool` carrying the idempotent `{0, 1}` Boolean commutative semiring
structure (`0 = false`, `1 = true`, `+ = or`, `* = and`), used to witness sharpness of
`[IsCancelAdd R]` in `SimpleGraph.linearIndependent_adjMatrix_pow_of_reachable`. -/
def BoolSemiring : Type := Bool

/-- Commutative semiring structure on `SimpleGraph.BoolSemiring` with idempotent addition. -/
instance instCommSemiringBoolSemiring : CommSemiring BoolSemiring where
  zero := false
  one := true
  add := Bool.or
  mul := Bool.and
  add_assoc := Bool.or_assoc
  zero_add := Bool.false_or
  add_zero := Bool.or_false
  add_comm := Bool.or_comm
  mul_assoc := Bool.and_assoc
  one_mul := Bool.true_and
  mul_one := Bool.and_true
  zero_mul := Bool.false_and
  mul_zero := Bool.and_false
  left_distrib := Bool.and_or_distrib_left
  right_distrib := Bool.and_or_distrib_right
  mul_comm := Bool.and_comm
  nsmul n x := if n = 0 then false else x
  nsmul_zero _ := rfl
  nsmul_succ n x := by cases n <;> cases x <;> rfl

/-- `SimpleGraph.BoolSemiring` is nontrivial (`0 ≠ 1`). -/
instance instNontrivialBoolSemiring : Nontrivial BoolSemiring :=
  ⟨⟨false, true, Bool.false_ne_true⟩⟩

/-- Sharpness counterexample for `[IsCancelAdd R]`: `BoolSemiring` is a nontrivial commutative
semiring with torsion-free `ℕ`-action, and `0`, `2` are reachable at distance `2` in `pathGraph 3`,
yet `(I, A, A^2)` in `(pathGraph 3).adjacencyAlgebra BoolSemiring` is not linearly independent
because `I + A^2 = A^2`. -/
theorem not_linearIndependent_adjMatrix_pow_pathGraph_three_boolSemiring :
    (∀ ⦃n : ℕ⦄ ⦃r : BoolSemiring⦄, 1 ≤ n → n • r = 0 → r = 0) ∧
      (pathGraph 3).Reachable 0 2 ∧
      (pathGraph 3).dist 0 2 = 2 ∧
      ¬ LinearIndependent BoolSemiring
          (fun i : Fin ((pathGraph 3).dist 0 2 + 1) ↦
            (⟨((pathGraph 3).adjMatrix BoolSemiring) ^ (i : ℕ),
              pow_mem ((pathGraph 3).adjMatrix_mem_adjacencyAlgebra BoolSemiring) i⟩ :
              (pathGraph 3).adjacencyAlgebra BoolSemiring)) := by
  have htf : ∀ ⦃n : ℕ⦄ ⦃r : BoolSemiring⦄, 1 ≤ n → n • r = 0 → r = 0 := by
    intro n r hn h0
    rcases n with _ | m
    · omega
    · exact h0
  have h01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
  have h12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
  have h02 : ¬ (pathGraph 3).Adj 0 2 := by simp [pathGraph_adj]
  have hreach : (pathGraph 3).Reachable 0 2 := (connected_pathGraph_add_one 2) 0 2
  have hdist : (pathGraph 3).dist 0 2 = 2 := by
    have hle : (pathGraph 3).dist 0 2 ≤ 2 :=
      dist_le (Walk.cons h01 (Walk.cons h12 .nil))
    have hgt : 1 < (pathGraph 3).dist 0 2 :=
      hreach.one_lt_dist_of_ne_of_not_adj (by decide) h02
    omega
  refine ⟨htf, hreach, hdist, fun hli ↦ ?_⟩
  rw [Fintype.linearIndependent_iffₛ] at hli
  let e : Fin 3 ≃ Fin ((pathGraph 3).dist 0 2 + 1) := finCongr (by omega)
  let f : Fin ((pathGraph 3).dist 0 2 + 1) → BoolSemiring :=
    fun i ↦ if (i : ℕ) = 0 then 1 else if (i : ℕ) = 2 then 1 else 0
  let g : Fin ((pathGraph 3).dist 0 2 + 1) → BoolSemiring :=
    fun i ↦ if (i : ℕ) = 2 then 1 else 0
  have hfg : ∑ i, f i • (⟨((pathGraph 3).adjMatrix BoolSemiring) ^ (i : ℕ),
        pow_mem ((pathGraph 3).adjMatrix_mem_adjacencyAlgebra BoolSemiring) i⟩ :
        (pathGraph 3).adjacencyAlgebra BoolSemiring) =
      ∑ i, g i • (⟨((pathGraph 3).adjMatrix BoolSemiring) ^ (i : ℕ),
        pow_mem ((pathGraph 3).adjMatrix_mem_adjacencyAlgebra BoolSemiring) i⟩ :
        (pathGraph 3).adjacencyAlgebra BoolSemiring) := by
    apply Subtype.ext
    change ((pathGraph 3).adjacencyAlgebra BoolSemiring).val _ =
      ((pathGraph 3).adjacencyAlgebra BoolSemiring).val _
    rw [map_sum, map_sum]
    ext u v
    rw [Matrix.sum_apply, Matrix.sum_apply]
    change (∑ i, (f i • ((pathGraph 3).adjMatrix BoolSemiring) ^ (i : ℕ)) u v) =
      ∑ i, (g i • ((pathGraph 3).adjMatrix BoolSemiring) ^ (i : ℕ)) u v
    rw [← e.sum_comp, ← e.sum_comp]
    fin_cases u <;> fin_cases v <;>
      simp [e, f, g, pow_two, Matrix.mul_apply, Fin.sum_univ_three, pathGraph_adj] <;>
      rfl
  exact Bool.false_ne_true (hli f g hfg ⟨0, by omega⟩).symm

end BoolSemiringCounterexample

section BiggsBound

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Over any field `K`, `G.adjacencyAlgebra K` is finite-dimensional as a `K`-submodule of
`Matrix V V K`. -/
instance instFiniteAdjacencyAlgebra (K : Type*) [Field K] :
    Module.Finite K (G.adjacencyAlgebra K) :=
  inferInstance

/-- **Cayley–Hamilton upper bound on the adjacency algebra**: over any field `K` and nonempty
finite vertex set `V`, `Module.finrank K (G.adjacencyAlgebra K) ≤ Fintype.card V`. -/
theorem finrank_adjacencyAlgebra_le_card (K : Type*) [Field K] [Nonempty V] :
    Module.finrank K (G.adjacencyAlgebra K) ≤ Fintype.card V := by
  let A := G.adjMatrix K
  let n := Fintype.card V
  have hmonic : A.charpoly.Monic := A.charpoly_monic
  have hdeg : A.charpoly.natDegree = n := A.charpoly_natDegree_eq_dim
  let f : Fin n → G.adjacencyAlgebra K :=
    fun i ↦ ⟨A ^ (i : ℕ), pow_mem (G.adjMatrix_mem_adjacencyAlgebra K) i⟩
  have hspan : Submodule.span K (Set.range f) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨M, hM⟩ -
    obtain ⟨p, hp⟩ := G.mem_adjacencyAlgebra_iff_exists_polynomial.mp hM
    let r := p %ₘ A.charpoly
    have haeval : Polynomial.aeval A p = Polynomial.aeval A r := by
      have hdiv := Polynomial.modByMonic_add_div p A.charpoly
      have h0 := congrArg (Polynomial.aeval (R := K) A) hdiv
      rw [map_add, map_mul, Matrix.aeval_self_charpoly, zero_mul, add_zero] at h0
      exact h0.symm
    have hr_deg : r.degree < (n : WithBot ℕ) := by
      calc r.degree < A.charpoly.degree := Polynomial.degree_modByMonic_lt p hmonic
        _ = (A.charpoly.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hmonic.ne_zero
        _ = (n : WithBot ℕ) := by rw [hdeg]
    have hr_lt : r.natDegree < n := by
      by_cases hr0 : r = 0
      · rw [hr0, Polynomial.natDegree_zero]
        exact Fintype.card_pos
      · exact WithBot.coe_lt_coe.mp ((Polynomial.degree_eq_natDegree hr0).symm.trans_lt hr_deg)
    have hr_eval : Polynomial.aeval A r = ∑ i : Fin n, r.coeff i • A ^ (i : ℕ) := by
      rw [Polynomial.aeval_eq_sum_range' hr_lt,
        ← Fin.sum_univ_eq_sum_range (fun j ↦ r.coeff j • A ^ j) n]
    have hsub : (⟨M, hM⟩ : G.adjacencyAlgebra K) = ∑ i : Fin n, r.coeff i • f i := by
      apply Subtype.ext
      change M = (G.adjacencyAlgebra K).val (∑ i : Fin n, r.coeff i • f i)
      rw [← hp, haeval, hr_eval, map_sum]
      rfl
    rw [hsub]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  calc Module.finrank K (G.adjacencyAlgebra K)
      ≤ Fintype.card (Fin n) := finrank_le_of_span_eq_top hspan
    _ = n := Fintype.card_fin n

/-- **Biggs's diameter-dimension lower bound**: over a field `K` of characteristic zero, if `V` is
nonempty and `G` is connected, then `G.diam + 1 ≤ Module.finrank K (G.adjacencyAlgebra K)`. -/
theorem diam_add_one_le_finrank_adjacencyAlgebra (K : Type*) [Field K] [CharZero K] [Nonempty V]
    (hconn : G.Connected) :
    G.diam + 1 ≤ Module.finrank K (G.adjacencyAlgebra K) := by
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  have hli := G.linearIndependent_adjMatrix_pow_of_reachable K (hconn u v)
  have hle := hli.fintype_card_le_finrank
  rwa [Fintype.card_fin, huv] at hle

/-- **Biggs's diameter-dimension sandwich**: over a field `K` of characteristic zero, for every
connected simple graph `G` on a nonempty finite vertex set `V`,
`G.diam + 1 ≤ Module.finrank K (G.adjacencyAlgebra K) ≤ Fintype.card V`. -/
theorem diam_add_one_le_finrank_adjacencyAlgebra_and_le_card (K : Type*) [Field K] [CharZero K]
    [Nonempty V] (hconn : G.Connected) :
    G.diam + 1 ≤ Module.finrank K (G.adjacencyAlgebra K) ∧
      Module.finrank K (G.adjacencyAlgebra K) ≤ Fintype.card V :=
  ⟨G.diam_add_one_le_finrank_adjacencyAlgebra K hconn, G.finrank_adjacencyAlgebra_le_card K⟩

end BiggsBound

end DiameterBound

/-! ### Hoffman's polynomial theorem and complete-graph adjacency algebras -/

section HoffmanAndComplete

section Hoffman

/-- Two real matrices that agree on every eigenvector in `hA.eigenvectorBasis` of a real Hermitian
matrix `A` are equal. -/
private lemma matrix_eq_of_mulVec_eigenvectorBasis {V : Type*} [Fintype V] [DecidableEq V]
    {A M N : Matrix V V ℝ} (hA : A.IsHermitian)
    (h : ∀ i : V, M *ᵥ ⇑(hA.eigenvectorBasis i) = N *ᵥ ⇑(hA.eigenvectorBasis i)) :
    M = N := by
  let U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ)
  have hMU : M * U = N * U := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hA.eigenvectorUnitary_mulVec]
    exact h j
  calc M = M * (U * star U) := by simp [U]
    _ = (M * U) * star U := (Matrix.mul_assoc M U (star U)).symm
    _ = (N * U) * star U := by rw [hMU]
    _ = N * (U * star U) := Matrix.mul_assoc N U (star U)
    _ = N := by simp [U]

/-- Evaluating a real polynomial `p(A)` on an eigenvector `A *ᵥ v = μ • v` acts by scalar
multiplication by `p(μ)`. -/
private lemma aeval_mulVec_of_mulVec_eq_smul {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} {v : V → ℝ} {μ : ℝ} (hv : A *ᵥ v = μ • v) (p : ℝ[X]) :
    (Polynomial.aeval A p) *ᵥ v = (Polynomial.eval μ p) • v := by
  have hpow : ∀ m : ℕ, (A ^ m) *ᵥ v = (μ ^ m) • v := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ihm, Matrix.mulVec_smul, hv, smul_smul, pow_succ]
  rw [Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_smul]
  have hsum : ∀ s : Finset ℕ, (∑ i ∈ s, p.coeff i • A ^ i) *ᵥ v =
      ∑ i ∈ s, (p.coeff i • A ^ i) *ᵥ v := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, Matrix.add_mulVec, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mulVec, hpow, smul_smul]

/-- On a nonempty finite connected `k`-regular graph `G`, every real eigenvector of
`G.adjMatrix ℝ` with eigenvalue `k` is constant. -/
private lemma exists_const_of_adjMatrix_mulVec_eq_degree {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree k)
    {x : V → ℝ} (hx : G.adjMatrix ℝ *ᵥ x = (k : ℝ) • x) :
    ∃ c : ℝ, x = Function.const V c := by
  classical
  obtain ⟨u₀, -, hu₀_max⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  refine ⟨x u₀, ?_⟩
  have hstep : ∀ {u w : V}, x u = x u₀ → G.Adj u w → x w = x u₀ := by
    intro u w hu hadj
    have hrow := congrFun hx u
    rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, hu] at hrow
    have hcard : (G.neighborFinset u).card = k := by
      rw [card_neighborFinset_eq_degree, hreg u]
    have hsum_const : ∑ z ∈ G.neighborFinset u, x u₀ = (k : ℝ) * x u₀ := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have hdiff : ∑ z ∈ G.neighborFinset u, (x u₀ - x z) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_const, hrow, sub_self]
    have hnonneg : ∀ z ∈ G.neighborFinset u, 0 ≤ x u₀ - x z :=
      fun z _ ↦ sub_nonneg.mpr (hu₀_max z (Finset.mem_univ z))
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff
    exact (sub_eq_zero.mp (hall w ((G.mem_neighborFinset u w).mpr hadj))).symm
  have hwalk : ∀ {u v : V} (p : G.Walk u v), x u = x u₀ → x v = x u₀ := by
    intro u v p
    induction p with
    | nil => exact id
    | cons hadj p ih => exact fun hu ↦ ih (hstep hu hadj)
  ext v
  obtain ⟨p⟩ := hconn u₀ v
  exact hwalk p rfl

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj]

/-- **Hoffman's Polynomial Theorem**: for a simple graph `G` on a nonempty finite vertex set `V`,
the real all-ones matrix `allOnesMatrix V ℝ` belongs to `G.adjacencyAlgebra ℝ` if and only if `G`
is connected and regular (`∃ k : ℕ, G.IsRegularOfDegree k`). -/
theorem allOnesMatrix_mem_adjacencyAlgebra_iff :
    allOnesMatrix V ℝ ∈ G.adjacencyAlgebra ℝ ↔
      G.Connected ∧ ∃ k : ℕ, G.IsRegularOfDegree k := by
  refine ⟨fun hJ ↦ ?_, ?_⟩
  · obtain ⟨p, hp⟩ := G.mem_adjacencyAlgebra_iff_exists_polynomial.mp hJ
    refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
    · by_contra hnot
      have hval := congrFun (congrFun hp u) v
      rw [Polynomial.aeval_eq_sum_range, Matrix.sum_apply, allOnesMatrix_apply] at hval
      have hzero : ∑ i ∈ Finset.range (p.natDegree + 1),
          (p.coeff i • (G.adjMatrix ℝ) ^ i) u v = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [Matrix.smul_apply, G.adjMatrix_pow_apply_eq_card_walk]
        have hempty : IsEmpty {q : G.Walk u v | q.length = i} :=
          ⟨fun ⟨q, _⟩ ↦ hnot q.reachable⟩
        simp
      rw [hzero] at hval
      exact zero_ne_one hval
    · obtain ⟨u₀⟩ := ‹Nonempty V›
      refine ⟨G.degree u₀, fun v ↦ ?_⟩
      have hcomm := mul_comm_of_mem_adjacencyAlgebra (G.adjMatrix_mem_adjacencyAlgebra ℝ) hJ
      have hentry := congrFun (congrFun hcomm u₀) v
      have hlhs : (G.adjMatrix ℝ * allOnesMatrix V ℝ) u₀ v = (G.degree u₀ : ℝ) := by
        rw [G.adjMatrix_mul_apply]
        simp [card_neighborFinset_eq_degree]
      have hrhs : (allOnesMatrix V ℝ * G.adjMatrix ℝ) u₀ v = (G.degree v : ℝ) := by
        rw [G.mul_adjMatrix_apply]
        simp [card_neighborFinset_eq_degree]
      rw [hlhs, hrhs] at hentry
      exact Nat.cast_injective hentry.symm
  · rintro ⟨hconn, k, hreg⟩
    have hA : (G.adjMatrix ℝ).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
    let ev := hA.eigenvalues
    let S : Finset ℝ := (Finset.univ.image ev).erase (k : ℝ)
    let H : ℝ[X] := ∏ μ ∈ S, (Polynomial.X - Polynomial.C μ)
    have hHk_ne : Polynomial.eval (k : ℝ) H ≠ 0 := by
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun μ hμ ↦ ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
      exact fun hkeq ↦ (Finset.mem_erase.mp hμ).1 hkeq.symm
    let P : ℝ[X] := Polynomial.C ((Fintype.card V : ℝ) / Polynomial.eval (k : ℝ) H) * H
    rw [G.mem_adjacencyAlgebra_iff_exists_polynomial]
    refine ⟨P, matrix_eq_of_mulVec_eigenvectorBasis hA fun i ↦ ?_⟩
    let v : V → ℝ := ⇑(hA.eigenvectorBasis i)
    have hv_def : ⇑(hA.eigenvectorBasis i) = v := rfl
    have hv : G.adjMatrix ℝ *ᵥ v = ev i • v := hA.mulVec_eigenvectorBasis i
    rw [hv_def, aeval_mulVec_of_mulVec_eq_smul hv P]
    by_cases hik : ev i = (k : ℝ)
    · rw [hik] at hv ⊢
      obtain ⟨c, hc⟩ := exists_const_of_adjMatrix_mulVec_eq_degree hconn hreg hv
      have hPk : Polynomial.eval (k : ℝ) P = (Fintype.card V : ℝ) := by
        simp [P, div_mul_cancel₀ _ hHk_ne]
      rw [hPk, hc]
      ext u
      simp [Matrix.mulVec, dotProduct, Function.const_apply]
    · have hiS : ev i ∈ S :=
        Finset.mem_erase.mpr ⟨hik, Finset.mem_image_of_mem ev (Finset.mem_univ i)⟩
      have hH_zero : Polynomial.eval (ev i) H = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero hiS (by simp)
      have hP_zero : Polynomial.eval (ev i) P = 0 := by simp [P, hH_zero]
      rw [hP_zero, zero_smul]
      have hsum_v : ∑ u : V, v u = 0 := by
        have h1 : G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = (k : ℝ) • (1 : V → ℝ) := by
          ext u
          simpa using G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := u)
        have hsymm : (G.adjMatrix ℝ *ᵥ (1 : V → ℝ)) ⬝ᵥ v =
            (1 : V → ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) := by
          have hs := hA.star_dotProduct_mulVec_comm (1 : V → ℝ) v
          simpa [dotProduct_comm] using hs.symm
        rw [h1, hv, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hsymm
        have hdiff : ((k : ℝ) - ev i) * ((1 : V → ℝ) ⬝ᵥ v) = 0 := by linarith
        have hne : (k : ℝ) - ev i ≠ 0 := sub_ne_zero.mpr (Ne.symm hik)
        have hdot := (mul_eq_zero.mp hdiff).resolve_left hne
        simpa [dotProduct] using hdot
      ext u
      simp [Matrix.mulVec, dotProduct, one_mul, hsum_v]

end Hoffman

/-- For any commutative ring `R`, the adjacency matrix of the complete graph `⊤ : SimpleGraph V`
equals `allOnesMatrix V R - 1`. -/
theorem adjMatrix_top_eq_allOnesMatrix_sub_one {V : Type*} [DecidableEq V]
    (R : Type*) [CommRing R] :
    (⊤ : SimpleGraph V).adjMatrix R = allOnesMatrix V R - 1 := by
  ext u v; by_cases huv : u = v <;> simp [huv]

section CompleteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Complete graph quadratic identity**: over any commutative ring `R` on a finite vertex set `V`
of cardinality `n = Fintype.card V`, the complete-graph adjacency matrix satisfies
`A_⊤ ^ 2 = (n - 2) • A_⊤ + (n - 1) • 1`. -/
theorem adjMatrix_top_sq (R : Type*) [CommRing R] :
    ((⊤ : SimpleGraph V).adjMatrix R) ^ 2 =
      ((Fintype.card V : R) - 2) • (⊤ : SimpleGraph V).adjMatrix R +
        ((Fintype.card V : R) - 1) • (1 : Matrix V V R) := by
  let J := allOnesMatrix V R
  have htop : (⊤ : SimpleGraph V).adjMatrix R = J - 1 := adjMatrix_top_eq_allOnesMatrix_sub_one R
  have hJ2 : J * J = (Fintype.card V : R) • J := allOnesMatrix_mul_allOnesMatrix V R
  rw [htop, sq]
  ext u v
  have hmul : ((J - 1) * (J - 1)) u v = (J * J - J - J + 1) u v := by
    rw [sub_mul, mul_sub, mul_sub, Matrix.mul_one, Matrix.one_mul, mul_one, sub_add]
  rw [hmul]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, hJ2, smul_eq_mul, J,
    allOnesMatrix_apply]
  ring

/-- Over any field `K` and finite vertex set `V` with `2 ≤ Fintype.card V` (`[Nontrivial V]`), the
adjacency algebra of the complete graph `⊤ : SimpleGraph V` has dimension `2`. -/
theorem finrank_adjacencyAlgebra_top (K : Type*) [Field K] [Nontrivial V] :
    Module.finrank K ((⊤ : SimpleGraph V).adjacencyAlgebra K) = 2 := by
  let G : SimpleGraph V := ⊤
  let A : Matrix V V K := G.adjMatrix K
  let b : Fin 2 → G.adjacencyAlgebra K :=
    ![1, G.adjMatrixElem K]
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hli : LinearIndependent K b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcval : (G.adjacencyAlgebra K).val (∑ i, c i • b i) = 0 := by
      rw [hc, map_zero]
    rw [map_sum, Fin.sum_univ_two] at hcval
    have hdiag := congrFun (congrFun hcval u) u
    have hoff := congrFun (congrFun hcval u) v
    have hc0 : c 0 = 0 := by
      simpa [b, A, G] using hdiag
    have hc1 : c 1 = 0 := by
      simpa [b, A, G, huv, hc0] using hoff
    intro i
    fin_cases i <;> assumption
  have hpow : ∀ m : ℕ, ∃ x y : K, A ^ m = x • (1 : Matrix V V K) + y • A := by
    intro m
    induction m with
    | zero => exact ⟨1, 0, by simp⟩
    | succ m ihm =>
      obtain ⟨x, y, hm⟩ := ihm
      refine ⟨y * ((Fintype.card V : K) - 1), x + y * ((Fintype.card V : K) - 2), ?_⟩
      have hsq : A * A = ((Fintype.card V : K) - 2) • A + ((Fintype.card V : K) - 1) • 1 := by
        simpa [sq, A, G] using adjMatrix_top_sq (V := V) K
      rw [pow_succ, hm, add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, hsq,
        smul_add, smul_smul, smul_smul, add_smul]
      abel
  have hspan : Submodule.span K (Set.range b) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨M, hM⟩ -
    obtain ⟨p, hp⟩ := G.mem_adjacencyAlgebra_iff_exists_polynomial.mp hM
    have hp_mem : ∀ q : K[X],
        (⟨Polynomial.aeval A q, G.mem_adjacencyAlgebra_iff_exists_polynomial.mpr ⟨q, rfl⟩⟩ :
          G.adjacencyAlgebra K) ∈ Submodule.span K (Set.range b) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ h₁ h₂ =>
        have hadd : (⟨Polynomial.aeval A (q₁ + q₂),
              G.mem_adjacencyAlgebra_iff_exists_polynomial.mpr ⟨q₁ + q₂, rfl⟩⟩ :
              G.adjacencyAlgebra K) =
            ⟨Polynomial.aeval A q₁,
              G.mem_adjacencyAlgebra_iff_exists_polynomial.mpr ⟨q₁, rfl⟩⟩ +
            ⟨Polynomial.aeval A q₂,
              G.mem_adjacencyAlgebra_iff_exists_polynomial.mpr ⟨q₂, rfl⟩⟩ := by
          ext
          simp
        rw [hadd]
        exact Submodule.add_mem _ h₁ h₂
      | monomial m c =>
        obtain ⟨x, y, hm⟩ := hpow m
        have hmon : (⟨Polynomial.aeval A (Polynomial.monomial m c),
              G.mem_adjacencyAlgebra_iff_exists_polynomial.mpr ⟨_, rfl⟩⟩ :
              G.adjacencyAlgebra K) = (c * x) • b 0 + (c * y) • b 1 := by
          apply Subtype.ext
          change Polynomial.aeval A (Polynomial.monomial m c) =
            (c * x) • (1 : Matrix V V K) + (c * y) • A
          rw [Polynomial.aeval_monomial, ← Algebra.smul_def, hm, smul_add, smul_smul, smul_smul]
        rw [hmon]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    have hM_eq : (⟨M, hM⟩ : G.adjacencyAlgebra K) =
        ⟨Polynomial.aeval A p, G.mem_adjacencyAlgebra_iff_exists_polynomial.mpr ⟨p, rfl⟩⟩ :=
      Subtype.ext hp.symm
    rw [hM_eq]
    exact hp_mem p
  exact le_antisymm
    ((finrank_le_of_span_eq_top hspan).trans_eq (Fintype.card_fin 2))
    (by simpa using hli.fintype_card_le_finrank)

end CompleteGraph

/-! ### Concrete `[Nontrivial]` witnesses on `Fin 3` -/

section FinThreeWitnesses

/-- Positive witness on `Fin 3`: `⊤ : SimpleGraph (Fin 3)` is connected and `2`-regular, so
`allOnesMatrix (Fin 3) ℝ ∈ (⊤ : SimpleGraph (Fin 3)).adjacencyAlgebra ℝ`. -/
theorem allOnesMatrix_mem_adjacencyAlgebra_top_fin_three :
    allOnesMatrix (Fin 3) ℝ ∈ (⊤ : SimpleGraph (Fin 3)).adjacencyAlgebra ℝ := by
  rw [allOnesMatrix_mem_adjacencyAlgebra_iff]
  exact ⟨connected_top, 2, fun v ↦ by fin_cases v <;> decide⟩

/-- Connected non-regular negative witness on `Fin 3`: `pathGraph 3` (`0 - 1 - 2`) is connected,
but vertex `0` has degree `1` while vertex `1` has degree `2`, so
`allOnesMatrix (Fin 3) ℝ ∉ (pathGraph 3).adjacencyAlgebra ℝ`. -/
theorem not_allOnesMatrix_mem_adjacencyAlgebra_pathGraph_three :
    (pathGraph 3).Connected ∧
      allOnesMatrix (Fin 3) ℝ ∉ (pathGraph 3).adjacencyAlgebra ℝ := by
  refine ⟨connected_pathGraph_add_one 2, fun hmem ↦ ?_⟩
  obtain ⟨_, k, hreg⟩ := (allOnesMatrix_mem_adjacencyAlgebra_iff (pathGraph 3)).mp hmem
  have hdeg0 : (pathGraph 3).degree 0 = 1 := by decide
  have hdeg1 : (pathGraph 3).degree 1 = 2 := by decide
  have hk0 : k = 1 := (hreg 0).symm.trans hdeg0
  have hk1 : k = 2 := (hreg 1).symm.trans hdeg1
  omega

/-- Regular disconnected negative witness on `Fin 3`: `⊥ : SimpleGraph (Fin 3)` is `0`-regular,
but is disconnected on `Fin 3`, so
`allOnesMatrix (Fin 3) ℝ ∉ (⊥ : SimpleGraph (Fin 3)).adjacencyAlgebra ℝ`. -/
theorem not_allOnesMatrix_mem_adjacencyAlgebra_bot_fin_three :
    (⊥ : SimpleGraph (Fin 3)).IsRegularOfDegree 0 ∧
      allOnesMatrix (Fin 3) ℝ ∉ (⊥ : SimpleGraph (Fin 3)).adjacencyAlgebra ℝ := by
  refine ⟨by simp, fun hmem ↦ ?_⟩
  obtain ⟨hconn, _⟩ :=
    (allOnesMatrix_mem_adjacencyAlgebra_iff (⊥ : SimpleGraph (Fin 3))).mp hmem
  exact not_connected_bot hconn

/-- Combined `[Nontrivial]` non-vacuity and non-tautology witness on `Fin 3` for
`SimpleGraph.adjacencyAlgebra` and Hoffman's criterion. -/
theorem exists_and_not_mem_adjacencyAlgebra_fin_three :
    Nontrivial (Fin 3) ∧
      (∃ G : SimpleGraph (Fin 3), ∃ _ : DecidableRel G.Adj,
        allOnesMatrix (Fin 3) ℝ ∈ G.adjacencyAlgebra ℝ) ∧
      (∃ G : SimpleGraph (Fin 3), ∃ _ : DecidableRel G.Adj,
        G.Connected ∧ allOnesMatrix (Fin 3) ℝ ∉ G.adjacencyAlgebra ℝ) ∧
      (∃ G : SimpleGraph (Fin 3), ∃ _ : DecidableRel G.Adj,
        (∃ k, G.IsRegularOfDegree k) ∧ allOnesMatrix (Fin 3) ℝ ∉ G.adjacencyAlgebra ℝ) :=
  ⟨inferInstance,
    ⟨⊤, inferInstance, allOnesMatrix_mem_adjacencyAlgebra_top_fin_three⟩,
    ⟨pathGraph 3, inferInstance, not_allOnesMatrix_mem_adjacencyAlgebra_pathGraph_three⟩,
    ⟨⊥, inferInstance, ⟨0, not_allOnesMatrix_mem_adjacencyAlgebra_bot_fin_three.1⟩,
      not_allOnesMatrix_mem_adjacencyAlgebra_bot_fin_three.2⟩⟩

end FinThreeWitnesses

end HoffmanAndComplete

end SimpleGraph
