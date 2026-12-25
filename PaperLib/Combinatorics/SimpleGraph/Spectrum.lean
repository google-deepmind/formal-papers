module

public import PaperLib.Algebra.Polynomial.Parity
public import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.RingTheory.Polynomial.Chebyshev.Divisibility
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.BoxProd
public import TauCeti.Combinatorics.SimpleGraph.Charpoly.Sum

/-!
# Adjacency Characteristic Polynomials, Real Spectra, Box Products, and Path Spectra

This module develops the algebraic and spectral theory of adjacency characteristic polynomials of
finite simple graphs, real Hermitian adjacency eigenvalues, Cartesian (box) product adjacency
matrices, and path-graph Chebyshev/trigonometric spectra on top of
`Mathlib.Combinatorics.SimpleGraph.AdjMatrix`, `Mathlib.Analysis.Matrix.Spectrum`,
`TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues`,
`PaperLib.Algebra.Polynomial.Parity`, `PaperLib.LinearAlgebra.Matrix.BlockDeterminant`, and
`TauCeti.RingTheory.Polynomial.Chebyshev.Divisibility`.

## Main declarations

- **Signed adjacency characteristic polynomial**: `SimpleGraph.signedAdjCharpoly`,
  `SimpleGraph.signedAdjCharpoly_eq_neg_one_pow_mul_charpoly`,
  `SimpleGraph.aeval_signedAdjCharpoly`, `SimpleGraph.eval_signedAdjCharpoly`,
  `SimpleGraph.map_det_adjMatrix`, `SimpleGraph.signedAdjCharpoly_map`,
  `SimpleGraph.Iso.signedAdjCharpoly_eq`, `SimpleGraph.leadingCoeff_signedAdjCharpoly`,
  `SimpleGraph.natDegree_signedAdjCharpoly`.
- **Real Hermitian adjacency spectrum** (extending `SimpleGraph.adjEigenvalues` from
  `TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues`):
  `SimpleGraph.isHermitian_adjMatrix_real`, `SimpleGraph.roots_charpoly_adjMatrix_real`,
  `SimpleGraph.charpoly_adjMatrix_real_eq_prod`, `SimpleGraph.signedAdjCharpoly_real_eq_prod`,
  `SimpleGraph.det_adjMatrix_real_eq_prod_adjEigenvalues`,
  `SimpleGraph.sum_adjEigenvalues_eq_zero`, `SimpleGraph.Iso.adjEigenvalues_eq`.
- **Cartesian (box) products**: `SimpleGraph.instDecidableRelBoxProdAdj`,
  `SimpleGraph.boxProdBlockMatrix`,
  `SimpleGraph.boxProdBlockMatrix_eq_diagBlockOverride`, `SimpleGraph.comp_boxProdBlockMatrix`,
  `SimpleGraph.det_adjMatrix_boxProd_eq_det_aeval_neg_signedAdjCharpoly`,
  `SimpleGraph.det_adjMatrix_boxProd_comm`, `SimpleGraph.det_adjMatrix_boxProd_real_eq_prod_add`.
- **Path-graph Chebyshev, parity, Shi, and trigonometric spectra**:
  `SimpleGraph.charpoly_adjMatrix_pathGraph_add_two`,
  `SimpleGraph.charpoly_adjMatrix_pathGraph_eq_chebyshev_S`,
  `SimpleGraph.isEven_signedAdjCharpoly_pathGraph`, `SimpleGraph.isOdd_signedAdjCharpoly_pathGraph`,
  `SimpleGraph.signedAdjCharpoly_pathGraph_eq_mul_sub_mul`,
  `SimpleGraph.signedAdjCharpoly_pathGraph_dvd_add_add_sub`,
  `SimpleGraph.signedAdjCharpoly_pathGraph_dvd_mul_succ_sub_one`, `SimpleGraph.pathAdjEigenvalue`,
  `SimpleGraph.adjEigenvalues_pathGraph_eq_pathAdjEigenvalue`,
  `SimpleGraph.signedAdjCharpoly_pathGraph_real_eq_prod`.
- **Concrete integer witnesses**: `SimpleGraph.det_adjMatrix_pathGraph_two`,
  `SimpleGraph.det_adjMatrix_pathGraph_three`, `SimpleGraph.signedAdjCharpoly_pathGraph_three`,
  `SimpleGraph.signedAdjCharpoly_completeGraph_fin_three` and parity-separation witnesses.
-/

public section

open scoped Polynomial

namespace SimpleGraph

/-! ### 1. Signed Adjacency Characteristic Polynomial -/

section SignedAdjCharpoly

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The signed adjacency characteristic polynomial `det (A(G) - X · I)` of a finite simple graph
`G` over a commutative ring `R`. -/
noncomputable def signedAdjCharpoly (G : SimpleGraph V) (R : Type*) [CommRing R]
    [DecidableRel G.Adj] : R[X] :=
  ((G.adjMatrix R).map Polynomial.C - (Polynomial.X : R[X]) • (1 : Matrix V V R[X])).det

/-- Definitional expansion of `SimpleGraph.signedAdjCharpoly`. -/
theorem signedAdjCharpoly_def (G : SimpleGraph V) (R : Type*) [CommRing R] [DecidableRel G.Adj] :
    G.signedAdjCharpoly R =
      ((G.adjMatrix R).map Polynomial.C - (Polynomial.X : R[X]) • (1 : Matrix V V R[X])).det := by
  rfl

/-- The signed adjacency characteristic polynomial relates to Mathlib's monic characteristic
polynomial `Matrix.charpoly` by the sign factor `(-1) ^ Fintype.card V`. -/
theorem signedAdjCharpoly_eq_neg_one_pow_mul_charpoly (G : SimpleGraph V) (R : Type*) [CommRing R]
    [DecidableRel G.Adj] :
    G.signedAdjCharpoly R = (-1 : R[X]) ^ Fintype.card V * (G.adjMatrix R).charpoly := by
  have hmat :
      (G.adjMatrix R).map Polynomial.C - (Polynomial.X : R[X]) • (1 : Matrix V V R[X]) =
        -(G.adjMatrix R).charmatrix := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.charmatrix_apply_eq]
    · simp [Matrix.charmatrix_apply_ne, hij]
  rw [signedAdjCharpoly_def, hmat, Matrix.det_neg, Matrix.charpoly]

/-- Inverse sign relation expressing `(G.adjMatrix R).charpoly` in terms of
`G.signedAdjCharpoly R`. -/
theorem charpoly_adjMatrix_eq_neg_one_pow_mul_signedAdjCharpoly (G : SimpleGraph V) (R : Type*)
    [CommRing R] [DecidableRel G.Adj] :
    (G.adjMatrix R).charpoly = (-1 : R[X]) ^ Fintype.card V * G.signedAdjCharpoly R := by
  rw [signedAdjCharpoly_eq_neg_one_pow_mul_charpoly, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_mul]

/-- Algebra evaluation of `G.signedAdjCharpoly R` in any (possibly noncommutative) `R`-algebra `A`
differs from `aeval a (G.adjMatrix R).charpoly` by `(-1 : A) ^ Fintype.card V`. -/
theorem aeval_signedAdjCharpoly_eq_neg_one_pow_mul_aeval_charpoly (G : SimpleGraph V) (R : Type*)
    [CommRing R] [DecidableRel G.Adj] {A : Type*} [Ring A] [Algebra R A] (a : A) :
    Polynomial.aeval a (G.signedAdjCharpoly R) =
      (-1 : A) ^ Fintype.card V * Polynomial.aeval a (G.adjMatrix R).charpoly := by
  rw [signedAdjCharpoly_eq_neg_one_pow_mul_charpoly, map_mul, map_pow, map_neg, map_one]

/-- Evaluating `G.signedAdjCharpoly R` at `a` in any commutative `R`-algebra `A` computes
`det (A(G) - a · I)` in `A`. -/
theorem aeval_signedAdjCharpoly (G : SimpleGraph V) (R : Type*) [CommRing R] [DecidableRel G.Adj]
    {A : Type*} [CommRing A] [Algebra R A] (a : A) :
    Polynomial.aeval a (G.signedAdjCharpoly R) =
      ((G.adjMatrix R).map (algebraMap R A) - a • (1 : Matrix V V A)).det := by
  rw [signedAdjCharpoly_def]
  change (Polynomial.aeval a).toRingHom _ = _
  rw [RingHom.map_det]
  congr 1; ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Evaluating `G.signedAdjCharpoly R` at `x : R` computes `det (A(G) - x · I)`. -/
@[grind =]
theorem eval_signedAdjCharpoly (G : SimpleGraph V) (R : Type*) [CommRing R] [DecidableRel G.Adj]
    (x : R) :
    (G.signedAdjCharpoly R).eval x = (G.adjMatrix R - x • (1 : Matrix V V R)).det := by
  simpa using G.aeval_signedAdjCharpoly R (A := R) x

/-- Evaluating `G.signedAdjCharpoly R` at `0` recovers `(G.adjMatrix R).det`. -/
@[simp, grind =]
theorem eval_zero_signedAdjCharpoly (G : SimpleGraph V) (R : Type*) [CommRing R]
    [DecidableRel G.Adj] :
    (G.signedAdjCharpoly R).eval 0 = (G.adjMatrix R).det := by
  rw [eval_signedAdjCharpoly]; simp

/-- Applying a ring homomorphism `f : R →+* S` to `(G.adjMatrix R).det` yields
`(G.adjMatrix S).det`. -/
theorem map_det_adjMatrix (G : SimpleGraph V) {R S : Type*} [CommRing R] [CommRing S]
    [DecidableRel G.Adj] (f : R →+* S) :
    f (G.adjMatrix R).det = (G.adjMatrix S).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, adjMatrix_map]

/-- Mapping the coefficients of `G.signedAdjCharpoly R` along a ring homomorphism `f : R →+* S`
yields `G.signedAdjCharpoly S`. -/
@[simp, grind =]
theorem signedAdjCharpoly_map (G : SimpleGraph V) {R S : Type*} [CommRing R] [CommRing S]
    [DecidableRel G.Adj] (f : R →+* S) :
    (G.signedAdjCharpoly R).map f = G.signedAdjCharpoly S := by
  rw [signedAdjCharpoly_eq_neg_one_pow_mul_charpoly, signedAdjCharpoly_eq_neg_one_pow_mul_charpoly,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one,
    ← Matrix.charpoly_map, adjMatrix_map]

/-- Isomorphic finite simple graphs have equal adjacency determinants over every commutative ring
`R`. -/
theorem Iso.det_adjMatrix_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (R : Type*) [CommRing R] :
    (G.adjMatrix R).det = (H.adjMatrix R).det := by
  rw [← e.reindex_adjMatrix R, Matrix.det_reindex_self]

/-- Isomorphic finite simple graphs have equal signed adjacency characteristic polynomials over
every commutative ring `R`. -/
theorem Iso.signedAdjCharpoly_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (R : Type*) [CommRing R] :
    G.signedAdjCharpoly R = H.signedAdjCharpoly R := by
  rw [signedAdjCharpoly_eq_neg_one_pow_mul_charpoly, signedAdjCharpoly_eq_neg_one_pow_mul_charpoly,
    Fintype.card_congr e.toEquiv, e.charpoly_adjMatrix_eq R]

/-- The signed adjacency characteristic polynomial of a simple graph on an empty vertex type
equals `1`. -/
@[simp]
theorem signedAdjCharpoly_isEmpty [IsEmpty V] (G : SimpleGraph V) (R : Type*) [CommRing R]
    [DecidableRel G.Adj] :
    G.signedAdjCharpoly R = 1 := by
  rw [signedAdjCharpoly_eq_neg_one_pow_mul_charpoly, Fintype.card_eq_zero, pow_zero, one_mul,
    Matrix.charpoly_isEmpty]

/-- The signed adjacency characteristic polynomial of the edgeless graph `⊥` on `V` is
`(-X) ^ Fintype.card V`. -/
@[simp]
theorem signedAdjCharpoly_bot (R : Type*) [CommRing R] [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).signedAdjCharpoly R = (-Polynomial.X) ^ Fintype.card V := by
  have hbot : (⊥ : SimpleGraph V).adjMatrix R = 0 := by ext i j; simp [adjMatrix_apply]
  rw [signedAdjCharpoly_eq_neg_one_pow_mul_charpoly, hbot, Matrix.charpoly_zero, ← mul_pow,
    neg_one_mul]

/-- The leading coefficient of `G.signedAdjCharpoly R` over any commutative ring `R` is
`(-1) ^ Fintype.card V`. -/
@[simp]
theorem leadingCoeff_signedAdjCharpoly (G : SimpleGraph V) (R : Type*) [CommRing R]
    [DecidableRel G.Adj] :
    (G.signedAdjCharpoly R).leadingCoeff = (-1 : R) ^ Fintype.card V := by
  nontriviality R
  rw [signedAdjCharpoly_eq_neg_one_pow_mul_charpoly]
  have hmonic : (G.adjMatrix R).charpoly.Monic := Matrix.charpoly_monic _
  have hc : (-1 : R[X]) ^ Fintype.card V = Polynomial.C ((-1 : R) ^ Fintype.card V) := by simp
  rw [hc, Polynomial.leadingCoeff_mul' (by
    rw [Polynomial.leadingCoeff_C, hmonic.leadingCoeff, mul_one]
    exact (isUnit_neg_one.pow _).ne_zero), Polynomial.leadingCoeff_C, hmonic.leadingCoeff, mul_one]

/-- Over any nontrivial commutative ring `R`, the natural degree of `G.signedAdjCharpoly R` equals
`Fintype.card V`. -/
@[simp, grind =]
theorem natDegree_signedAdjCharpoly (G : SimpleGraph V) (R : Type*) [CommRing R] [Nontrivial R]
    [DecidableRel G.Adj] :
    (G.signedAdjCharpoly R).natDegree = Fintype.card V := by
  rw [signedAdjCharpoly_eq_neg_one_pow_mul_charpoly]
  have hmonic : (G.adjMatrix R).charpoly.Monic := Matrix.charpoly_monic _
  have hc : (-1 : R[X]) ^ Fintype.card V = Polynomial.C ((-1 : R) ^ Fintype.card V) := by simp
  rw [hc, Polynomial.natDegree_mul' (by
    rw [Polynomial.leadingCoeff_C, hmonic.leadingCoeff, mul_one]
    exact (isUnit_neg_one.pow _).ne_zero), Polynomial.natDegree_C, zero_add,
    Matrix.charpoly_natDegree_eq_dim]

/-- Over any nontrivial commutative ring `R`, `G.signedAdjCharpoly R` is nonzero. -/
theorem signedAdjCharpoly_ne_zero (G : SimpleGraph V) (R : Type*) [CommRing R] [Nontrivial R]
    [DecidableRel G.Adj] :
    G.signedAdjCharpoly R ≠ 0 := by
  intro h
  have hlc := G.leadingCoeff_signedAdjCharpoly R
  rw [h, Polynomial.leadingCoeff_zero] at hlc
  exact (isUnit_neg_one.pow (Fintype.card V)).ne_zero hlc.symm

/-- Over any nontrivial commutative ring `R`, the degree of `G.signedAdjCharpoly R` equals
`(Fintype.card V : WithBot ℕ)`. -/
@[simp]
theorem degree_signedAdjCharpoly (G : SimpleGraph V) (R : Type*) [CommRing R] [Nontrivial R]
    [DecidableRel G.Adj] :
    (G.signedAdjCharpoly R).degree = Fintype.card V := by
  rw [Polynomial.degree_eq_natDegree (G.signedAdjCharpoly_ne_zero R), natDegree_signedAdjCharpoly]

end SignedAdjCharpoly

/-! ### 2. Real Hermitian Adjacency Spectrum -/

section RealSpectrum

/-- The real adjacency matrix of any simple graph is Hermitian. -/
theorem isHermitian_adjMatrix_real {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ).IsHermitian :=
  G.isHermitian_adjMatrix ℝ

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The multiset of real roots of `(G.adjMatrix ℝ).charpoly` coincides with the multiset of entries
of `G.adjEigenvalues`. -/
theorem roots_charpoly_adjMatrix_real (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((G.adjMatrix ℝ).charpoly).roots = Multiset.map G.adjEigenvalues Finset.univ.val := by
  simpa [adjEigenvalues_def] using (G.isHermitian_adjMatrix ℝ).roots_charpoly_eq_eigenvalues₀

/-- Linear factorization of `(G.adjMatrix ℝ).charpoly` over `ℝ` into its real adjacency
eigenvalues. -/
theorem charpoly_adjMatrix_real_eq_prod (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ).charpoly =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (G.adjEigenvalues i)) := by
  simpa [adjEigenvalues_def] using (G.isHermitian_adjMatrix ℝ).charpoly_eq_prod_eigenvalues₀

/-- Signed monic factorization of `G.signedAdjCharpoly ℝ` in terms of `G.adjEigenvalues`. -/
theorem signedAdjCharpoly_real_eq_neg_one_pow_mul_prod (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.signedAdjCharpoly ℝ =
      (-1 : ℝ[X]) ^ Fintype.card V *
        ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (G.adjEigenvalues i)) := by
  rw [signedAdjCharpoly_eq_neg_one_pow_mul_charpoly, charpoly_adjMatrix_real_eq_prod]

/-- Root-factorization of `G.signedAdjCharpoly ℝ` as `∏ i, (C (λᵢ) - X)` over `G.adjEigenvalues`.
-/
theorem signedAdjCharpoly_real_eq_prod (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.signedAdjCharpoly ℝ =
      ∏ i : Fin (Fintype.card V), (Polynomial.C (G.adjEigenvalues i) - Polynomial.X) := by
  rw [signedAdjCharpoly_real_eq_neg_one_pow_mul_prod]
  have hpow : (-1 : ℝ[X]) ^ Fintype.card V = ∏ _i : Fin (Fintype.card V), (-1 : ℝ[X]) := by simp
  rw [hpow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ by ring

/-- Every real adjacency eigenvalue `G.adjEigenvalues i` is a root of `(G.adjMatrix ℝ).charpoly`.
-/
@[simp, grind =]
theorem eval_charpoly_adjMatrix_adjEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    ((G.adjMatrix ℝ).charpoly).eval (G.adjEigenvalues i) = 0 := by
  rw [charpoly_adjMatrix_real_eq_prod, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- Every real adjacency eigenvalue `G.adjEigenvalues i` is a root of `G.signedAdjCharpoly ℝ`. -/
@[simp, grind =]
theorem eval_signedAdjCharpoly_adjEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    (G.signedAdjCharpoly ℝ).eval (G.adjEigenvalues i) = 0 := by
  rw [signedAdjCharpoly_eq_neg_one_pow_mul_charpoly, Polynomial.eval_mul,
    eval_charpoly_adjMatrix_adjEigenvalues, mul_zero]

/-- The determinant of `G.adjMatrix ℝ` equals the product of its real adjacency eigenvalues. -/
theorem det_adjMatrix_real_eq_prod_adjEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ).det = ∏ i : Fin (Fintype.card V), G.adjEigenvalues i := by
  simpa [adjEigenvalues_def] using (G.isHermitian_adjMatrix ℝ).det_eq_prod_eigenvalues₀

/-- The sum of the real adjacency eigenvalues of any finite simple graph is `0`. -/
theorem sum_adjEigenvalues_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), G.adjEigenvalues i = 0 :=
  G.sum_adjEigenvalues

/-- Isomorphic finite simple graphs are cospectral: their ordered real adjacency eigenvalue tuples
agree up to `finCongr` along the cardinality equivalence. -/
theorem Iso.adjEigenvalues_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    G.adjEigenvalues = H.adjEigenvalues ∘ finCongr (Fintype.card_congr e.toEquiv) := by
  have hlist : List.ofFn G.adjEigenvalues = List.ofFn H.adjEigenvalues := by
    rw [adjEigenvalues_def, adjEigenvalues_def,
      ← G.isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀,
      ← H.isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀,
      e.charpoly_adjMatrix_eq ℝ]
  funext i
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hiW : i.val < Fintype.card W := Fintype.card_congr e.toEquiv ▸ i.isLt
  simp only [List.getElem?_ofFn, i.isLt, hiW, ↓reduceDIte, Option.some.injEq] at hget
  exact hget.trans (congrArg H.adjEigenvalues (Fin.ext rfl))

end RealSpectrum

/-! ### 3. Adjacency Matrix, Block Matrix, and Determinants of Cartesian (Box) Products -/

section BoxProdMatrix

/-- Decidability of adjacency in the Cartesian (box) product `G □ H` when vertex equality and
factor adjacencies are decidable. -/
instance instDecidableRelBoxProdAdj {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (G □ H).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (G.Adj x.1 y.1 ∧ x.2 = y.2 ∨ H.Adj x.2 y.2 ∧ x.1 = y.1))

section BlockMatrix

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- The `V × V` block matrix over `Matrix W W R` representing the adjacency matrix of the Cartesian
(box) product `G □ H`: diagonal blocks equal `H.adjMatrix R`, off-diagonal blocks at adjacent pairs
of `G` equal `1`, and all remaining blocks equal `0`. -/
def boxProdBlockMatrix (G : SimpleGraph V) (H : SimpleGraph W) (R : Type*) [Zero R] [One R]
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    Matrix V V (Matrix W W R) :=
  Matrix.of fun u v ↦ if u = v then H.adjMatrix R else if G.Adj u v then 1 else 0

/-- Definitional expansion of `SimpleGraph.boxProdBlockMatrix`. -/
theorem boxProdBlockMatrix_def (G : SimpleGraph V) (H : SimpleGraph W) (R : Type*)
    [Zero R] [One R] [DecidableRel G.Adj] [DecidableRel H.Adj] :
    G.boxProdBlockMatrix H R =
      Matrix.of fun u v ↦ if u = v then H.adjMatrix R else if G.Adj u v then 1 else 0 := by
  rfl

/-- Entrywise formula for `SimpleGraph.boxProdBlockMatrix`. -/
theorem boxProdBlockMatrix_apply (G : SimpleGraph V) (H : SimpleGraph W) (R : Type*)
    [Zero R] [One R] [DecidableRel G.Adj] [DecidableRel H.Adj] (u v : V) :
    G.boxProdBlockMatrix H R u v =
      if u = v then H.adjMatrix R else if G.Adj u v then 1 else 0 := by
  rfl

/-- Every diagonal block `(u, u)` of `G.boxProdBlockMatrix H R` equals `H.adjMatrix R`. -/
@[simp, grind =]
theorem boxProdBlockMatrix_apply_self (G : SimpleGraph V) (H : SimpleGraph W) (R : Type*)
    [Zero R] [One R] [DecidableRel G.Adj] [DecidableRel H.Adj] (u : V) :
    G.boxProdBlockMatrix H R u u = H.adjMatrix R := by
  simp [boxProdBlockMatrix_apply]

/-- Every off-diagonal block `(u, v)` of `G.boxProdBlockMatrix H R` with `G.Adj u v` equals `1`. -/
@[simp, grind =]
theorem boxProdBlockMatrix_apply_of_adj {G : SimpleGraph V} (H : SimpleGraph W) (R : Type*)
    [Zero R] [One R] [DecidableRel G.Adj] [DecidableRel H.Adj] {u v : V} (h : G.Adj u v) :
    G.boxProdBlockMatrix H R u v = 1 := by
  simp [boxProdBlockMatrix_apply, G.ne_of_adj h, h]

/-- Every off-diagonal block `(u, v)` of `G.boxProdBlockMatrix H R` with `u ≠ v` and `¬ G.Adj u v`
equals `0`. -/
@[simp, grind =]
theorem boxProdBlockMatrix_apply_of_ne_of_not_adj {G : SimpleGraph V} (H : SimpleGraph W)
    (R : Type*) [Zero R] [One R] [DecidableRel G.Adj] [DecidableRel H.Adj] {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.boxProdBlockMatrix H R u v = 0 := by
  simp [boxProdBlockMatrix_apply, hne, hnadj]

/-- Over any semiring `R`, `G.boxProdBlockMatrix H R` coincides with the diagonal-override block
matrix `Matrix.diagBlockOverride (G.adjMatrix R) (H.adjMatrix R)`. -/
theorem boxProdBlockMatrix_eq_diagBlockOverride (G : SimpleGraph V) (H : SimpleGraph W) (R : Type*)
    [Semiring R] [DecidableRel G.Adj] [DecidableRel H.Adj] :
    G.boxProdBlockMatrix H R = Matrix.diagBlockOverride (G.adjMatrix R) (H.adjMatrix R) := by
  ext u v w₁ w₂
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hadj : G.Adj u v <;> simp [huv, hadj, adjMatrix_apply]

/-- Flattening `G.boxProdBlockMatrix H R` via `Matrix.comp` recovers `(G □ H).adjMatrix R`. -/
@[simp]
theorem comp_boxProdBlockMatrix (G : SimpleGraph V) (H : SimpleGraph W) (R : Type*)
    [Zero R] [One R] [DecidableRel G.Adj] [DecidableRel H.Adj] :
    Matrix.comp V V W W R (G.boxProdBlockMatrix H R) = (G □ H).adjMatrix R := by
  ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
  simp only [Matrix.comp_apply, adjMatrix_apply, boxProd_adj]
  by_cases hu : u₁ = u₂
  · subst hu; rw [boxProdBlockMatrix_apply_self, adjMatrix_apply]; simp
  · by_cases hG : G.Adj u₁ u₂
    · rw [boxProdBlockMatrix_apply_of_adj H R hG, Matrix.one_apply]; simp [hu, hG]
    · rw [boxProdBlockMatrix_apply_of_ne_of_not_adj H R hu hG, Matrix.zero_apply]; simp [hu, hG]

end BlockMatrix

/-- Over any commutative ring `R`, `det A(G □ H) = det (q_G(-A(H)))`. -/
theorem det_adjMatrix_boxProd_eq_det_aeval_neg_signedAdjCharpoly {V W : Type*}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (R : Type*) [CommRing R]
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    ((G □ H).adjMatrix R).det =
      (Polynomial.aeval (-H.adjMatrix R) (G.signedAdjCharpoly R)).det := by
  rw [adjMatrix_boxProd, ← Matrix.kroneckerSum_def, Matrix.det_kroneckerSum_eq_det_aeval_neg,
    signedAdjCharpoly_def]

/-- The adjacency determinant of a Cartesian (box) product is symmetric in its factors. -/
theorem det_adjMatrix_boxProd_comm {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W) (R : Type*)
    [CommRing R] [DecidableRel G.Adj] [DecidableRel H.Adj] :
    ((G □ H).adjMatrix R).det = ((H □ G).adjMatrix R).det :=
  (G.boxProdComm H).det_adjMatrix_eq R

/-- The signed adjacency characteristic polynomial of a Cartesian (box) product is symmetric in its
factors. -/
theorem signedAdjCharpoly_boxProd_comm {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W) (R : Type*)
    [CommRing R] [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G □ H).signedAdjCharpoly R = (H □ G).signedAdjCharpoly R :=
  (G.boxProdComm H).signedAdjCharpoly_eq R

/-- Over `ℝ`, the adjacency determinant of `G □ H` equals the product of all pairwise eigenvalue
sums `∏ i, ∏ j, (G.adjEigenvalues i + H.adjEigenvalues j)`. -/
theorem det_adjMatrix_boxProd_real_eq_prod_add {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    ((G □ H).adjMatrix ℝ).det =
      ∏ i : Fin (Fintype.card V), ∏ j : Fin (Fintype.card W),
        (G.adjEigenvalues i + H.adjEigenvalues j) := by
  let σV : V ≃ Fin (Fintype.card V) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  let σW : W ≃ Fin (Fintype.card W) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  rw [adjMatrix_boxProd,
    ← Matrix.kroneckerSum_def, Matrix.det_kroneckerSum_eq_prod_add _ _ (G.adjEigenvalues ∘ σV)
    (H.adjEigenvalues ∘ σW)
    (by rw [charpoly_adjMatrix_real_eq_prod]; exact (Equiv.prod_comp σV _).symm)
    (by rw [charpoly_adjMatrix_real_eq_prod]; exact (Equiv.prod_comp σW _).symm)]
  exact (Finset.prod_congr rfl fun v _ ↦
    Equiv.prod_comp σW fun j ↦ G.adjEigenvalues (σV v) + H.adjEigenvalues j).trans
    (Equiv.prod_comp σV fun i ↦
      ∏ j : Fin (Fintype.card W), (G.adjEigenvalues i + H.adjEigenvalues j))

/-- Reindexing `(G □ H).adjMatrix R` on `Fin n × Fin m` to `Fin (n * m)` via `finProdFinEquiv`
preserves its determinant. -/
theorem det_adjMatrix_boxProd_eq_det_reindex_finProdFinEquiv {n m : ℕ}
    (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)) (R : Type*) [CommRing R]
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    ((G □ H).adjMatrix R).det =
      (Matrix.reindex finProdFinEquiv finProdFinEquiv ((G □ H).adjMatrix R)).det :=
  (Matrix.det_reindex_self finProdFinEquiv ((G □ H).adjMatrix R)).symm

end BoxProdMatrix

/-! ### 4. Path Graph Characteristic Polynomials, Chebyshev `S_n`, Parity, and Shi Identities -/

section PathGraphCharpoly

private lemma pathGraph_adj_succ_iff {n : ℕ} (i j : Fin n) :
    (pathGraph (n + 1)).Adj i.succ j.succ ↔ (pathGraph n).Adj i j := by
  simp only [pathGraph_adj, Fin.val_succ]; omega

section ExplicitRing

variable (R : Type*) [CommRing R]

private lemma charmatrix_pathGraph_submatrix_succ (n : ℕ) :
    ((pathGraph (n + 1)).adjMatrix R).charmatrix.submatrix Fin.succ Fin.succ =
      ((pathGraph n).adjMatrix R).charmatrix := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.charmatrix_apply_eq]
  · have hne : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_injective _ h)
    simp [Matrix.charmatrix_apply_ne, hij, hne, pathGraph_adj_succ_iff]

/-- The monic adjacency characteristic polynomial of the empty path graph `pathGraph 0` is `1`. -/
theorem charpoly_adjMatrix_pathGraph_zero :
    ((pathGraph 0).adjMatrix R).charpoly = 1 :=
  Matrix.charpoly_isEmpty

/-- The monic adjacency characteristic polynomial of the single-vertex path graph `pathGraph 1`
is `X`. -/
@[simp]
theorem charpoly_adjMatrix_pathGraph_one :
    ((pathGraph 1).adjMatrix R).charpoly = Polynomial.X := by
  rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq]; simp

/-- **Schwenk's three-term recurrence** for the monic adjacency characteristic polynomial of the
path graph `pathGraph (n + 2)` over any commutative ring `R`. -/
theorem charpoly_adjMatrix_pathGraph_add_two (n : ℕ) :
    ((pathGraph (n + 2)).adjMatrix R).charpoly =
      Polynomial.X * ((pathGraph (n + 1)).adjMatrix R).charpoly -
        ((pathGraph n).adjMatrix R).charpoly := by
  set M := ((pathGraph (n + 2)).adjMatrix R).charmatrix with hM
  have hM00 : M 0 0 = Polynomial.X := by simp [hM, Matrix.charmatrix_apply_eq]
  have hM01 : M 0 (Fin.succ 0) = -1 := by
    rw [hM, Matrix.charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero 0).symm, adjMatrix_apply]
    simp [pathGraph_adj]
  have hM10 : M (Fin.succ 0) 0 = -1 := by
    rw [hM, Matrix.charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero 0), adjMatrix_apply]
    simp [pathGraph_adj]
  have hM0_tail : ∀ j : Fin n, M 0 j.succ.succ = 0 := fun j ↦ by
    have hnadj : ¬ (pathGraph (n + 2)).Adj 0 j.succ.succ := by simp [pathGraph_adj]
    rw [hM, Matrix.charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero _).symm, adjMatrix_apply]
    simp [hnadj]
  have hM_tail0 : ∀ i : Fin n, M i.succ.succ 0 = 0 := fun i ↦ by
    have hnadj : ¬ (pathGraph (n + 2)).Adj i.succ.succ 0 := by simp [pathGraph_adj]
    rw [hM, Matrix.charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero _), adjMatrix_apply]
    simp [hnadj]
  have hminor0 : (M.submatrix Fin.succ (0 : Fin (n + 2)).succAbove).det =
      ((pathGraph (n + 1)).adjMatrix R).charpoly := by
    rw [show (0 : Fin (n + 2)).succAbove = Fin.succ from funext Fin.zero_succAbove, hM,
      charmatrix_pathGraph_submatrix_succ R (n + 1), Matrix.charpoly]
  have hminor1 : (M.submatrix Fin.succ (Fin.succ (0 : Fin (n + 1))).succAbove).det =
      -((pathGraph n).adjMatrix R).charpoly := by
    set B := M.submatrix Fin.succ (Fin.succ (0 : Fin (n + 1))).succAbove
    rw [Matrix.det_succ_column_zero B, Fin.sum_univ_succ]
    have hB00 : B 0 0 = -1 := by simpa [B] using hM10
    have hBtail : ∀ i : Fin n, B i.succ 0 = 0 := fun i ↦ by simpa [B] using hM_tail0 i
    have hBsub : B.submatrix (0 : Fin (n + 1)).succAbove Fin.succ =
        ((pathGraph n).adjMatrix R).charmatrix := by
      rw [show B.submatrix (0 : Fin (n + 1)).succAbove Fin.succ =
          (M.submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ by ext i j; simp [B], hM,
        charmatrix_pathGraph_submatrix_succ R (n + 1), charmatrix_pathGraph_submatrix_succ R n]
    rw [Finset.sum_eq_zero fun i _ ↦ by simp [hBtail i], add_zero, Fin.val_zero, pow_zero, one_mul,
      hB00, hBsub, neg_one_mul, Matrix.charpoly]
  rw [Matrix.charpoly, ← hM, Matrix.det_succ_row_zero M, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Finset.sum_eq_zero fun j _ ↦ by simp [hM0_tail j], add_zero, Fin.val_zero, pow_zero, one_mul,
    hM00, hminor0, Fin.val_succ, Fin.val_zero, pow_one, hM01, hminor1]
  ring

/-- Over any commutative ring `R`, the monic adjacency characteristic polynomial of `pathGraph n`
equals the rescaled Chebyshev polynomial of the second kind `Polynomial.Chebyshev.S R n`. -/
theorem charpoly_adjMatrix_pathGraph_eq_chebyshev_S (n : ℕ) :
    ((pathGraph n).adjMatrix R).charpoly = Polynomial.Chebyshev.S R n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [charpoly_adjMatrix_pathGraph_add_two, ih0, ih1]
    simp [Nat.cast_add]

/-- Over any commutative ring `R`, `(pathGraph n).signedAdjCharpoly R = (-1) ^ n * Sₙ(X)`. -/
theorem signedAdjCharpoly_pathGraph_eq_neg_one_pow_mul_chebyshev_S (n : ℕ) :
    (pathGraph n).signedAdjCharpoly R = (-1 : R[X]) ^ n * Polynomial.Chebyshev.S R n := by
  rw [signedAdjCharpoly_eq_neg_one_pow_mul_charpoly, Fintype.card_fin,
    charpoly_adjMatrix_pathGraph_eq_chebyshev_S]

/-- The signed adjacency characteristic polynomial of `pathGraph 0` is `1`. -/
theorem signedAdjCharpoly_pathGraph_zero : (pathGraph 0).signedAdjCharpoly R = 1 := by simp

/-- The signed adjacency characteristic polynomial of `pathGraph 1` is `-X`. -/
@[simp]
theorem signedAdjCharpoly_pathGraph_one : (pathGraph 1).signedAdjCharpoly R = -Polynomial.X := by
  simp [signedAdjCharpoly_pathGraph_eq_neg_one_pow_mul_chebyshev_S]

/-- The signed adjacency characteristic polynomial of `pathGraph 2` is `X ^ 2 - 1`. -/
theorem signedAdjCharpoly_pathGraph_two :
    (pathGraph 2).signedAdjCharpoly R = Polynomial.X ^ 2 - 1 := by
  rw [signedAdjCharpoly_pathGraph_eq_neg_one_pow_mul_chebyshev_S]
  norm_num [Polynomial.Chebyshev.S_two]

/-- Three-term recurrence for the signed adjacency characteristic polynomial of `pathGraph`:
`q_{n+2}(X) = -X * q_{n+1}(X) - q_n(X)`. -/
theorem signedAdjCharpoly_pathGraph_add_two (n : ℕ) :
    (pathGraph (n + 2)).signedAdjCharpoly R =
      -Polynomial.X * (pathGraph (n + 1)).signedAdjCharpoly R -
        (pathGraph n).signedAdjCharpoly R := by
  simp only [signedAdjCharpoly_pathGraph_eq_neg_one_pow_mul_chebyshev_S]
  have hS : Polynomial.Chebyshev.S R ((n + 2 : ℕ) : ℤ) =
      Polynomial.X * Polynomial.Chebyshev.S R ((n + 1 : ℕ) : ℤ) -
        Polynomial.Chebyshev.S R (n : ℤ) := by simp [Nat.cast_add]
  rw [hS, pow_add, pow_add, pow_one]
  ring

/-- Three-term recurrence for `(pathGraph n).signedAdjCharpoly R` whenever `2 ≤ n`. -/
theorem signedAdjCharpoly_pathGraph_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).signedAdjCharpoly R =
      -Polynomial.X * (pathGraph (n - 1)).signedAdjCharpoly R -
        (pathGraph (n - 2)).signedAdjCharpoly R := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 2 - 1 = k + 1 by omega, Nat.add_sub_cancel]
  exact signedAdjCharpoly_pathGraph_add_two R k

private lemma parity_signedAdjCharpoly_pathGraph (n : ℕ) :
    (Even n → ((pathGraph n).signedAdjCharpoly R).IsEven) ∧
      (Odd n → ((pathGraph n).signedAdjCharpoly R).IsOdd) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    exact ⟨fun _ ↦ by rw [signedAdjCharpoly_pathGraph_zero]; exact Polynomial.isEven_one,
      fun h ↦ absurd h (by simp)⟩
  | one =>
    exact ⟨fun h ↦ absurd h (by simp),
      fun _ ↦ by rw [signedAdjCharpoly_pathGraph_one]; exact Polynomial.isOdd_neg_X⟩
  | more k ih0 ih1 =>
    refine ⟨fun hk2 ↦ ?_, fun hk2 ↦ ?_⟩
    · have hk : Even k := (Nat.even_add.mp hk2).mpr even_two
      rw [signedAdjCharpoly_pathGraph_add_two]
      exact (ih1.2 (hk.add_odd odd_one)).neg_X_mul.sub (ih0.1 hk)
    · have hk : Odd k := (Nat.even_or_odd k).resolve_left fun he ↦
        Nat.not_even_iff_odd.mpr hk2 (he.add even_two)
      rw [signedAdjCharpoly_pathGraph_add_two]
      exact (ih1.1 (hk.add_odd odd_one)).neg_X_mul.sub (ih0.2 hk)

/-- For even `n`, `(pathGraph n).signedAdjCharpoly R` is an even polynomial. -/
theorem isEven_signedAdjCharpoly_pathGraph {n : ℕ} (hn : Even n) :
    ((pathGraph n).signedAdjCharpoly R).IsEven :=
  (parity_signedAdjCharpoly_pathGraph R n).1 hn

/-- For odd `n`, `(pathGraph n).signedAdjCharpoly R` is an odd polynomial. -/
theorem isOdd_signedAdjCharpoly_pathGraph {n : ℕ} (hn : Odd n) :
    ((pathGraph n).signedAdjCharpoly R).IsOdd :=
  (parity_signedAdjCharpoly_pathGraph R n).2 hn

/-- Sign involution identity for the signed adjacency characteristic polynomial of `pathGraph n`:
`qₙ(-X) = (-1) ^ n * qₙ(X)`. -/
theorem signedAdjCharpoly_pathGraph_comp_neg_X (n : ℕ) :
    ((pathGraph n).signedAdjCharpoly R).comp (-Polynomial.X) =
      (-1 : R[X]) ^ n * (pathGraph n).signedAdjCharpoly R :=
  Polynomial.comp_neg_X_eq_neg_one_pow_mul
    (isEven_signedAdjCharpoly_pathGraph R) (isOdd_signedAdjCharpoly_pathGraph R)

/-- Over any commutative ring `R`, `(pathGraph n).signedAdjCharpoly R = Sₙ(-X)`. -/
theorem signedAdjCharpoly_pathGraph_eq_chebyshev_S_comp_neg_X (n : ℕ) :
    (pathGraph n).signedAdjCharpoly R = (Polynomial.Chebyshev.S R n).comp (-Polynomial.X) := by
  have h1 := congrArg (·.comp (-Polynomial.X))
    (signedAdjCharpoly_pathGraph_eq_neg_one_pow_mul_chebyshev_S R n)
  rw [signedAdjCharpoly_pathGraph_comp_neg_X, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.neg_comp, Polynomial.one_comp] at h1
  simpa [← mul_assoc, ← mul_pow] using congrArg ((-1 : R[X]) ^ n * ·) h1

/-- **Shi's product-difference identity** for path-graph characteristic polynomials:
`q_{m + n + 2} = q_{m + 1} * q_{n + 1} - q_m * q_n`. -/
theorem signedAdjCharpoly_pathGraph_add_add_two (m n : ℕ) :
    (pathGraph (m + n + 2)).signedAdjCharpoly R =
      (pathGraph (m + 1)).signedAdjCharpoly R * (pathGraph (n + 1)).signedAdjCharpoly R -
        (pathGraph m).signedAdjCharpoly R * (pathGraph n).signedAdjCharpoly R := by
  simp only [signedAdjCharpoly_pathGraph_eq_chebyshev_S_comp_neg_X, ← Polynomial.mul_comp,
    ← Polynomial.sub_comp]
  have hS := Polynomial.Chebyshev.S_add R ((m : ℤ) + 1) ((n : ℤ) + 1)
  simpa [Nat.cast_add, add_assoc, add_left_comm, add_comm] using
    congrArg (·.comp (-Polynomial.X)) hS

/-- **Shi's splitting identity** for `1 ≤ i ≤ k - 1`:
`q_k = q_i * q_{k - i} - q_{i - 1} * q_{k - i - 1}`. -/
theorem signedAdjCharpoly_pathGraph_eq_mul_sub_mul {k i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ k - 1) :
    (pathGraph k).signedAdjCharpoly R =
      (pathGraph i).signedAdjCharpoly R * (pathGraph (k - i)).signedAdjCharpoly R -
        (pathGraph (i - 1)).signedAdjCharpoly R * (pathGraph (k - i - 1)).signedAdjCharpoly R := by
  have h := signedAdjCharpoly_pathGraph_add_add_two R (i - 1) (k - i - 1)
  rwa [show (i - 1) + (k - i - 1) + 2 = k by omega, show (i - 1) + 1 = i by omega,
    show (k - i - 1) + 1 = k - i by omega] at h

/-- **Symmetric shift divisibility** for signed path characteristic polynomials: for `s ≤ k`,
`q_k` divides `q_{k + s} + q_{k - s}` in `R[X]`. -/
theorem signedAdjCharpoly_pathGraph_dvd_add_add_sub {k s : ℕ} (hs : s ≤ k) :
    (pathGraph k).signedAdjCharpoly R ∣
      (pathGraph (k + s)).signedAdjCharpoly R + (pathGraph (k - s)).signedAdjCharpoly R := by
  refine ⟨(Polynomial.Chebyshev.C R s).comp (-Polynomial.X), ?_⟩
  have h := congrArg (·.comp (-Polynomial.X)) (Polynomial.Chebyshev.C_mul_S R s k)
  rw [← Nat.cast_add, ← Int.ofNat_sub hs, Polynomial.mul_comp, Polynomial.add_comp,
    ← signedAdjCharpoly_pathGraph_eq_chebyshev_S_comp_neg_X,
    ← signedAdjCharpoly_pathGraph_eq_chebyshev_S_comp_neg_X,
    ← signedAdjCharpoly_pathGraph_eq_chebyshev_S_comp_neg_X, mul_comm] at h
  exact h.symm

/-- **Shi's divisibility identity**: for every `t ≥ 1`, `(pathGraph k).signedAdjCharpoly R`
divides `(pathGraph (t * (k + 1) - 1)).signedAdjCharpoly R`. -/
theorem signedAdjCharpoly_pathGraph_dvd_mul_succ_sub_one (k : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    (pathGraph k).signedAdjCharpoly R ∣ (pathGraph (t * (k + 1) - 1)).signedAdjCharpoly R := by
  obtain ⟨r, hr⟩ := Polynomial.Chebyshev.S_sub_one_dvd_S_sub_one R
    (⟨(t : ℤ), by push_cast; ring⟩ : ((k + 1 : ℕ) : ℤ) ∣ ((t * (k + 1) : ℕ) : ℤ))
  rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring,
    ← show ((t * (k + 1) - 1 : ℕ) : ℤ) = ((t * (k + 1) : ℕ) : ℤ) - 1 by
      rw [Nat.cast_sub (Nat.mul_le_mul ht (Nat.succ_pos k)), Nat.cast_one]] at hr
  exact ⟨r.comp (-Polynomial.X), by
    rw [signedAdjCharpoly_pathGraph_eq_chebyshev_S_comp_neg_X,
      signedAdjCharpoly_pathGraph_eq_chebyshev_S_comp_neg_X, hr, Polynomial.mul_comp]⟩

end ExplicitRing

/-- **Shi's root-reflection identity**: if `lam` is a root of `(pathGraph k).signedAdjCharpoly R`,
then for every `s ≤ k`, `q_{k + s}(lam) = -q_{k - s}(lam)`. -/
theorem eval_signedAdjCharpoly_pathGraph_add_eq_neg_sub {R : Type*} [CommRing R] {k s : ℕ}
    {lam : R} (hlam : ((pathGraph k).signedAdjCharpoly R).eval lam = 0) (hs : s ≤ k) :
    ((pathGraph (k + s)).signedAdjCharpoly R).eval lam =
      -((pathGraph (k - s)).signedAdjCharpoly R).eval lam := by
  obtain ⟨q, hq⟩ := signedAdjCharpoly_pathGraph_dvd_add_add_sub R hs
  have heval := congrArg (Polynomial.eval lam) hq
  rw [Polynomial.eval_add, Polynomial.eval_mul, hlam, zero_mul] at heval
  exact eq_neg_of_add_eq_zero_left heval

/-- Every root of `(pathGraph k).signedAdjCharpoly R` is also a root of
`(pathGraph (t * (k + 1) - 1)).signedAdjCharpoly R` for all `1 ≤ t`. -/
theorem eval_signedAdjCharpoly_pathGraph_mul_succ_sub_one_eq_zero {R : Type*} [CommRing R]
    {k t : ℕ} {lam : R} (hlam : ((pathGraph k).signedAdjCharpoly R).eval lam = 0) (ht : 1 ≤ t) :
    ((pathGraph (t * (k + 1) - 1)).signedAdjCharpoly R).eval lam = 0 := by
  obtain ⟨r, hr⟩ := signedAdjCharpoly_pathGraph_dvd_mul_succ_sub_one R k ht
  rw [hr, Polynomial.eval_mul, hlam, zero_mul]

end PathGraphCharpoly

/-! ### 5. Explicit Trigonometric Eigenvalues of `pathGraph n` -/

section PathGraphSpectrum

/-- The `i`-th real adjacency eigenvalue `2 * Real.cos ((i + 1) * π / (n + 1))` of the `n`-vertex
path graph `pathGraph n`, indexed in strictly decreasing order by `i : Fin n`. -/
noncomputable def pathAdjEigenvalue (n : ℕ) (i : Fin n) : ℝ :=
  2 * Real.cos (((i.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))

/-- Definitional expansion of `SimpleGraph.pathAdjEigenvalue`. -/
theorem pathAdjEigenvalue_def (n : ℕ) :
    pathAdjEigenvalue n = fun i : Fin n ↦
      2 * Real.cos (((i.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) := by
  rfl

/-- Explicit cosine evaluation formula for `SimpleGraph.pathAdjEigenvalue n i`. -/
@[simp, grind =]
theorem pathAdjEigenvalue_apply (n : ℕ) (i : Fin n) :
    pathAdjEigenvalue n i = 2 * Real.cos (((i.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) := by
  rfl

/-- The explicit path eigenvalues `pathAdjEigenvalue n` are strictly decreasing on `Fin n`. -/
theorem pathAdjEigenvalue_strictAnti (n : ℕ) : StrictAnti (pathAdjEigenvalue n) := fun i j hij ↦ by
  simp only [pathAdjEigenvalue_apply]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmem : ∀ k : Fin n, ((k.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) ∈ Set.Icc 0 Real.pi :=
    fun k ↦ ⟨by positivity, (div_le_iff₀ hn_pos).mpr <| by
      have hle : (k.val : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ k.isLt.le
      nlinarith [Real.pi_pos]⟩
  exact mul_lt_mul_of_pos_left (Real.strictAntiOn_cos (hmem i) (hmem j) <| by
    gcongr; exact_mod_cast hij) (by norm_num)

/-- The explicit path eigenvalues `pathAdjEigenvalue n` are antitone on `Fin n`. -/
theorem pathAdjEigenvalue_antitone (n : ℕ) : Antitone (pathAdjEigenvalue n) :=
  (pathAdjEigenvalue_strictAnti n).antitone

private lemma eval_charpoly_adjMatrix_pathGraph_pathAdjEigenvalue (n : ℕ) (i : Fin n) :
    ((pathGraph n).adjMatrix ℝ).charpoly.eval (pathAdjEigenvalue n i) = 0 := by
  rw [charpoly_adjMatrix_pathGraph_eq_chebyshev_S, pathAdjEigenvalue_apply]
  have hcomp :
      (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval (2 * Real.cos (((i.val : ℝ) + 1) * Real.pi /
          ((n : ℝ) + 1))) =
        (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval
          (Real.cos (((i.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))) := by
    rw [← Polynomial.Chebyshev.S_comp_two_mul_X, Polynomial.eval_comp]; simp
  rw [hcomp]
  exact Polynomial.isRoot_of_mem_roots (by
    rw [Polynomial.Chebyshev.roots_U_real n, Finset.mem_val]
    exact Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩)

/-- Every trigonometric eigenvalue `pathAdjEigenvalue n i` is a root of
`(pathGraph n).signedAdjCharpoly ℝ`. -/
theorem eval_signedAdjCharpoly_pathAdjEigenvalue (n : ℕ) (i : Fin n) :
    ((pathGraph n).signedAdjCharpoly ℝ).eval (pathAdjEigenvalue n i) = 0 := by
  rw [signedAdjCharpoly_eq_neg_one_pow_mul_charpoly, Polynomial.eval_mul,
    eval_charpoly_adjMatrix_pathGraph_pathAdjEigenvalue, mul_zero]

private lemma roots_charpoly_adjMatrix_pathGraph_real (n : ℕ) :
    ((pathGraph n).adjMatrix ℝ).charpoly.roots =
      Multiset.map (pathAdjEigenvalue n) Finset.univ.val := by
  let S : Finset ℝ := Finset.univ.image (pathAdjEigenvalue n)
  have hroots : ((pathGraph n).adjMatrix ℝ).charpoly.roots = S.val := by
    refine Polynomial.roots_eq_of_degree_eq_card (fun x hx ↦ ?_) ?_
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact eval_charpoly_adjMatrix_pathGraph_pathAdjEigenvalue n i
    · rw [Finset.card_image_of_injective _ (pathAdjEigenvalue_strictAnti n).injective,
        Finset.card_fin, Matrix.charpoly_degree_eq_dim, Fintype.card_fin]
  rw [hroots]
  exact Finset.image_val_of_injOn (pathAdjEigenvalue_strictAnti n).injective.injOn

/-- The ordered real adjacency eigenvalues `(pathGraph n).adjEigenvalues` coincide entrywise with
the explicit decreasing cosine formula `pathAdjEigenvalue n`. -/
theorem adjEigenvalues_pathGraph_eq_pathAdjEigenvalue (n : ℕ) (i : Fin n) :
    (pathGraph n).adjEigenvalues (Fin.cast (Fintype.card_fin n).symm i) =
      pathAdjEigenvalue n i := by
  rw [adjEigenvalues_def]
  have hsort := (pathGraph n).isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀
  rw [roots_charpoly_adjMatrix_pathGraph_real n, Fin.univ_val_map, Multiset.map_coe,
    List.map_ofFn, show (RCLike.re : ℝ → ℝ) ∘ pathAdjEigenvalue n = pathAdjEigenvalue n from rfl,
    Multiset.coe_sort, List.mergeSort_of_pairwise (by
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
      exact (pathAdjEigenvalue_antitone n).sortedGE_ofFn)] at hsort
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hsort
  have hi_card : i.val < Fintype.card (Fin n) := by simp
  simp only [List.getElem?_ofFn, i.isLt, hi_card, ↓reduceDIte, Option.some.injEq] at hget
  exact hget.symm

/-- Explicit trigonometric factorization of `(pathGraph n).signedAdjCharpoly ℝ`. -/
theorem signedAdjCharpoly_pathGraph_real_eq_prod (n : ℕ) :
    (pathGraph n).signedAdjCharpoly ℝ =
      ∏ i : Fin n, (Polynomial.C (pathAdjEigenvalue n i) - Polynomial.X) := by
  rw [signedAdjCharpoly_real_eq_prod]
  refine Fintype.prod_equiv (finCongr (Fintype.card_fin n)) _ _ fun j ↦ ?_
  congr 1; congr 1
  simpa using adjEigenvalues_pathGraph_eq_pathAdjEigenvalue n (finCongr (Fintype.card_fin n) j)

/-- Explicit signed monic trigonometric factorization of `(pathGraph n).signedAdjCharpoly ℝ`. -/
theorem signedAdjCharpoly_pathGraph_real_eq_neg_one_pow_mul_prod (n : ℕ) :
    (pathGraph n).signedAdjCharpoly ℝ =
      (-1 : ℝ[X]) ^ n * ∏ i : Fin n, (Polynomial.X - Polynomial.C (pathAdjEigenvalue n i)) := by
  rw [signedAdjCharpoly_pathGraph_real_eq_prod,
    show (-1 : ℝ[X]) ^ n = ∏ _i : Fin n, (-1 : ℝ[X]) by simp, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ by ring

end PathGraphSpectrum

/-! ### 6. Concrete Non-Vacuity and Parity-Separation Witnesses over `ℤ` -/

section SpectrumWitnesses

/-- On two vertices, `pathGraph 2` (`K₂`) has integer adjacency determinant `-1`. -/
theorem det_adjMatrix_pathGraph_two : ((pathGraph 2).adjMatrix ℤ).det = -1 := by
  rw [← eval_zero_signedAdjCharpoly, signedAdjCharpoly_pathGraph_two]; simp

/-- On three vertices, `pathGraph 3` (`P₃`) has singular integer adjacency determinant `0`. -/
theorem det_adjMatrix_pathGraph_three : ((pathGraph 3).adjMatrix ℤ).det = 0 := by
  rw [← eval_zero_signedAdjCharpoly, signedAdjCharpoly_pathGraph_add_two ℤ 1,
    signedAdjCharpoly_pathGraph_one]; simp

/-- Concrete signed adjacency characteristic polynomial of `pathGraph 3` over `ℤ`:
`q₃(X) = -X ^ 3 + 2 * X`. -/
theorem signedAdjCharpoly_pathGraph_three :
    (pathGraph 3).signedAdjCharpoly ℤ = -Polynomial.X ^ 3 + 2 * Polynomial.X := by
  rw [signedAdjCharpoly_pathGraph_add_two ℤ 1, signedAdjCharpoly_pathGraph_two,
    signedAdjCharpoly_pathGraph_one]; ring

/-- The signed adjacency characteristic polynomial of `pathGraph 3` over `ℤ` is odd. -/
theorem isOdd_signedAdjCharpoly_pathGraph_three : ((pathGraph 3).signedAdjCharpoly ℤ).IsOdd :=
  isOdd_signedAdjCharpoly_pathGraph ℤ (by decide)

/-- The signed adjacency characteristic polynomial of `pathGraph 3` over `ℤ` is not even. -/
theorem not_isEven_signedAdjCharpoly_pathGraph_three :
    ¬ ((pathGraph 3).signedAdjCharpoly ℤ).IsEven := fun he ↦ by
  have h1 := he 1 odd_one
  rw [signedAdjCharpoly_pathGraph_three] at h1
  norm_num [Polynomial.coeff_X_pow, Polynomial.coeff_X] at h1

/-- The signed adjacency characteristic polynomial of `pathGraph 2` over `ℤ` is even. -/
theorem isEven_signedAdjCharpoly_pathGraph_two : ((pathGraph 2).signedAdjCharpoly ℤ).IsEven :=
  isEven_signedAdjCharpoly_pathGraph ℤ even_two

/-- The signed adjacency characteristic polynomial of `pathGraph 2` over `ℤ` is not odd. -/
theorem not_isOdd_signedAdjCharpoly_pathGraph_two :
    ¬ ((pathGraph 2).signedAdjCharpoly ℤ).IsOdd := fun ho ↦ by
  have h0 := ho 0 Even.zero
  rw [signedAdjCharpoly_pathGraph_two] at h0
  norm_num [Polynomial.coeff_X_pow] at h0

/-- Concrete signed adjacency characteristic polynomial of `completeGraph (Fin 3)` over `ℤ`:
`det (A(K₃) - X · I) = -X ^ 3 + 3 * X + 2`. -/
theorem signedAdjCharpoly_completeGraph_fin_three :
    (completeGraph (Fin 3)).signedAdjCharpoly ℤ = -Polynomial.X ^ 3 + 3 * Polynomial.X + 2 := by
  rw [signedAdjCharpoly_def, Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
    adjMatrix_apply, top_adj, smul_eq_mul, mul_ite, mul_one, mul_zero]
  norm_num; ring

/-- The signed adjacency characteristic polynomial of `completeGraph (Fin 3)` over `ℤ` is not
even. -/
theorem not_isEven_signedAdjCharpoly_completeGraph_fin_three :
    ¬ ((completeGraph (Fin 3)).signedAdjCharpoly ℤ).IsEven := fun he ↦ by
  have h1 := he 1 odd_one
  rw [signedAdjCharpoly_completeGraph_fin_three] at h1
  norm_num [Polynomial.coeff_X_pow, Polynomial.coeff_X] at h1

/-- The signed adjacency characteristic polynomial of `completeGraph (Fin 3)` over `ℤ` is not
odd. -/
theorem not_isOdd_signedAdjCharpoly_completeGraph_fin_three :
    ¬ ((completeGraph (Fin 3)).signedAdjCharpoly ℤ).IsOdd := fun ho ↦ by
  have h0 := ho 0 Even.zero
  rw [signedAdjCharpoly_completeGraph_fin_three] at h0
  norm_num [Polynomial.coeff_X_pow, Polynomial.coeff_X] at h0

end SpectrumWitnesses

end SimpleGraph
