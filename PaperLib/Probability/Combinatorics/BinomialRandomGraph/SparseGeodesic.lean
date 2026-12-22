module

public import PaperLib.Combinatorics.SpectralGraph.NormalizedAdjacency
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
public import PaperLib.Probability.Concentration.InhomogeneousSpectral
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable.Realize

/-!
# Moore–Penrose Normalized Adjacency, Geodesic Walk Support, and Sparse Ensembles

This module develops finite-graph properties of the Moore–Penrose symmetric normalized adjacency
matrix `SimpleGraph.moorePenroseSymmAdj` (`D⁻¹/² A D⁻¹/²` with `0⁻¹ = 0` at isolated vertices),
walk-length vanishing below shortest-path distance, simple-path expansions on the geodesic boundary,
the exact geodesic-length partition under `SimpleGraph.inhomogeneousRandomMeasure`, expected
adjacency/degree operators, and the sparse-ensemble regime `SimpleGraph.IsSparseEnsemble`.

## Main declarations

- `SimpleGraph.moorePenroseSymmAdj`, `SimpleGraph.moorePenroseSymmAdj_def`,
  `SimpleGraph.moorePenroseSymmAdj_apply`, `SimpleGraph.moorePenroseSymmAdj_nonneg`,
  `SimpleGraph.isSymm_moorePenroseSymmAdj`, `SimpleGraph.moorePenroseSymmAdj_eq_normSymmAdjMatrix`.
- `SimpleGraph.exists_walk_of_pow_ne_zero`, `SimpleGraph.edist_le_of_pow_ne_zero`,
  `SimpleGraph.pow_adjMatrix_eq_zero_of_lt_edist`,
  `SimpleGraph.pow_moorePenroseSymmAdj_eq_zero_of_lt_edist`,
  `SimpleGraph.pow_moorePenroseSymmAdj_nonneg`.
- `SimpleGraph.pathVertices`, `SimpleGraph.pathVertices_injective_of_edist_eq`,
  `SimpleGraph.pow_succ_eq_sum_pathVertices`,
  `SimpleGraph.pow_eq_sum_injective_of_edist_eq`,
  `SimpleGraph.pow_moorePenroseSymmAdj_eq_sum_injective_of_edist_eq`,
  `SimpleGraph.prod_moorePenroseSymmAdj_pathVertices`,
  `SimpleGraph.pow_moorePenroseSymmAdj_eq_sum_inv_degree_of_edist_eq`,
  `SimpleGraph.integral_cond_edist_pow_moorePenroseSymmAdj`,
  `SimpleGraph.measureReal_edist_eq_zero_of_pow_expectedAdjMatrix_eq_zero`.
- `SimpleGraph.integral_eq_sum_edist_of_eq_zero`,
  `SimpleGraph.integral_pow_moorePenroseSymmAdj_eq_sum_edist_range`,
  `SimpleGraph.integral_pow_moorePenroseSymmAdj_eq_sum_edist`.
- `SimpleGraph.expectedAdjMatrix_apply`, `SimpleGraph.expectedAdjMatrix_nonneg`,
  `SimpleGraph.integral_adjMatrix_inhomogeneousRandomMeasure`,
  `SimpleGraph.expectedDegreeVec`, `SimpleGraph.integral_degree_inhomogeneousRandomMeasure`,
  `SimpleGraph.expectedDegreeDiag`, `SimpleGraph.expectedInvSqrtDegMatrix`,
  `SimpleGraph.expectedInvDegMatrix`, `SimpleGraph.expectedSymmNormAdjMatrix`,
  `SimpleGraph.pow_expectedSymmNormAdjMatrix_eq`,
  `SimpleGraph.pow_expectedAdjMatrix_le_of_entry_le`.
- `SimpleGraph.IsSparseEnsemble`, `SimpleGraph.pathEdgeEvent`,
  `SimpleGraph.pathExpectedEdgeProd`.

## Formalization notes

None.

## References

* Jonathan Rubin, Sahil Loomba, Nick S. Jones, *Limits of message passing for node
  classification: How class-bottlenecks restrict signal-to-noise ratio*, arXiv:2508.17822 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology unitInterval

namespace SimpleGraph

/-! ### 1. Moore–Penrose Symmetric Normalized Adjacency Matrix -/

section MoorePenroseSymmAdj

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Moore–Penrose symmetric normalized adjacency matrix `D⁻¹/² A D⁻¹/²` (`0⁻¹ = 0` at isolated
vertices, so diagonal entries are always `0`). Agrees with `G.normSymmAdjMatrix` whenever every
vertex has positive degree. -/
noncomputable def moorePenroseSymmAdj (G : SimpleGraph V) : Matrix V V ℝ :=
  let _ := Classical.decRel G.Adj
  G.invSqrtDegMatrix * G.adjMatrix ℝ * G.invSqrtDegMatrix

/-- Definitional expansion of `SimpleGraph.moorePenroseSymmAdj`. -/
theorem moorePenroseSymmAdj_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.moorePenroseSymmAdj = G.invSqrtDegMatrix * G.adjMatrix ℝ * G.invSqrtDegMatrix := by
  unfold moorePenroseSymmAdj
  rcases Subsingleton.elim (Classical.decRel G.Adj) ‹DecidableRel G.Adj› with ⟨⟩
  rfl

/-- Entry formula for `SimpleGraph.moorePenroseSymmAdj`. -/
@[simp]
theorem moorePenroseSymmAdj_apply (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    G.moorePenroseSymmAdj u v =
      if G.Adj u v then (Real.sqrt ((G.degree u : ℝ) * G.degree v))⁻¹ else 0 := by
  rw [moorePenroseSymmAdj_def, Matrix.mul_assoc, invSqrtDegMatrix_def, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  by_cases hadj : G.Adj u v
  · simp only [hadj, ↓reduceIte, adjMatrix_apply]
    rw [one_mul, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv, mul_comm]
  · simp only [hadj, ↓reduceIte, adjMatrix_apply, mul_zero, zero_mul]

/-- Diagonal entries of `SimpleGraph.moorePenroseSymmAdj` are zero. -/
@[simp]
theorem moorePenroseSymmAdj_apply_self (G : SimpleGraph V) (u : V) :
    G.moorePenroseSymmAdj u u = 0 := by
  let _ := Classical.decRel G.Adj
  simp

/-- Every entry of `SimpleGraph.moorePenroseSymmAdj` is nonnegative. -/
theorem moorePenroseSymmAdj_nonneg (G : SimpleGraph V) (u v : V) :
    0 ≤ G.moorePenroseSymmAdj u v := by
  let _ := Classical.decRel G.Adj
  rw [moorePenroseSymmAdj_apply]
  split_ifs <;> positivity

/-- `SimpleGraph.moorePenroseSymmAdj` is symmetric. -/
theorem isSymm_moorePenroseSymmAdj (G : SimpleGraph V) :
    G.moorePenroseSymmAdj.IsSymm := by
  let _ := Classical.decRel G.Adj
  ext u v
  simp only [Matrix.transpose_apply, moorePenroseSymmAdj_apply, adj_comm, mul_comm]

/-- When `G` has no isolated vertices, `G.moorePenroseSymmAdj` equals `G.normSymmAdjMatrix`. -/
theorem moorePenroseSymmAdj_eq_normSymmAdjMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    G.moorePenroseSymmAdj = G.normSymmAdjMatrix := by
  ext u v
  by_cases huv : u = v
  · subst huv
    simp [(hdeg u).ne']
  · by_cases hadj : G.Adj u v
    · simp [hadj]
    · simp [huv, hadj]

/-- On a `d`-regular graph (`1 ≤ d`), `G.moorePenroseSymmAdj` equals `G.normAdjMatrix d`. -/
theorem moorePenroseSymmAdj_eq_normAdjMatrix_of_regular (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) :
    G.moorePenroseSymmAdj = G.normAdjMatrix d := by
  rw [G.moorePenroseSymmAdj_eq_normSymmAdjMatrix (fun v ↦ by rw [hreg.degree_eq v]; omega),
    G.normSymmAdjMatrix_eq_normAdjMatrix_of_regular hreg hd]

end MoorePenroseSymmAdj

/-! ### 2. Walk Support, Shortest-Path Vanishing, and Boundary Simple Paths -/

section WalkSupport

section PathVertices

variable {V : Type*}

/-- Sequence of `m + 2` vertices with endpoints `i`, `j` and `m` intermediate vertices `f`. -/
def pathVertices (i j : V) {m : ℕ} (f : Fin m → V) : Fin (m + 2) → V :=
  Fin.cons i (Fin.snoc f j)

theorem pathVertices_def (i j : V) {m : ℕ} (f : Fin m → V) :
    pathVertices i j f = Fin.cons i (Fin.snoc f j) := by
  unfold pathVertices
  rfl

@[simp]
theorem pathVertices_zero (i j : V) {m : ℕ} (f : Fin m → V) :
    pathVertices i j f 0 = i := by
  simp [pathVertices_def]

@[simp]
theorem pathVertices_last (i j : V) {m : ℕ} (f : Fin m → V) :
    pathVertices i j f (Fin.last (m + 1)) = j := by
  rw [pathVertices_def, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]

@[simp]
theorem pathVertices_inner (i j : V) {m : ℕ} (f : Fin m → V) (k : Fin m) :
    pathVertices i j f k.castSucc.succ = f k := by
  rw [pathVertices_def, Fin.cons_succ, Fin.snoc_castSucc]

private lemma pathVertices_succ (i j : V) {m : ℕ} (f : Fin (m + 1) → V) (l : Fin (m + 2)) :
    pathVertices (f 0) j (fun k ↦ f k.succ) l = pathVertices i j f l.succ := by
  refine Fin.cases ?_ (fun r ↦ ?_) l
  · rw [pathVertices_zero, show (0 : Fin (m + 2)).succ = (0 : Fin (m + 1)).castSucc.succ from rfl,
      pathVertices_inner]
  · refine Fin.lastCases ?_ (fun s ↦ ?_) r
    · rw [show (Fin.last m).succ = Fin.last (m + 1) from rfl, pathVertices_last,
        show (Fin.last (m + 1)).succ = Fin.last (m + 2) from rfl, pathVertices_last]
    · rw [pathVertices_inner,
        show s.castSucc.succ.succ = s.succ.castSucc.succ from rfl, pathVertices_inner]

private noncomputable def walkOfPathVertices (G : SimpleGraph V) :
    ∀ {m : ℕ} {i j : V} (f : Fin m → V),
      (∀ l : Fin (m + 1),
        G.Adj (pathVertices i j f l.castSucc) (pathVertices i j f l.succ)) →
      G.Walk i j
  | 0, i, j, f, hadj =>
    Walk.cons (by
      have h0 := hadj 0
      have hs : (0 : Fin 1).succ = Fin.last 1 := rfl
      rw [Fin.castSucc_zero, pathVertices_zero, hs, pathVertices_last] at h0
      exact h0) Walk.nil
  | m + 1, i, j, f, hadj =>
    Walk.cons (by
      have h0 := hadj 0
      have hs : (0 : Fin (m + 2)).succ = (0 : Fin (m + 1)).castSucc.succ := rfl
      rw [Fin.castSucc_zero, pathVertices_zero, hs, pathVertices_inner] at h0
      exact h0)
      (walkOfPathVertices G (i := f 0) (j := j) (fun k ↦ f k.succ) fun l ↦ by
        have h := hadj l.succ
        rw [show l.succ.castSucc = l.castSucc.succ from rfl] at h
        rw [pathVertices_succ, pathVertices_succ]
        exact h)

private lemma walkOfPathVertices_length (G : SimpleGraph V) :
    ∀ {m : ℕ} {i j : V} (f : Fin m → V)
      (hadj : ∀ l : Fin (m + 1),
        G.Adj (pathVertices i j f l.castSucc) (pathVertices i j f l.succ)),
      (walkOfPathVertices G f hadj).length = m + 1
  | 0, _, _, _, _ => rfl
  | m + 1, _, _, f, hadj => by
    rw [walkOfPathVertices, Walk.length_cons, walkOfPathVertices_length]

private lemma walkOfPathVertices_support (G : SimpleGraph V) :
    ∀ {m : ℕ} {i j : V} (f : Fin m → V)
      (hadj : ∀ l : Fin (m + 1),
        G.Adj (pathVertices i j f l.castSucc) (pathVertices i j f l.succ)),
      (walkOfPathVertices G f hadj).support = List.ofFn (pathVertices i j f)
  | 0, i, j, f, hadj => by
    rw [walkOfPathVertices, Walk.support_cons, Walk.support_nil]
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, pathVertices_zero]
    have hlast : (0 : Fin 1).succ = Fin.last 1 := rfl
    rw [hlast, pathVertices_last]
  | m + 1, i, j, f, hadj => by
    rw [walkOfPathVertices, Walk.support_cons, walkOfPathVertices_support]
    have hfun : (fun l : Fin (m + 2) ↦ pathVertices (f 0) j (fun k ↦ f k.succ) l) =
        fun l : Fin (m + 2) ↦ pathVertices i j f l.succ :=
      funext fun l ↦ pathVertices_succ i j f l
    symm
    rw [List.ofFn_succ, pathVertices_zero]
    congr 1
    exact congrArg List.ofFn hfun.symm

/-- Any length-`(m + 1)` sequence of adjacent vertices connecting `i` and `j` at extended-distance
`m + 1` must be injective (every vertex along the shortest walk is distinct). -/
theorem pathVertices_injective_of_edist_eq (G : SimpleGraph V) {i j : V} {m : ℕ}
    (hed : G.edist i j = ((m + 1 : ℕ) : ℕ∞)) (f : Fin m → V)
    (hadj : ∀ l : Fin (m + 1),
      G.Adj (pathVertices i j f l.castSucc) (pathVertices i j f l.succ)) :
    Function.Injective (pathVertices i j f) := by
  let w := walkOfPathVertices G f hadj
  have hlen : w.length = m + 1 := walkOfPathVertices_length G f hadj
  have hdist : G.dist i j = m + 1 := by simp [SimpleGraph.dist, hed]
  have hpath : w.IsPath := w.isPath_of_length_eq_dist (by rw [hlen, hdist])
  have hnodup : (List.ofFn (pathVertices i j f)).Nodup := by
    rw [← walkOfPathVertices_support G f hadj]
    exact hpath.support_nodup
  exact List.nodup_ofFn.mp hnodup

end PathVertices

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `W : Matrix V V ℝ` is supported on edges of `G`, any nonzero entry `(W ^ r) i j ≠ 0`
witnesses a walk from `i` to `j` of length `r`. -/
theorem exists_walk_of_pow_ne_zero (G : SimpleGraph V) (W : Matrix V V ℝ)
    (hW : ∀ i j, W i j ≠ 0 → G.Adj i j) :
    ∀ (r : ℕ) {i j : V}, (W ^ r) i j ≠ 0 → ∃ w : G.Walk i j, w.length = r
  | 0, i, j, h => by
    rw [pow_zero] at h
    by_cases hij : i = j
    · subst hij
      exact ⟨Walk.nil, rfl⟩
    · simp [Matrix.one_apply_ne hij] at h
  | r + 1, i, j, h => by
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 : (W ^ r) i k ≠ 0 := left_ne_zero_of_mul hk
    have h2 : W k j ≠ 0 := right_ne_zero_of_mul hk
    obtain ⟨w, hw⟩ := exists_walk_of_pow_ne_zero G W hW r h1
    exact ⟨w.concat (hW k j h2), by simp [hw]⟩

/-- If `W` is supported on edges of `G` and `(W ^ r) i j ≠ 0`, then `G.edist i j ≤ r`. -/
theorem edist_le_of_pow_ne_zero (G : SimpleGraph V) (W : Matrix V V ℝ)
    (hW : ∀ i j, W i j ≠ 0 → G.Adj i j) {r : ℕ} {i j : V} (h : (W ^ r) i j ≠ 0) :
    G.edist i j ≤ r := by
  obtain ⟨w, rfl⟩ := exists_walk_of_pow_ne_zero G W hW r h
  exact w.edist_le

/-- For the adjacency matrix `G.adjMatrix ℝ`, `(r : ℕ∞) < G.edist i j` implies
`((G.adjMatrix ℝ) ^ r) i j = 0`. -/
theorem pow_adjMatrix_eq_zero_of_lt_edist (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} {i j : V} (hlt : (r : ℕ∞) < G.edist i j) :
    ((G.adjMatrix ℝ) ^ r) i j = 0 := by
  by_contra hne
  have hle := edist_le_of_pow_ne_zero G (G.adjMatrix ℝ) (fun a b hab ↦ by
    by_contra hn
    simp [adjMatrix_apply, hn] at hab) hne
  exact not_le_of_gt hlt hle

/-- For `G.moorePenroseSymmAdj`, `(r : ℕ∞) < G.edist i j` implies
`(G.moorePenroseSymmAdj ^ r) i j = 0`. -/
theorem pow_moorePenroseSymmAdj_eq_zero_of_lt_edist (G : SimpleGraph V)
    {r : ℕ} {i j : V} (hlt : (r : ℕ∞) < G.edist i j) :
    (G.moorePenroseSymmAdj ^ r) i j = 0 := by
  let _ := Classical.decRel G.Adj
  by_contra hne
  have hle := edist_le_of_pow_ne_zero G G.moorePenroseSymmAdj (fun a b hab ↦ by
    by_contra hn
    simp [moorePenroseSymmAdj_apply, hn] at hab) hne
  exact not_le_of_gt hlt hle

/-- Every entry of `G.moorePenroseSymmAdj ^ r` is nonnegative. -/
theorem pow_moorePenroseSymmAdj_nonneg (G : SimpleGraph V) :
    ∀ (r : ℕ) (i j : V), 0 ≤ (G.moorePenroseSymmAdj ^ r) i j
  | 0, i, j => by
    rw [pow_zero]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  | r + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (pow_moorePenroseSymmAdj_nonneg G r i k) (G.moorePenroseSymmAdj_nonneg k j)

/-- Expansion of `((W ^ (m + 1)) i j)` as a sum of products along all vertex sequences of length
`m + 2` from `i` to `j`. -/
theorem pow_succ_eq_sum_pathVertices (W : Matrix V V ℝ) :
    ∀ (m : ℕ) (i j : V),
      (W ^ (m + 1)) i j =
        ∑ f : Fin m → V,
          ∏ l : Fin (m + 1), W (pathVertices i j f l.castSucc) (pathVertices i j f l.succ)
  | 0, i, j => by
    rw [pow_one, Finset.univ_unique, Finset.sum_singleton, Fin.prod_univ_one]
    rw [Fin.castSucc_zero, pathVertices_zero, show (0 : Fin 1).succ = Fin.last 1 from rfl,
      pathVertices_last]
  | m + 1, i, j => by
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [pow_succ_eq_sum_pathVertices W m _ j, Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun (p : V × (Fin m → V)) _ ↦ Fin.cons p.1 p.2)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ p₂ _ _ h ↦ ?_)
      (fun f _ ↦ ⟨(f 0, fun k ↦ f k.succ), Finset.mem_univ _, Fin.cons_self_tail f⟩)
      (fun p _ ↦ ?_)
    · refine Prod.ext ?_ ?_
      · simpa using congrArg (fun g : Fin (m + 1) → V ↦ g 0) h
      · funext k
        simpa using congrArg (fun g : Fin (m + 1) → V ↦ g k.succ) h
    · conv_rhs => rw [Fin.prod_univ_succ]
      have h0 : pathVertices i j (Fin.cons p.1 p.2) (0 : Fin (m + 2)).castSucc = i :=
        pathVertices_zero i j (Fin.cons p.1 p.2)
      have h1 : pathVertices i j (Fin.cons p.1 p.2) (0 : Fin (m + 2)).succ = p.1 := by
        have hs : (0 : Fin (m + 2)).succ = (0 : Fin (m + 1)).castSucc.succ := rfl
        rw [hs, pathVertices_inner, Fin.cons_zero]
      rw [h0, h1]
      congr 1
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      have hf0 : (Fin.cons p.1 p.2 : Fin (m + 1) → V) 0 = p.1 := by simp
      have hft : (fun k : Fin m ↦ (Fin.cons p.1 p.2 : Fin (m + 1) → V) k.succ) = p.2 :=
        funext fun k ↦ by simp
      have hs := pathVertices_succ i j (Fin.cons p.1 p.2)
      rw [hf0, hft] at hs
      rw [show l.succ.castSucc = l.castSucc.succ from rfl, ← hs l.castSucc, ← hs l.succ]

/-- On the geodesic boundary `G.edist i j = m + 1`, any matrix `W` supported on edges of `G` has
`((W ^ (m + 1)) i j)` equal to the sum exclusively over injective simple paths of length `m + 1`. -/
theorem pow_eq_sum_injective_of_edist_eq (G : SimpleGraph V) (W : Matrix V V ℝ)
    (hW : ∀ u v, W u v ≠ 0 → G.Adj u v) {m : ℕ} {i j : V}
    (hed : G.edist i j = ((m + 1 : ℕ) : ℕ∞)) :
    (W ^ (m + 1)) i j =
      ∑ f ∈ Finset.univ.filter (fun f : Fin m → V ↦ Function.Injective (pathVertices i j f)),
        ∏ l : Fin (m + 1), W (pathVertices i j f l.castSucc) (pathVertices i j f l.succ) := by
  rw [pow_succ_eq_sum_pathVertices, Finset.sum_filter]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  by_cases hadj : ∀ l : Fin (m + 1),
      G.Adj (pathVertices i j f l.castSucc) (pathVertices i j f l.succ)
  · simp only [pathVertices_injective_of_edist_eq G hed f hadj, ↓reduceIte]
  · push Not at hadj
    obtain ⟨l, hl⟩ := hadj
    have hzero : W (pathVertices i j f l.castSucc) (pathVertices i j f l.succ) = 0 := by
      by_contra hne
      exact hl (hW _ _ hne)
    have hprod : ∏ l' : Fin (m + 1),
        W (pathVertices i j f l'.castSucc) (pathVertices i j f l'.succ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ l) hzero
    simp only [hprod, ite_self]

/-- Geodesic-boundary simple-path expansion for `G.moorePenroseSymmAdj ^ (m + 1)`. -/
theorem pow_moorePenroseSymmAdj_eq_sum_injective_of_edist_eq (G : SimpleGraph V)
    {m : ℕ} {i j : V} (hed : G.edist i j = ((m + 1 : ℕ) : ℕ∞)) :
    (G.moorePenroseSymmAdj ^ (m + 1)) i j =
      ∑ f ∈ Finset.univ.filter (fun f : Fin m → V ↦ Function.Injective (pathVertices i j f)),
        ∏ l : Fin (m + 1),
          G.moorePenroseSymmAdj (pathVertices i j f l.castSucc) (pathVertices i j f l.succ) := by
  let _ := Classical.decRel G.Adj
  refine pow_eq_sum_injective_of_edist_eq G G.moorePenroseSymmAdj (fun u v huv ↦ ?_) hed
  by_contra hn
  simp [moorePenroseSymmAdj_apply, hn] at huv

/-- Along any edge-connected sequence of vertices `pathVertices i j f`, the product of entries of
`G.moorePenroseSymmAdj` collapses to `(√(deg(i) deg(j)))⁻¹ ∏ s, (deg(f s))⁻¹`. -/
theorem prod_moorePenroseSymmAdj_pathVertices (G : SimpleGraph V) [DecidableRel G.Adj]
    {i j : V} {m : ℕ} (f : Fin m → V)
    (hadj : ∀ l : Fin (m + 1),
      G.Adj (pathVertices i j f l.castSucc) (pathVertices i j f l.succ)) :
    ∏ l : Fin (m + 1),
        G.moorePenroseSymmAdj (pathVertices i j f l.castSucc) (pathVertices i j f l.succ) =
      (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ * ∏ s : Fin m, (G.degree (f s) : ℝ)⁻¹ := by
  have hdeg_congr : ∀ {v₁ v₂ : V}, v₁ = v₂ → G.degree v₁ = G.degree v₂ := by
    rintro _ _ rfl
    rfl
  let a : Fin (m + 2) → ℝ := fun k ↦ (Real.sqrt (G.degree (pathVertices i j f k) : ℝ))⁻¹
  have hfac : ∀ l : Fin (m + 1),
      G.moorePenroseSymmAdj (pathVertices i j f l.castSucc) (pathVertices i j f l.succ) =
        a l.castSucc * a l.succ := by
    intro l
    rw [moorePenroseSymmAdj_apply]
    simp only [hadj l, ↓reduceIte]
    rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_inv]
  simp_rw [hfac, Finset.prod_mul_distrib]
  have h1 : ∏ l : Fin (m + 1), a l.castSucc = a 0 * ∏ s : Fin m, a s.castSucc.succ := by
    rw [Fin.prod_univ_succ]
    rfl
  have h2 : ∏ l : Fin (m + 1), a l.succ =
      (∏ s : Fin m, a s.castSucc.succ) * a (Fin.last (m + 1)) := by
    rw [Fin.prod_univ_castSucc]
    rfl
  rw [h1, h2]
  have hprod_sq : (∏ s : Fin m, a s.castSucc.succ) * (∏ s : Fin m, a s.castSucc.succ) =
      ∏ s : Fin m, (G.degree (f s) : ℝ)⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    simp only [a, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _),
      hdeg_congr (pathVertices_inner i j f s)]
  have ha0 : a 0 = (Real.sqrt (G.degree i : ℝ))⁻¹ := by
    simp only [a, hdeg_congr (pathVertices_zero i j f)]
  have halast : a (Fin.last (m + 1)) = (Real.sqrt (G.degree j : ℝ))⁻¹ := by
    simp only [a, hdeg_congr (pathVertices_last i j f)]
  calc
    (a 0 * ∏ s : Fin m, a s.castSucc.succ) *
        ((∏ s : Fin m, a s.castSucc.succ) * a (Fin.last (m + 1)))
        = (a 0 * a (Fin.last (m + 1))) *
            ((∏ s : Fin m, a s.castSucc.succ) * (∏ s : Fin m, a s.castSucc.succ)) := by ring
    _ = (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ *
          ∏ s : Fin m, (G.degree (f s) : ℝ)⁻¹ := by
        rw [ha0, halast, hprod_sq, ← mul_inv, ← Real.sqrt_mul (Nat.cast_nonneg _)]

/-- Degree-denominated simple-path expansion of `(G.moorePenroseSymmAdj ^ (m + 1)) i j` on the
geodesic boundary `G.edist i j = m + 1`. -/
theorem pow_moorePenroseSymmAdj_eq_sum_inv_degree_of_edist_eq (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} {i j : V} (hed : G.edist i j = ((m + 1 : ℕ) : ℕ∞)) :
    (G.moorePenroseSymmAdj ^ (m + 1)) i j =
      (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ *
        ∑ f ∈ Finset.univ.filter (fun f : Fin m → V ↦ Function.Injective (pathVertices i j f)),
          (∏ l : Fin (m + 1),
            if G.Adj (pathVertices i j f l.castSucc) (pathVertices i j f l.succ)
              then (1 : ℝ) else 0) *
            ∏ s : Fin m, (G.degree (f s) : ℝ)⁻¹ := by
  rw [pow_moorePenroseSymmAdj_eq_sum_injective_of_edist_eq G hed, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  by_cases hadj : ∀ l : Fin (m + 1),
      G.Adj (pathVertices i j f l.castSucc) (pathVertices i j f l.succ)
  · have hprod1 : ∏ l : Fin (m + 1),
        (if G.Adj (pathVertices i j f l.castSucc) (pathVertices i j f l.succ)
          then (1 : ℝ) else 0) = 1 :=
      Finset.prod_eq_one fun l _ ↦ by simp [hadj l]
    rw [hprod1, one_mul, prod_moorePenroseSymmAdj_pathVertices G f hadj]
  · push Not at hadj
    obtain ⟨l, hl⟩ := hadj
    have hzero1 : ∏ l' : Fin (m + 1),
        G.moorePenroseSymmAdj (pathVertices i j f l'.castSucc) (pathVertices i j f l'.succ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl])
    have hzero2 : ∏ l' : Fin (m + 1),
        (if G.Adj (pathVertices i j f l'.castSucc) (pathVertices i j f l'.succ)
          then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl])
    rw [hzero1, hzero2, zero_mul, mul_zero]

end WalkSupport

/-! ### 3. Exact Finite-Graph Geodesic Partition Law -/

section GeodesicPartition

private lemma prob_mul_integral_cond {V : Type*} (μ : Measure (SimpleGraph V))
    [IsProbabilityMeasure μ] (s : Set (SimpleGraph V)) (f : SimpleGraph V → ℝ) :
    μ.real s * ∫ G, f G ∂(μ[| s]) = ∫ G in s, f G ∂μ := by
  by_cases h0 : μ s = 0
  · have hm : μ.real s = 0 := by simp [measureReal_def, h0]
    have hres : μ.restrict s = 0 := Measure.restrict_eq_zero.mpr h0
    simp [hm, hres]
  · have hne : μ.real s ≠ 0 := by
      rw [measureReal_def]
      exact ENNReal.toReal_ne_zero.mpr ⟨h0, measure_ne_top μ s⟩
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

section GeodesicPartitionUnrestricted

variable {V : Type*} [Finite V]

/-- Exact geodesic-length partition of any graph functional vanishing beyond distance `r` under an
arbitrary probability measure on `SimpleGraph V`. -/
theorem integral_eq_sum_edist_of_eq_zero (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    (i j : V) (r : ℕ) (f : SimpleGraph V → ℝ)
    (hzero : ∀ G : SimpleGraph V, (r : ℕ∞) < G.edist i j → f G = 0) :
    ∫ G, f G ∂μ =
      ∑ t ∈ Finset.range (r + 1),
        μ.real {G : SimpleGraph V | G.edist i j = (t : ℕ∞)} *
          ∫ G, f G ∂(μ[| {G : SimpleGraph V | G.edist i j = (t : ℕ∞)}]) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let E : ℕ → Set (SimpleGraph V) := fun t ↦ {G : SimpleGraph V | G.edist i j = (t : ℕ∞)}
  let B : Set (SimpleGraph V) := {G : SimpleGraph V | G.edist i j ≤ (r : ℕ∞)}
  have hB_eq : B = ⋃ t ∈ Finset.range (r + 1), E t := by
    ext G
    simp only [B, E, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff]
    constructor
    · intro hle
      have hnt : G.edist i j ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top r) hle
      refine ⟨(G.edist i j).toNat, ?_, ?_⟩
      · exact_mod_cast (ENat.natCast_toNat hnt).symm ▸ hle
      · exact (ENat.natCast_toNat hnt).symm
    · rintro ⟨t, htr, ht⟩
      rw [ht]
      exact_mod_cast htr
  have hint_eq : ∫ G, f G ∂μ = ∫ G in B, f G ∂μ := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun G hG ↦ ?_
    exact hzero G (lt_of_not_ge hG)
  rw [hint_eq, hB_eq, integral_biUnion_finset (Finset.range (r + 1))]
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    exact (prob_mul_integral_cond μ (E t) f).symm
  · intro t _
    exact (Set.toFinite (E t)).measurableSet
  · intro t₁ _ t₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro G h1 h2
    exact hne (ENat.natCast_inj.mp (h1.symm.trans h2))
  · intro _ _
    exact Integrable.of_finite.integrableOn

end GeodesicPartitionUnrestricted

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact geodesic-length partition for `(G.moorePenroseSymmAdj ^ r) i j` over `t ∈ 0..r` under
`SimpleGraph.inhomogeneousRandomMeasure`. -/
theorem integral_pow_moorePenroseSymmAdj_eq_sum_edist_range
    (p : Sym2 V → unitInterval) (i j : V) (r : ℕ) :
    ∫ G, (G.moorePenroseSymmAdj ^ r) i j ∂(inhomogeneousRandomMeasure V p) =
      ∑ t ∈ Finset.range (r + 1),
        (inhomogeneousRandomMeasure V p).real {G : SimpleGraph V | G.edist i j = (t : ℕ∞)} *
          ∫ G, (G.moorePenroseSymmAdj ^ r) i j
            ∂((inhomogeneousRandomMeasure V p)[| {G : SimpleGraph V | G.edist i j = (t : ℕ∞)}]) :=
  integral_eq_sum_edist_of_eq_zero (inhomogeneousRandomMeasure V p) i j r
    (fun G ↦ (G.moorePenroseSymmAdj ^ r) i j)
    (fun G hlt ↦ G.pow_moorePenroseSymmAdj_eq_zero_of_lt_edist hlt)

/-- Exact geodesic-length partition for distinct vertices `i ≠ j`:
`E[(Ahat ^ r)_{ij}] = ∑_{t=1}^r E[(Ahat ^ r)_{ij} | λ_{ij} = t] · P(λ_{ij} = t)`. -/
theorem integral_pow_moorePenroseSymmAdj_eq_sum_edist
    (p : Sym2 V → unitInterval) {i j : V} (hij : i ≠ j) (r : ℕ) :
    ∫ G, (G.moorePenroseSymmAdj ^ r) i j ∂(inhomogeneousRandomMeasure V p) =
      ∑ t ∈ Finset.Icc 1 r,
        (inhomogeneousRandomMeasure V p).real {G : SimpleGraph V | G.edist i j = (t : ℕ∞)} *
          ∫ G, (G.moorePenroseSymmAdj ^ r) i j
            ∂((inhomogeneousRandomMeasure V p)[|
              {G : SimpleGraph V | G.edist i j = (t : ℕ∞)}]) := by
  rw [integral_pow_moorePenroseSymmAdj_eq_sum_edist_range]
  have hrange : Finset.range (r + 1) = insert 0 (Finset.Icc 1 r) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnot0 : (0 : ℕ) ∉ Finset.Icc 1 r := by simp
  rw [hrange, Finset.sum_insert hnot0]
  have h0 : {G : SimpleGraph V | G.edist i j = ((0 : ℕ) : ℕ∞)} = ∅ := by
    ext G
    simp [hij]
  rw [h0]
  simp

end GeodesicPartition

/-! ### 4. Expected Graph Operators and Sparse-Ensemble Geodesic Hypothesis -/

section SparseEnsembleGeodesic

section ExpectedOperators

section ExpectedAdj

variable {V : Type*} [DecidableEq V]

/-- Combined entrywise formula for `SimpleGraph.expectedAdjMatrix`. -/
@[simp]
theorem expectedAdjMatrix_apply (p : Sym2 V → unitInterval) (i j : V) :
    expectedAdjMatrix p i j = if i = j then 0 else (p s(i, j) : ℝ) := by
  rw [expectedAdjMatrix_def]

/-- Every entry of `SimpleGraph.expectedAdjMatrix` is nonnegative. -/
theorem expectedAdjMatrix_nonneg (p : Sym2 V → unitInterval) (i j : V) :
    0 ≤ expectedAdjMatrix p i j := by
  rw [expectedAdjMatrix_apply]
  split_ifs
  · exact le_rfl
  · exact (p _).property.1

end ExpectedAdj

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Expected node degree vector `E[A] 1` under `inhomogeneousRandomMeasure V p`. -/
noncomputable def expectedDegreeVec (p : Sym2 V → unitInterval) : V → ℝ :=
  expectedAdjMatrix p *ᵥ (1 : V → ℝ)

theorem expectedDegreeVec_def (p : Sym2 V → unitInterval) :
    expectedDegreeVec p = expectedAdjMatrix p *ᵥ (1 : V → ℝ) := by
  unfold expectedDegreeVec
  rfl

theorem expectedDegreeVec_apply (p : Sym2 V → unitInterval) (i : V) :
    expectedDegreeVec p i = ∑ j : V, expectedAdjMatrix p i j := by
  simp [expectedDegreeVec_def, Matrix.mulVec, dotProduct]

theorem expectedDegreeVec_nonneg (p : Sym2 V → unitInterval) (i : V) :
    0 ≤ expectedDegreeVec p i := by
  rw [expectedDegreeVec_apply]
  exact Finset.sum_nonneg fun j _ ↦ expectedAdjMatrix_nonneg p i j

/-- Mean expected degree `(1 / |V|) ∑_i (E[A] 1)_i`. -/
noncomputable def expectedMeanDegree (p : Sym2 V → unitInterval) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ i : V, expectedDegreeVec p i

theorem expectedMeanDegree_def (p : Sym2 V → unitInterval) :
    expectedMeanDegree p = (Fintype.card V : ℝ)⁻¹ * ∑ i : V, expectedDegreeVec p i := by
  unfold expectedMeanDegree
  rfl

/-- Diagonal matrix `D̄ = diag(E[A] 1)` of expected degrees. -/
noncomputable def expectedDegreeDiag (p : Sym2 V → unitInterval) : Matrix V V ℝ :=
  Matrix.diagonal (expectedDegreeVec p)

theorem expectedDegreeDiag_def (p : Sym2 V → unitInterval) :
    expectedDegreeDiag p = Matrix.diagonal (expectedDegreeVec p) := by
  unfold expectedDegreeDiag
  rfl

/-- Diagonal matrix `D̄⁻¹/²` with `(i, i)` entry `(√(E[d_i]))⁻¹`. -/
noncomputable def expectedInvSqrtDegMatrix (p : Sym2 V → unitInterval) : Matrix V V ℝ :=
  Matrix.diagonal fun i ↦ (Real.sqrt (expectedDegreeVec p i))⁻¹

theorem expectedInvSqrtDegMatrix_def (p : Sym2 V → unitInterval) :
    expectedInvSqrtDegMatrix p = Matrix.diagonal fun i ↦ (Real.sqrt (expectedDegreeVec p i))⁻¹ := by
  unfold expectedInvSqrtDegMatrix
  rfl

@[simp]
theorem expectedInvSqrtDegMatrix_apply_self (p : Sym2 V → unitInterval) (i : V) :
    expectedInvSqrtDegMatrix p i i = (Real.sqrt (expectedDegreeVec p i))⁻¹ := by
  simp [expectedInvSqrtDegMatrix_def]

@[simp]
theorem expectedInvSqrtDegMatrix_apply_of_ne (p : Sym2 V → unitInterval) {i j : V} (h : i ≠ j) :
    expectedInvSqrtDegMatrix p i j = 0 := by
  simp [expectedInvSqrtDegMatrix_def, h]

/-- Diagonal matrix `D̄⁻¹` with `(i, i)` entry `(E[d_i])⁻¹`. -/
noncomputable def expectedInvDegMatrix (p : Sym2 V → unitInterval) : Matrix V V ℝ :=
  Matrix.diagonal fun i ↦ (expectedDegreeVec p i)⁻¹

theorem expectedInvDegMatrix_def (p : Sym2 V → unitInterval) :
    expectedInvDegMatrix p = Matrix.diagonal fun i ↦ (expectedDegreeVec p i)⁻¹ := by
  unfold expectedInvDegMatrix
  rfl

@[simp]
theorem expectedInvDegMatrix_apply_self (p : Sym2 V → unitInterval) (i : V) :
    expectedInvDegMatrix p i i = (expectedDegreeVec p i)⁻¹ := by
  simp [expectedInvDegMatrix_def]

@[simp]
theorem expectedInvDegMatrix_apply_of_ne (p : Sym2 V → unitInterval) {i j : V} (h : i ≠ j) :
    expectedInvDegMatrix p i j = 0 := by
  simp [expectedInvDegMatrix_def, h]

/-- Symmetric normalized expected adjacency matrix `D̄⁻¹/² E[A] D̄⁻¹/²`. -/
noncomputable def expectedSymmNormAdjMatrix (p : Sym2 V → unitInterval) : Matrix V V ℝ :=
  expectedInvSqrtDegMatrix p * expectedAdjMatrix p * expectedInvSqrtDegMatrix p

theorem expectedSymmNormAdjMatrix_def (p : Sym2 V → unitInterval) :
    expectedSymmNormAdjMatrix p =
      expectedInvSqrtDegMatrix p * expectedAdjMatrix p * expectedInvSqrtDegMatrix p := by
  unfold expectedSymmNormAdjMatrix
  rfl

@[simp]
theorem expectedSymmNormAdjMatrix_apply (p : Sym2 V → unitInterval) (i j : V) :
    expectedSymmNormAdjMatrix p i j =
      (Real.sqrt (expectedDegreeVec p i))⁻¹ * expectedAdjMatrix p i j *
        (Real.sqrt (expectedDegreeVec p j))⁻¹ := by
  rw [expectedSymmNormAdjMatrix_def, Matrix.mul_assoc, expectedInvSqrtDegMatrix_def,
    Matrix.diagonal_mul, Matrix.mul_diagonal, mul_assoc]

/-- Algebraic power identity `D̄⁻¹/² E[A] (D̄⁻¹ E[A])^(r-1) D̄⁻¹/² = (D̄⁻¹/² E[A] D̄⁻¹/²)^r`
for `1 ≤ r`. -/
theorem pow_expectedSymmNormAdjMatrix_eq (p : Sym2 V → unitInterval) {r : ℕ} (hr : 1 ≤ r) :
    expectedInvSqrtDegMatrix p * expectedAdjMatrix p *
        (expectedInvDegMatrix p * expectedAdjMatrix p) ^ (r - 1) * expectedInvSqrtDegMatrix p =
      (expectedSymmNormAdjMatrix p) ^ r := by
  have hsq : expectedInvSqrtDegMatrix p * expectedInvSqrtDegMatrix p = expectedInvDegMatrix p := by
    rw [expectedInvSqrtDegMatrix_def, expectedInvDegMatrix_def, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← mul_inv, Real.mul_self_sqrt (expectedDegreeVec_nonneg p i)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  clear hr
  induction m with
  | zero =>
    simp [expectedSymmNormAdjMatrix_def, Matrix.mul_assoc]
  | succ m ih =>
    simp only [Nat.add_sub_cancel] at ih ⊢
    calc
      expectedInvSqrtDegMatrix p * expectedAdjMatrix p *
          (expectedInvDegMatrix p * expectedAdjMatrix p) ^ (m + 1) * expectedInvSqrtDegMatrix p
          = (expectedInvSqrtDegMatrix p * expectedAdjMatrix p *
              (expectedInvDegMatrix p * expectedAdjMatrix p) ^ m * expectedInvSqrtDegMatrix p) *
              (expectedInvSqrtDegMatrix p * expectedAdjMatrix p * expectedInvSqrtDegMatrix p) := by
              rw [pow_succ]
              simp only [Matrix.mul_assoc]
              rw [← hsq]
              simp only [Matrix.mul_assoc]
      _ = (expectedSymmNormAdjMatrix p) ^ (m + 1) * expectedSymmNormAdjMatrix p := by
            rw [ih, expectedSymmNormAdjMatrix_def]
      _ = (expectedSymmNormAdjMatrix p) ^ (m + 2) := by
            rw [← pow_succ]

/-- Uniform entrywise bound on matrix powers `(expectedAdjMatrix p ^ r) u v` from an entrywise
bound `B` on `expectedAdjMatrix p`. -/
theorem pow_expectedAdjMatrix_le_of_entry_le (p : Sym2 V → unitInterval) {B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ u v : V, expectedAdjMatrix p u v ≤ B) :
    ∀ (r : ℕ), 1 ≤ r → ∀ u v : V,
      (expectedAdjMatrix p ^ r) u v ≤ (Fintype.card V : ℝ) ^ (r - 1) * B ^ r
  | 0, hr, _, _ => absurd hr (by omega)
  | 1, _, u, v => by simpa using hle u v
  | r + 2, _, u, v => by
    rw [pow_succ, Matrix.mul_apply]
    have hstep : ∀ w : V,
        (expectedAdjMatrix p ^ (r + 1)) u w * expectedAdjMatrix p w v ≤
          ((Fintype.card V : ℝ) ^ r * B ^ (r + 1)) * B := by
      intro w
      exact mul_le_mul (pow_expectedAdjMatrix_le_of_entry_le p hB hle (r + 1) (by omega) u w)
        (hle w v) (expectedAdjMatrix_nonneg p w v) (by positivity)
    calc
      ∑ w : V, (expectedAdjMatrix p ^ (r + 1)) u w * expectedAdjMatrix p w v
          ≤ ∑ _w : V, ((Fintype.card V : ℝ) ^ r * B ^ (r + 1)) * B :=
            Finset.sum_le_sum fun w _ ↦ hstep w
      _ = (Fintype.card V : ℝ) ^ (r + 1) * B ^ (r + 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring

end ExpectedOperators

/-- Entrywise expectation of `G.adjMatrix ℝ` under `inhomogeneousRandomMeasure V p`. -/
theorem integral_adjMatrix_inhomogeneousRandomMeasure (V : Type*) [Fintype V] [DecidableEq V]
    [∀ G : SimpleGraph V, DecidableRel G.Adj] (p : Sym2 V → unitInterval) (i j : V) :
    ∫ G, G.adjMatrix ℝ i j ∂(inhomogeneousRandomMeasure V p) = expectedAdjMatrix p i j := by
  by_cases hij : i = j
  · subst hij
    have hzero : ∀ G : SimpleGraph V, G.adjMatrix ℝ i i = 0 := fun G ↦ by
      simp [adjMatrix_apply]
    simp_rw [hzero]
    simp
  · have hnd : ¬ (s(i, j) : Sym2 V).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hij
    have hfun : (fun G : SimpleGraph V ↦ G.adjMatrix ℝ i j) =
        {G : SimpleGraph V | s(i, j) ∈ G.edgeSet}.indicator (fun _ ↦ (1 : ℝ)) := by
      funext G
      by_cases hadj : G.Adj i j
      · have hm : G ∈ {G : SimpleGraph V | s(i, j) ∈ G.edgeSet} := by simpa using hadj
        rw [Set.indicator_of_mem hm]
        simp [adjMatrix_apply, hadj]
      · have hm : G ∉ {G : SimpleGraph V | s(i, j) ∈ G.edgeSet} := by simpa using hadj
        rw [Set.indicator_of_notMem hm]
        simp [adjMatrix_apply, hadj]
    have hmset : MeasurableSet {G : SimpleGraph V | s(i, j) ∈ G.edgeSet} :=
      (Set.toFinite _).measurableSet
    rw [hfun, integral_indicator hmset, setIntegral_const, smul_eq_mul, mul_one,
      inhomogeneousRandomMeasure_real_edge_mem p hnd]
    simp [hij]

/-- Expectation of `G.degree i` under `inhomogeneousRandomMeasure V p`. -/
theorem integral_degree_inhomogeneousRandomMeasure (V : Type*) [Fintype V] [DecidableEq V]
    [∀ G : SimpleGraph V, DecidableRel G.Adj] (p : Sym2 V → unitInterval) (i : V) :
    ∫ G, (G.degree i : ℝ) ∂(inhomogeneousRandomMeasure V p) = expectedDegreeVec p i := by
  have hdeg : (fun G : SimpleGraph V ↦ (G.degree i : ℝ)) =
      fun G ↦ ∑ j : V, G.adjMatrix ℝ i j := by
    funext G
    rw [G.degree_eq_sum_if_adj (R := ℝ) i]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [adjMatrix_apply]
  rw [hdeg, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), expectedDegreeVec_apply]
  exact Finset.sum_congr rfl fun j _ ↦ integral_adjMatrix_inhomogeneousRandomMeasure V p i j

/-- Sparsity and degree-regularity regime for a sequence of inhomogeneous random graph ensembles
`(V n, p n)` as `|V n| → ∞`: positive expected degrees bounded proportionally to the mean degree,
edge probabilities `O(⟨d⟩ / n)`, and `⟨d⟩ = o(n)`. -/
def IsSparseEnsemble (V : ℕ → Type*) [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (p : ∀ n, Sym2 (V n) → unitInterval) : Prop :=
  Tendsto (fun n ↦ (Fintype.card (V n) : ℝ)) atTop atTop ∧
    (∀ᶠ n in atTop, 0 < expectedMeanDegree (p n)) ∧
    (∀ᶠ n in atTop, ∀ u : V n, 0 < expectedDegreeVec (p n) u) ∧
    (∃ C > 0, ∀ᶠ n in atTop, ∀ u v : V n,
      expectedAdjMatrix (p n) u v ≤
        C * expectedMeanDegree (p n) / (Fintype.card (V n) : ℝ)) ∧
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ᶠ n in atTop, ∀ u : V n,
      c₁ * expectedMeanDegree (p n) ≤ expectedDegreeVec (p n) u ∧
      expectedDegreeVec (p n) u ≤ c₂ * expectedMeanDegree (p n)) ∧
    (fun n ↦ expectedMeanDegree (p n)) =o[atTop] fun n ↦ (Fintype.card (V n) : ℝ)

theorem isSparseEnsemble_def (V : ℕ → Type*) [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (p : ∀ n, Sym2 (V n) → unitInterval) :
    IsSparseEnsemble V p ↔
      Tendsto (fun n ↦ (Fintype.card (V n) : ℝ)) atTop atTop ∧
        (∀ᶠ n in atTop, 0 < expectedMeanDegree (p n)) ∧
        (∀ᶠ n in atTop, ∀ u : V n, 0 < expectedDegreeVec (p n) u) ∧
        (∃ C > 0, ∀ᶠ n in atTop, ∀ u v : V n,
          expectedAdjMatrix (p n) u v ≤
            C * expectedMeanDegree (p n) / (Fintype.card (V n) : ℝ)) ∧
        (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ᶠ n in atTop, ∀ u : V n,
          c₁ * expectedMeanDegree (p n) ≤ expectedDegreeVec (p n) u ∧
          expectedDegreeVec (p n) u ≤ c₂ * expectedMeanDegree (p n)) ∧
        (fun n ↦ expectedMeanDegree (p n)) =o[atTop] fun n ↦ (Fintype.card (V n) : ℝ) := by
  unfold IsSparseEnsemble
  rfl

/-- Event in `SimpleGraph V` that all edges along `pathVertices i j f` are present. -/
def pathEdgeEvent {V : Type*} {i j : V} {m : ℕ} (f : Fin m → V) : Set (SimpleGraph V) :=
  {G : SimpleGraph V | ∀ l : Fin (m + 1),
    G.Adj (pathVertices i j f l.castSucc) (pathVertices i j f l.succ)}

theorem pathEdgeEvent_def {V : Type*} {i j : V} {m : ℕ} (f : Fin m → V) :
    pathEdgeEvent (i := i) (j := j) f =
      {G : SimpleGraph V | ∀ l : Fin (m + 1),
        G.Adj (pathVertices i j f l.castSucc) (pathVertices i j f l.succ)} := by
  unfold pathEdgeEvent
  rfl

/-- Exact conditional-expectation expansion of `(G.moorePenroseSymmAdj ^ (m + 1)) i j` given the
geodesic boundary `{G.edist i j = m + 1}` as a sum over injective simple paths of length `m + 1`. -/
theorem integral_cond_edist_pow_moorePenroseSymmAdj {V : Type*} [Fintype V] [DecidableEq V]
    (μ : Measure (SimpleGraph V)) (i j : V) (m : ℕ) :
    ∫ G, (G.moorePenroseSymmAdj ^ (m + 1)) i j
        ∂(μ[| {G : SimpleGraph V | G.edist i j = ((m + 1 : ℕ) : ℕ∞)}]) =
      ∑ f ∈ Finset.univ.filter (fun f : Fin m → V ↦ Function.Injective (pathVertices i j f)),
        ∫ G in pathEdgeEvent (i := i) (j := j) f,
          (Real.sqrt (((G.neighborSet i).ncard : ℝ) * (G.neighborSet j).ncard))⁻¹ *
            ∏ s : Fin m, ((G.neighborSet (f s)).ncard : ℝ)⁻¹
        ∂(μ[| {G : SimpleGraph V | G.edist i j = ((m + 1 : ℕ) : ℕ∞)}]) := by
  classical
  let S : Set (SimpleGraph V) := {G : SimpleGraph V | G.edist i j = ((m + 1 : ℕ) : ℕ∞)}
  change ∫ G, (G.moorePenroseSymmAdj ^ (m + 1)) i j ∂(μ[| S]) =
    ∑ f ∈ Finset.univ.filter (fun f : Fin m → V ↦ Function.Injective (pathVertices i j f)),
      ∫ G in pathEdgeEvent (i := i) (j := j) f,
        (Real.sqrt (((G.neighborSet i).ncard : ℝ) * (G.neighborSet j).ncard))⁻¹ *
          ∏ s : Fin m, ((G.neighborSet (f s)).ncard : ℝ)⁻¹
      ∂(μ[| S])
  by_cases h0 : μ S = 0
  · rw [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero h0]
    simp
  · have hmS : MeasurableSet S := (Set.toFinite S).measurableSet
    have hae : ∀ᵐ G ∂(μ[| S]), G.edist i j = ((m + 1 : ℕ) : ℕ∞) := ae_cond_mem hmS
    have hint_eq :
        ∫ G, (G.moorePenroseSymmAdj ^ (m + 1)) i j ∂(μ[| S]) =
          ∫ G, (∑ f ∈ Finset.univ.filter
              (fun f : Fin m → V ↦ Function.Injective (pathVertices i j f)),
            (pathEdgeEvent (i := i) (j := j) f).indicator
              (fun G' ↦
                (Real.sqrt (((G'.neighborSet i).ncard : ℝ) * (G'.neighborSet j).ncard))⁻¹ *
                  ∏ s : Fin m, ((G'.neighborSet (f s)).ncard : ℝ)⁻¹) G) ∂(μ[| S]) := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with G hG
      have hdeg : ∀ u : V, (G.degree u : ℝ) = ((G.neighborSet u).ncard : ℝ) := fun u ↦ by
        rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, G.coe_neighborFinset]
      rw [pow_moorePenroseSymmAdj_eq_sum_inv_degree_of_edist_eq G hG, Finset.mul_sum]
      simp_rw [hdeg]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      by_cases hf : G ∈ pathEdgeEvent (i := i) (j := j) f
      · rw [pathEdgeEvent_def] at hf
        have hprod : ∏ l : Fin (m + 1),
            (if G.Adj (pathVertices i j f l.castSucc) (pathVertices i j f l.succ)
              then (1 : ℝ) else 0) = 1 :=
          Finset.prod_eq_one fun l _ ↦ by simp [hf l]
        rw [Set.indicator_of_mem (pathEdgeEvent_def f ▸ hf), hprod, one_mul]
      · have hex : ∃ l : Fin (m + 1),
            ¬ G.Adj (pathVertices i j f l.castSucc) (pathVertices i j f l.succ) := by
          by_contra hall
          push Not at hall
          exact hf hall
        obtain ⟨l, hl⟩ := hex
        have hprod : ∏ l' : Fin (m + 1),
            (if G.Adj (pathVertices i j f l'.castSucc) (pathVertices i j f l'.succ)
              then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl])
        rw [Set.indicator_of_notMem hf, hprod, zero_mul, mul_zero]
    rw [hint_eq, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [integral_indicator (Set.toFinite _).measurableSet]

/-- If `(expectedAdjMatrix p ^ (m + 1)) i j = 0`, then `G.edist i j = m + 1` has probability `0`
under `inhomogeneousRandomMeasure V p`. -/
theorem measureReal_edist_eq_zero_of_pow_expectedAdjMatrix_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] (p : Sym2 V → unitInterval) {m : ℕ} {i j : V}
    (h0 : (expectedAdjMatrix p ^ (m + 1)) i j = 0) :
    (inhomogeneousRandomMeasure V p).real
      {G : SimpleGraph V | G.edist i j = ((m + 1 : ℕ) : ℕ∞)} = 0 := by
  let S : Set (SimpleGraph V) := {G : SimpleGraph V | G.edist i j = ((m + 1 : ℕ) : ℕ∞)}
  change (inhomogeneousRandomMeasure V p).real S = 0
  have hsum :
      ∑ f : Fin m → V, ∏ l : Fin (m + 1),
          expectedAdjMatrix p (pathVertices i j f l.castSucc) (pathVertices i j f l.succ) = 0 := by
    rwa [← pow_succ_eq_sum_pathVertices]
  have hprod0 : ∀ f : Fin m → V,
      ∏ l : Fin (m + 1),
        expectedAdjMatrix p (pathVertices i j f l.castSucc) (pathVertices i j f l.succ) = 0 :=
    fun f ↦ (Finset.sum_eq_zero_iff_of_nonneg fun f _ ↦ Finset.prod_nonneg fun l _ ↦
      expectedAdjMatrix_nonneg p _ _).mp hsum f (Finset.mem_univ f)
  have hae : ∀ᵐ G ∂(inhomogeneousRandomMeasure V p),
      ∀ e ∈ G.edgeSet, 0 < (p e : ℝ) := by
    rw [ae_iff_inhomogeneousRandomMeasure]
    intro G hpos e heG
    exact (inhomogeneousWeight_pos_iff.mp hpos).1 e heG
  have hsub : S ⊆ {G : SimpleGraph V | ¬ ∀ e ∈ G.edgeSet, 0 < (p e : ℝ)} := by
    intro G (heq : G.edist i j = ((m + 1 : ℕ) : ℕ∞)) hG
    obtain ⟨w, hw⟩ := exists_walk_of_edist_eq_coe heq
    have hw_get : ∀ k : ℕ, k ≤ m → G.Adj (w.getVert k) (w.getVert (k + 1)) := fun k hk ↦
      w.adj_getVert_succ (by omega)
    let f : Fin m → V := fun k ↦ w.getVert (k.val + 1)
    have hpv : ∀ t : Fin (m + 2), pathVertices i j f t = w.getVert t.val := by
      intro t
      refine Fin.cases ?_ (fun r ↦ ?_) t
      · simp [pathVertices_zero, w.getVert_zero]
      · refine Fin.lastCases ?_ (fun s ↦ ?_) r
        · simp [pathVertices_last, ← hw, w.getVert_length]
        · simp [pathVertices_inner, f]
    have hpos : ∏ l : Fin (m + 1),
        expectedAdjMatrix p (pathVertices i j f l.castSucc) (pathVertices i j f l.succ) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun l _ ↦ ?_
      rw [hpv l.castSucc, hpv l.succ]
      have hadj : G.Adj (w.getVert l.val) (w.getVert (l.val + 1)) :=
        hw_get l.val (Nat.lt_succ_iff.mp l.isLt)
      simp only [expectedAdjMatrix_apply, Fin.val_castSucc, Fin.val_succ, hadj.ne, ↓reduceIte]
      exact (hG s(w.getVert l.val, w.getVert (l.val + 1)) (by simpa using hadj)).ne'
    exact hpos (hprod0 f)
  have hS0 : (inhomogeneousRandomMeasure V p) S = 0 :=
    measure_mono_null hsub (ae_iff.mp hae)
  rw [measureReal_def, hS0, ENNReal.toReal_zero]

/-- Product of expected edge probabilities along `pathVertices i j f`. -/
noncomputable def pathExpectedEdgeProd {V : Type*} [DecidableEq V]
    (p : Sym2 V → unitInterval) {i j : V} {m : ℕ} (f : Fin m → V) : ℝ :=
  ∏ l : Fin (m + 1),
    expectedAdjMatrix p (pathVertices i j f l.castSucc) (pathVertices i j f l.succ)

theorem pathExpectedEdgeProd_def {V : Type*} [DecidableEq V]
    (p : Sym2 V → unitInterval) {i j : V} {m : ℕ} (f : Fin m → V) :
    pathExpectedEdgeProd p (i := i) (j := j) f =
      ∏ l : Fin (m + 1),
        expectedAdjMatrix p (pathVertices i j f l.castSucc) (pathVertices i j f l.succ) := by
  unfold pathExpectedEdgeProd
  rfl

end SparseEnsembleGeodesic

end SimpleGraph
