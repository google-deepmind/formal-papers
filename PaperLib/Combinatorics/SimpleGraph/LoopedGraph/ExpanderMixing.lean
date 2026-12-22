module

public import PaperLib.Combinatorics.SimpleGraph.LoopedGraph.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Looped Pseudo-Random Graphs and the Expander Mixing Lemma

This module develops degrees, regularity, $(n, d, \lambda)$-spectral expansion, neighborhood
variance bounds, and the Expander Mixing Lemma for finite undirected graphs with self-loops
(`LoopedGraph`) on top of `PaperLib.Combinatorics.SimpleGraph.LoopedGraph.Basic`, following the
classical spectral pseudo-randomness framework of Alon and Spencer (*The Probabilistic Method*,
Chapter 9.2):

1. **Neighborhoods, looped degrees, and regularity**:
   `LoopedGraph.neighborFinset`, `LoopedGraph.neighborFinsetIn`, looped vertex degree
   `LoopedGraph.degree` (where each self-loop contributes `1`), regularity
   `LoopedGraph.IsRegularOfDegree`, Schur's test
   `LoopedGraph.IsRegularOfDegree.dotProduct_adjMatrix_mulVec_self_le`, the spectral radius bound
   `LoopedGraph.IsRegularOfDegree.abs_adjEigenvalues_le`, and top eigenvalue identification
   `LoopedGraph.IsRegularOfDegree.adjEigenvalues_zero_eq`.
2. **Looped $(n, d, \lambda)$-graphs and the Expander Mixing Lemma**:
   spectral expansion `LoopedGraph.IsNdlGraph`, zero-sum Rayleigh contraction
   `LoopedGraph.IsNdlGraph.dotProduct_adjMatrix_mulVec_self_le`, ordered inter-set edge counts
   `LoopedGraph.edgeCountBetween`, the neighborhood variance bound
   `LoopedGraph.IsNdlGraph.sum_sq_neighborFinsetIn_sub_le`, and the looped Expander Mixing Lemma
   `LoopedGraph.IsNdlGraph.abs_edgeCountBetween_sub_le`.
3. **Concrete non-vacuity and sharpness witnesses**:
   `LoopedGraph.isNdlGraph_top_withLoops_univ`, `LoopedGraph.isNdlGraph_top_toLoopedGraph`,
   `LoopedGraph.exists_nontrivial_isNdlGraph`, `LoopedGraph.isNdlGraph_bot_withLoops_univ`,
   `LoopedGraph.not_isNdlGraph_bot_withLoops_univ_fin_two`, and
   `LoopedGraph.exists_regular_not_isNdlGraph`.

All results are proved under standard Lean axioms.

## Main declarations

- **Neighborhoods & regularity**: `LoopedGraph.neighborFinset`, `LoopedGraph.neighborFinsetIn`,
  `LoopedGraph.degree`, `LoopedGraph.card_neighborFinsetIn_le_degree`,
  `LoopedGraph.sum_adjMatrix_row`, `LoopedGraph.sum_adjMatrix_col`,
  `LoopedGraph.IsRegularOfDegree`, `LoopedGraph.IsRegularOfDegree.adjMatrix_mulVec_const`,
  `LoopedGraph.IsRegularOfDegree.dotProduct_adjMatrix_mulVec_self_le`,
  `LoopedGraph.IsRegularOfDegree.abs_adjEigenvalues_le`,
  `LoopedGraph.IsRegularOfDegree.adjEigenvalues_zero_eq`.
- **Spectral expansion & mixing**: `LoopedGraph.IsNdlGraph`,
  `LoopedGraph.IsNdlGraph.dotProduct_adjMatrix_mulVec_self_le`, `LoopedGraph.edgeCountBetween`,
  `LoopedGraph.edgeCountBetween_comm`, `LoopedGraph.edgeCountBetween_eq_sum_neighborFinsetIn`,
  `LoopedGraph.edgeCountBetween_eq_zero_iff`,
  `LoopedGraph.IsNdlGraph.sum_sq_neighborFinsetIn_sub_le`,
  `LoopedGraph.IsNdlGraph.abs_edgeCountBetween_sub_le`.
- **Non-vacuity & sharpness witnesses**: `LoopedGraph.isNdlGraph_top_withLoops_univ`,
  `LoopedGraph.isNdlGraph_top_toLoopedGraph`, `LoopedGraph.exists_nontrivial_isNdlGraph`,
  `LoopedGraph.isNdlGraph_bot_withLoops_univ`,
  `LoopedGraph.not_isNdlGraph_bot_withLoops_univ_fin_two`,
  `LoopedGraph.exists_regular_not_isNdlGraph`.

## References

* Dror Chawin, Ishay Haviv, *Nearly Orthogonal Sets over Finite Fields*, arXiv:2402.08274 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open Finset
open scoped Matrix

namespace LoopedGraph

private noncomputable def adjEigenbasis {V : Type*} [Fintype V] [DecidableEq V]
    (L : LoopedGraph V) : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
  L.isHermitian_adjMatrix_real.eigenvectorBasis.reindex
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm

private lemma adjMatrix_mulVec_adjEigenbasis {V : Type*} [Fintype V] [DecidableEq V]
    (L : LoopedGraph V) (i : Fin (Fintype.card V)) :
    L.adjMatrix ℝ *ᵥ (L.adjEigenbasis i).ofLp = L.adjEigenvalues i • (L.adjEigenbasis i).ofLp := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have heig : L.isHermitian_adjMatrix_real.eigenvalues (e i) = L.adjEigenvalues i := by
    simp [Matrix.IsHermitian.eigenvalues, e, adjEigenvalues_def]
  simpa [adjEigenbasis, e, OrthonormalBasis.reindex_apply, heig] using
    L.isHermitian_adjMatrix_real.mulVec_eigenvectorBasis (e i)

private lemma toEuclideanLin_adjEigenbasis {V : Type*} [Fintype V] [DecidableEq V]
    (L : LoopedGraph V) (i : Fin (Fintype.card V)) :
    (L.adjMatrix ℝ).toEuclideanLin (L.adjEigenbasis i) =
      L.adjEigenvalues i • L.adjEigenbasis i := by
  apply WithLp.ofLp_injective 2
  simpa [Matrix.toLpLin_apply] using L.adjMatrix_mulVec_adjEigenbasis i

/-! ### 1. Neighborhoods, Looped Degrees, and Regularity -/

section NeighborhoodsAndRegularity

variable {V : Type*}

/-- The finset of neighbors of `v` in a finite looped graph `L` (including `v` itself when `L`
has a self-loop at `v`). -/
noncomputable def neighborFinset [Fintype V] (L : LoopedGraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter (L.Adj v)

/-- Definitional characterization of `LoopedGraph.neighborFinset` for a decidable predicate. -/
theorem neighborFinset_def [Fintype V] (L : LoopedGraph V) (v : V) [DecidablePred (L.Adj v)] :
    L.neighborFinset v = Finset.univ.filter (L.Adj v) := by
  classical
  ext w
  simp only [neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership characterization for `LoopedGraph.neighborFinset`. -/
@[simp, grind =]
theorem mem_neighborFinset [Fintype V] {L : LoopedGraph V} {v w : V} :
    w ∈ L.neighborFinset v ↔ L.Adj v w := by
  classical
  simp only [neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The finset `N_C(v)` of vertices in `C : Finset V` that are adjacent to `v` in `L` (including
`v` itself if `v ∈ C` and `L` has a self-loop at `v`). -/
noncomputable def neighborFinsetIn (L : LoopedGraph V) (C : Finset V) (v : V) : Finset V := by
  classical exact C.filter (fun u ↦ L.Adj u v)

/-- Definitional characterization of `LoopedGraph.neighborFinsetIn` for a decidable predicate. -/
theorem neighborFinsetIn_def (L : LoopedGraph V) (C : Finset V) (v : V)
    [DecidablePred (fun u ↦ L.Adj u v)] :
    L.neighborFinsetIn C v = C.filter (fun u ↦ L.Adj u v) := by
  classical
  ext u
  simp only [neighborFinsetIn, Finset.mem_filter]

/-- Membership characterization for `LoopedGraph.neighborFinsetIn`. -/
@[simp, grind =]
theorem mem_neighborFinsetIn {L : LoopedGraph V} {C : Finset V} {u v : V} :
    u ∈ L.neighborFinsetIn C v ↔ u ∈ C ∧ L.Adj u v := by
  classical
  simp only [neighborFinsetIn, Finset.mem_filter]

/-- The degree of a vertex `v` in a finite looped graph `L`, where a self-loop at `v` contributes
`1` to the degree. -/
noncomputable def degree [Fintype V] (L : LoopedGraph V) (v : V) : ℕ :=
  (L.neighborFinset v).card

/-- Definitional expansion of `LoopedGraph.degree`. -/
theorem degree_def [Fintype V] (L : LoopedGraph V) (v : V) :
    L.degree v = (L.neighborFinset v).card := by rfl

/-- The restricted neighbor count `(L.neighborFinsetIn C v).card` is bounded by `L.degree v`. -/
theorem card_neighborFinsetIn_le_degree [Fintype V] (L : LoopedGraph V) (C : Finset V) (v : V) :
    (L.neighborFinsetIn C v).card ≤ L.degree v := by
  rw [degree_def]
  refine Finset.card_le_card fun u hu ↦ ?_
  rw [mem_neighborFinsetIn] at hu
  exact mem_neighborFinset.mpr (L.adj_symm hu.2)

/-- Each row sum of `L.adjMatrix R` equals `(L.degree v : R)`. -/
theorem sum_adjMatrix_row [Fintype V] (L : LoopedGraph V) (R : Type*) [AddCommMonoidWithOne R]
    (v : V) : ∑ w : V, L.adjMatrix R v w = (L.degree v : R) := by
  classical
  rw [degree_def, neighborFinset_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases h : L.Adj v w <;> simp [h]

/-- Each column sum of `L.adjMatrix R` equals `(L.degree v : R)`. -/
theorem sum_adjMatrix_col [Fintype V] (L : LoopedGraph V) (R : Type*) [AddCommMonoidWithOne R]
    (v : V) : ∑ u : V, L.adjMatrix R u v = (L.degree v : R) := by
  refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans (L.sum_adjMatrix_row R v)
  by_cases h : L.Adj u v
  · rw [adjMatrix_apply_of_adj h, adjMatrix_apply_of_adj (L.adj_symm h)]
  · rw [adjMatrix_apply_of_not_adj h, adjMatrix_apply_of_not_adj (fun hvu ↦ h (L.adj_symm hvu))]

/-- A finite looped graph `L` is `d`-regular (`IsRegularOfDegree d`) if every vertex has looped
degree `d`. -/
def IsRegularOfDegree [Fintype V] (L : LoopedGraph V) (d : ℕ) : Prop :=
  ∀ v : V, L.degree v = d

/-- Definitional expansion of `LoopedGraph.IsRegularOfDegree`. -/
theorem isRegularOfDegree_def [Fintype V] (L : LoopedGraph V) (d : ℕ) :
    L.IsRegularOfDegree d = ∀ v : V, L.degree v = d := by rfl

/-- Characterization of `LoopedGraph.IsRegularOfDegree`. -/
@[grind =]
theorem isRegularOfDegree_iff [Fintype V] {L : LoopedGraph V} {d : ℕ} :
    L.IsRegularOfDegree d ↔ ∀ v : V, L.degree v = d := by exact Iff.rfl

/-- Every vertex of a `d`-regular looped graph has degree `d`. -/
theorem IsRegularOfDegree.degree_eq [Fintype V] {L : LoopedGraph V} {d : ℕ}
    (h : L.IsRegularOfDegree d) (v : V) : L.degree v = d := h v

/-- Every row sum of the adjacency matrix of a `d`-regular looped graph equals `(d : R)`. -/
theorem IsRegularOfDegree.sum_adjMatrix_row [Fintype V] {L : LoopedGraph V} {d : ℕ}
    (h : L.IsRegularOfDegree d) (R : Type*) [AddCommMonoidWithOne R] (v : V) :
    ∑ w : V, L.adjMatrix R v w = (d : R) := by
  rw [L.sum_adjMatrix_row R v, h.degree_eq v]

/-- Every column sum of the adjacency matrix of a `d`-regular looped graph equals `(d : R)`. -/
theorem IsRegularOfDegree.sum_adjMatrix_col [Fintype V] {L : LoopedGraph V} {d : ℕ}
    (h : L.IsRegularOfDegree d) (R : Type*) [AddCommMonoidWithOne R] (v : V) :
    ∑ u : V, L.adjMatrix R u v = (d : R) := by
  rw [L.sum_adjMatrix_col R v, h.degree_eq v]

/-- Left multiplication of a constant vector by `L.adjMatrix R` scales it by `d` when `L` is
`d`-regular. -/
theorem IsRegularOfDegree.adjMatrix_mulVec_const [Fintype V] {L : LoopedGraph V} {d : ℕ}
    (h : L.IsRegularOfDegree d) {R : Type*} [Semiring R] (c : R) :
    L.adjMatrix R *ᵥ Function.const V c = Function.const V ((d : R) * c) := by
  ext v
  simp only [Matrix.mulVec, dotProduct, Function.const_apply, ← Finset.sum_mul,
    h.sum_adjMatrix_row R v]

/-- Schur's test for a `d`-regular finite looped graph:
`(L.adjMatrix ℝ *ᵥ g) ⬝ᵥ (L.adjMatrix ℝ *ᵥ g) ≤ (d : ℝ) ^ 2 * (g ⬝ᵥ g)` for every `g : V → ℝ`. -/
theorem IsRegularOfDegree.dotProduct_adjMatrix_mulVec_self_le [Fintype V] {L : LoopedGraph V}
    {d : ℕ} (h : L.IsRegularOfDegree d) (g : V → ℝ) :
    (L.adjMatrix ℝ *ᵥ g) ⬝ᵥ (L.adjMatrix ℝ *ᵥ g) ≤ (d : ℝ) ^ 2 * (g ⬝ᵥ g) := by
  have hidem : ∀ u v : V, L.adjMatrix ℝ u v ^ 2 = L.adjMatrix ℝ u v := fun u v ↦ by
    by_cases hadj : L.Adj u v <;> simp [hadj]
  have hpt : ∀ v : V, (L.adjMatrix ℝ *ᵥ g) v * (L.adjMatrix ℝ *ᵥ g) v ≤
      (d : ℝ) * ∑ w : V, L.adjMatrix ℝ v w * (g w * g w) := fun v ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
      (fun w ↦ L.adjMatrix ℝ v w) (fun w ↦ L.adjMatrix ℝ v w * g w)
    have hlhs : ∑ w : V, L.adjMatrix ℝ v w * (L.adjMatrix ℝ v w * g w) =
        (L.adjMatrix ℝ *ᵥ g) v := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [← mul_assoc, ← sq, hidem]
    have hrhs1 : ∑ w : V, L.adjMatrix ℝ v w ^ 2 = (d : ℝ) := by
      simp_rw [hidem]; exact h.sum_adjMatrix_row ℝ v
    have hrhs2 : ∑ w : V, (L.adjMatrix ℝ v w * g w) ^ 2 =
        ∑ w : V, L.adjMatrix ℝ v w * (g w * g w) :=
      Finset.sum_congr rfl fun w _ ↦ by rw [mul_pow, hidem, sq (g w)]
    rw [hlhs, hrhs1, hrhs2] at hcs
    simpa only [sq] using hcs
  calc (L.adjMatrix ℝ *ᵥ g) ⬝ᵥ (L.adjMatrix ℝ *ᵥ g)
      ≤ ∑ v : V, (d : ℝ) * ∑ w : V, L.adjMatrix ℝ v w * (g w * g w) :=
        Finset.sum_le_sum fun v _ ↦ hpt v
    _ = (d : ℝ) * ∑ w : V, (∑ v : V, L.adjMatrix ℝ v w) * (g w * g w) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        simp_rw [← Finset.sum_mul]
    _ = (d : ℝ) ^ 2 * (g ⬝ᵥ g) := by
        simp_rw [h.sum_adjMatrix_col ℝ, ← Finset.mul_sum, dotProduct, ← mul_assoc, sq]

/-- Every real adjacency eigenvalue of a `d`-regular finite looped graph has absolute value at most
`d`. -/
theorem IsRegularOfDegree.abs_adjEigenvalues_le [Fintype V] [DecidableEq V] {L : LoopedGraph V}
    {d : ℕ} (h : L.IsRegularOfDegree d) (i : Fin (Fintype.card V)) :
    |L.adjEigenvalues i| ≤ (d : ℝ) := by
  let vE := L.adjEigenbasis i
  let v : V → ℝ := vE.ofLp
  have hnorm_v : v ⬝ᵥ v = 1 := by
    have hnorm : ‖vE‖ ^ 2 = 1 := by rw [L.adjEigenbasis.orthonormal.1 i]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    simp only [Real.norm_eq_abs, sq_abs] at hnorm
    simpa only [v, dotProduct, sq] using hnorm
  have hschur := h.dotProduct_adjMatrix_mulVec_self_le v
  rw [L.adjMatrix_mulVec_adjEigenbasis i, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    smul_eq_mul, hnorm_v, mul_one, mul_one, ← sq, ← sq_abs] at hschur
  exact le_of_sq_le_sq (by simpa only [sq] using hschur) (Nat.cast_nonneg d)

/-- In a `d`-regular looped graph on a nonempty finite vertex set, the leading real adjacency
eigenvalue equals `d`. -/
theorem IsRegularOfDegree.adjEigenvalues_zero_eq [Fintype V] [DecidableEq V] [Nonempty V]
    {L : LoopedGraph V} {d : ℕ} (h : L.IsRegularOfDegree d) :
    L.adjEigenvalues ⟨0, Fintype.card_pos⟩ = (d : ℝ) := by
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hle : L.adjEigenvalues i₀ ≤ (d : ℝ) :=
    (le_abs_self _).trans (h.abs_adjEigenvalues_le i₀)
  let b := L.adjEigenbasis
  let T := (L.adjMatrix ℝ).toEuclideanLin
  have hT_symm : T.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr L.isHermitian_adjMatrix_real
  let ones : V → ℝ := Function.const V 1
  let onesE : EuclideanSpace ℝ V := WithLp.toLp 2 ones
  have hT_ones : T onesE = (d : ℝ) • onesE := by
    apply WithLp.ofLp_injective 2
    ext v
    simp [T, Matrix.toLpLin_apply, onesE, ones, Matrix.mulVec, dotProduct, h.sum_adjMatrix_row ℝ]
  have hnorm_ones : ‖onesE‖ ^ 2 = ∑ i : Fin (Fintype.card V), (inner ℝ (b i) onesE) ^ 2 := by
    rw [← b.sum_sq_norm_inner_right onesE]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [sq_abs]
  have hray_eq : (d : ℝ) * ‖onesE‖ ^ 2 =
      ∑ i : Fin (Fintype.card V), L.adjEigenvalues i * (inner ℝ (b i) onesE) ^ 2 := by
    have hinner : inner ℝ onesE (T onesE) = (d : ℝ) * ‖onesE‖ ^ 2 := by
      rw [hT_ones, inner_smul_right, real_inner_self_eq_norm_sq]
    have hexp : inner ℝ onesE (T onesE) =
        ∑ i : Fin (Fintype.card V), L.adjEigenvalues i * (inner ℝ (b i) onesE) ^ 2 := by
      calc inner ℝ onesE (T onesE)
          = inner ℝ (∑ i : Fin (Fintype.card V), inner ℝ (b i) onesE • b i) (T onesE) := by
            nth_rw 1 [← b.sum_repr' onesE]
        _ = ∑ i : Fin (Fintype.card V), inner ℝ (b i) onesE * inner ℝ (b i) (T onesE) := by
            rw [sum_inner]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [inner_smul_left, starRingEnd_apply, star_trivial]
        _ = ∑ i : Fin (Fintype.card V), L.adjEigenvalues i * (inner ℝ (b i) onesE) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [← hT_symm (b i) onesE, L.toEuclideanLin_adjEigenbasis i, inner_smul_left,
                starRingEnd_apply, star_trivial]
              ring
    rw [← hinner, hexp]
  have hray_le : (d : ℝ) * ‖onesE‖ ^ 2 ≤ L.adjEigenvalues i₀ * ‖onesE‖ ^ 2 := by
    rw [hray_eq, hnorm_ones, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (L.adjEigenvalues_antitone (Fin.zero_le i)) (sq_nonneg _)
  have hnorm_pos : 0 < ‖onesE‖ ^ 2 := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hne : onesE ≠ 0 := fun h0 ↦ by
      have hv0 := congrArg (fun x : EuclideanSpace ℝ V ↦ x.ofLp v₀) h0
      simp [onesE, ones] at hv0
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  exact le_antisymm hle (le_of_mul_le_mul_right hray_le hnorm_pos)

end NeighborhoodsAndRegularity

/-! ### 2. Looped $(n, d, \lambda)$-Graphs and the Expander Mixing Lemma -/

section NdlAndExpanderMixing

variable {V : Type*}

/-- A finite looped graph `L` on `V` is an `(n, d, lam)`-graph if `Fintype.card V = n`, `L` is
`d`-regular, `0 ≤ lam`, and every nontrivial real adjacency eigenvalue `L.adjEigenvalues i`
(`0 < i`) satisfies `|L.adjEigenvalues i| ≤ lam`. -/
def IsNdlGraph [Fintype V] [DecidableEq V] (L : LoopedGraph V) (n d : ℕ) (lam : ℝ) : Prop :=
  Fintype.card V = n ∧ L.IsRegularOfDegree d ∧ 0 ≤ lam ∧
    ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → |L.adjEigenvalues i| ≤ lam

/-- Definitional expansion of `LoopedGraph.IsNdlGraph`. -/
theorem isNdlGraph_def [Fintype V] [DecidableEq V] (L : LoopedGraph V) (n d : ℕ) (lam : ℝ) :
    L.IsNdlGraph n d lam =
      (Fintype.card V = n ∧ L.IsRegularOfDegree d ∧ 0 ≤ lam ∧
        ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → |L.adjEigenvalues i| ≤ lam) := by rfl

/-- Characterization of `LoopedGraph.IsNdlGraph`. -/
@[grind =]
theorem isNdlGraph_iff [Fintype V] [DecidableEq V] {L : LoopedGraph V} {n d : ℕ} {lam : ℝ} :
    L.IsNdlGraph n d lam ↔
      Fintype.card V = n ∧ L.IsRegularOfDegree d ∧ 0 ≤ lam ∧
        ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → |L.adjEigenvalues i| ≤ lam := by exact Iff.rfl

section Accessors

variable [Fintype V] [DecidableEq V] {L : LoopedGraph V} {n d : ℕ} {lam : ℝ}

/-- The vertex cardinality of an `(n, d, lam)`-graph equals `n`. -/
theorem IsNdlGraph.card_eq (h : L.IsNdlGraph n d lam) : Fintype.card V = n := h.1

/-- An `(n, d, lam)`-graph is `d`-regular. -/
theorem IsNdlGraph.isRegularOfDegree (h : L.IsNdlGraph n d lam) : L.IsRegularOfDegree d := h.2.1

/-- The spectral bound `lam` of an `(n, d, lam)`-graph is nonnegative. -/
theorem IsNdlGraph.nonneg (h : L.IsNdlGraph n d lam) : 0 ≤ lam := h.2.2.1

/-- Every nontrivial real adjacency eigenvalue (`0 < i`) of an `(n, d, lam)`-graph satisfies
`|L.adjEigenvalues i| ≤ lam`. -/
theorem IsNdlGraph.abs_adjEigenvalues_le (h : L.IsNdlGraph n d lam) {i : Fin (Fintype.card V)}
    (hi : 0 < (i : ℕ)) : |L.adjEigenvalues i| ≤ lam := h.2.2.2 i hi

end Accessors

/-- Zero-sum Rayleigh contraction for a looped `(n, d, lam)`-graph: if `f : V → ℝ` satisfies
`∑ v : V, f v = 0`, then `(L.adjMatrix ℝ *ᵥ f) ⬝ᵥ (L.adjMatrix ℝ *ᵥ f) ≤ lam ^ 2 * (f ⬝ᵥ f)`. -/
theorem IsNdlGraph.dotProduct_adjMatrix_mulVec_self_le [Fintype V] [DecidableEq V]
    {L : LoopedGraph V} {n d : ℕ} {lam : ℝ} (hL : L.IsNdlGraph n d lam)
    {f : V → ℝ} (hf : ∑ v : V, f v = 0) :
    (L.adjMatrix ℝ *ᵥ f) ⬝ᵥ (L.adjMatrix ℝ *ᵥ f) ≤ lam ^ 2 * (f ⬝ᵥ f) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · by_cases hcard1 : Fintype.card V = 1
    · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
      obtain ⟨v₀⟩ := ‹Nonempty V›
      have hf0 : f = 0 := funext fun v ↦ by
        have hsum_eq : ∑ u : V, f u = f v₀ := Finset.sum_eq_single v₀
          (fun u _ hu ↦ absurd (Subsingleton.elim u v₀) hu) (fun h ↦ absurd (Finset.mem_univ v₀) h)
        rw [Subsingleton.elim v v₀, ← hsum_eq, hf]; rfl
      simp [hf0]
    · have hcard : 1 < Fintype.card V := Nat.lt_of_le_of_ne Fintype.card_pos (Ne.symm hcard1)
      let b := L.adjEigenbasis
      let ev : Fin (Fintype.card V) → ℝ := L.adjEigenvalues
      let T := (L.adjMatrix ℝ).toEuclideanLin
      have hT_symm : T.IsSymmetric :=
        Matrix.isSymmetric_toEuclideanLin_iff.mpr L.isHermitian_adjMatrix_real
      let fE : EuclideanSpace ℝ V := WithLp.toLp 2 f
      let AfE : EuclideanSpace ℝ V := T fE
      have hnorm_eq : ∀ g : V → ℝ, ‖WithLp.toLp 2 g‖ ^ 2 = g ⬝ᵥ g := fun g ↦ by
        rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
      have hnorm_f : f ⬝ᵥ f = ∑ i : Fin (Fintype.card V), (inner ℝ (b i) fE) ^ 2 := by
        rw [← hnorm_eq f, ← b.sum_sq_norm_inner_right fE]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [sq_abs]
      have hnorm_Af : (L.adjMatrix ℝ *ᵥ f) ⬝ᵥ (L.adjMatrix ℝ *ᵥ f) =
          ∑ i : Fin (Fintype.card V), (ev i) ^ 2 * (inner ℝ (b i) fE) ^ 2 := by
        rw [← hnorm_eq (L.adjMatrix ℝ *ᵥ f)]
        change ‖AfE‖ ^ 2 = _
        rw [← b.sum_sq_norm_inner_right AfE]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hinn : inner ℝ (b i) AfE = ev i * inner ℝ (b i) fE := by
          change inner ℝ (b i) (T fE) = ev i * inner ℝ (b i) fE
          rw [← hT_symm (b i) fE, L.toEuclideanLin_adjEigenbasis i, inner_smul_left]
          simp [ev, b]
        rw [hinn, Real.norm_eq_abs, sq_abs, mul_pow]
      rw [hnorm_Af, hnorm_f, Finset.mul_sum]
      let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
      let i₁ : Fin (Fintype.card V) := ⟨1, hcard⟩
      by_cases hev1 : ev i₁ = (d : ℝ)
      · have hd_le : (d : ℝ) ≤ lam := by
          have h1 := hL.abs_adjEigenvalues_le (i := i₁) (by simp [i₁])
          change |ev i₁| ≤ lam at h1
          rwa [hev1, abs_of_nonneg (Nat.cast_nonneg d)] at h1
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have habs : |ev i| ≤ lam := by
          by_cases hi0 : (i : ℕ) = 0
          · rw [show i = i₀ from Fin.ext hi0]
            change |L.adjEigenvalues i₀| ≤ lam
            rwa [hL.isRegularOfDegree.adjEigenvalues_zero_eq, abs_of_nonneg (Nat.cast_nonneg d)]
          · exact hL.abs_adjEigenvalues_le (Nat.pos_of_ne_zero hi0)
        exact mul_le_mul_of_nonneg_right
          (by rw [← sq_abs (ev i)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2) (sq_nonneg _)
      · have hev0 : ev i₀ = (d : ℝ) := hL.isRegularOfDegree.adjEigenvalues_zero_eq
        have hev1_lt : ev i₁ < (d : ℝ) :=
          lt_of_le_of_ne (hev0 ▸ L.adjEigenvalues_antitone (Fin.zero_le i₁)) hev1
        have hne_d : ∀ i : Fin (Fintype.card V), i ≠ i₀ → ev i ≠ (d : ℝ) := fun i hi0 ↦
          ((L.adjEigenvalues_antitone (Fin.le_def.mpr (Nat.succ_le_of_lt
            (Nat.pos_of_ne_zero fun h0 ↦ hi0 (Fin.ext h0))))).trans_lt hev1_lt).ne
        let ones : V → ℝ := Function.const V 1
        let onesE : EuclideanSpace ℝ V := WithLp.toLp 2 ones
        have hT_ones : T onesE = (d : ℝ) • onesE := by
          apply WithLp.ofLp_injective 2
          ext v
          simp [T, Matrix.toLpLin_apply, onesE, ones, Matrix.mulVec, dotProduct,
            hL.isRegularOfDegree.sum_adjMatrix_row ℝ]
        have hones_orth : ∀ i : Fin (Fintype.card V), i ≠ i₀ → inner ℝ (b i) onesE = 0 := by
          intro i hi0
          have h1 : ev i * inner ℝ (b i) onesE = (d : ℝ) * inner ℝ (b i) onesE := by
            calc ev i * inner ℝ (b i) onesE
                = inner ℝ (ev i • b i) onesE := by rw [inner_smul_left]; simp
              _ = inner ℝ (T (b i)) onesE := by rw [L.toEuclideanLin_adjEigenbasis i]
              _ = inner ℝ (b i) (T onesE) := hT_symm (b i) onesE
              _ = (d : ℝ) * inner ℝ (b i) onesE := by rw [hT_ones, inner_smul_right]
          have hmul : (ev i - (d : ℝ)) * inner ℝ (b i) onesE = 0 := by linarith
          exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (hne_d i hi0))
        have hones_repr : onesE = inner ℝ (b i₀) onesE • b i₀ := by
          conv_lhs => rw [← b.sum_repr' onesE]
          rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [hones_orth i hi, zero_smul])
            (fun h ↦ absurd (Finset.mem_univ i₀) h)]
        have hones_inn_ne : inner ℝ (b i₀) onesE ≠ 0 := fun h0 ↦ by
          have hzero : onesE = 0 := by rw [hones_repr, h0, zero_smul]
          obtain ⟨v₀⟩ := ‹Nonempty V›
          have hv0 := congrArg (fun x : EuclideanSpace ℝ V ↦ x.ofLp v₀) hzero
          simp [onesE, ones] at hv0
        have hbf0 : inner ℝ (b i₀) fE = 0 := by
          have h0 : inner ℝ onesE fE = 0 := by
            simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, onesE,
              ones, Function.const_apply, mul_one, fE] using hf
          have h1 : inner ℝ onesE fE = inner ℝ (b i₀) onesE * inner ℝ (b i₀) fE := by
            conv_lhs => rw [hones_repr, inner_smul_left]
            simp
          rw [h1] at h0
          exact (mul_eq_zero.mp h0).resolve_left hones_inn_ne
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hi0 : i = i₀
        · subst hi0; simp [hbf0]
        · have hi_pos : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hi0 (Fin.ext h0)
          have hsq : ev i ^ 2 ≤ lam ^ 2 := by
            rw [← sq_abs (ev i)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hL.abs_adjEigenvalues_le hi_pos) 2
          exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- The number `e(C₁, C₂)` of ordered pairs `(x₁, x₂) ∈ C₁ ×ˢ C₂` such that `L.Adj x₁ x₂`. -/
noncomputable def edgeCountBetween (L : LoopedGraph V) (C₁ C₂ : Finset V) : ℕ := by
  classical exact ((C₁ ×ˢ C₂).filter fun p ↦ L.Adj p.1 p.2).card

/-- Definitional expansion of `LoopedGraph.edgeCountBetween` for a decidable adjacency relation.
-/
theorem edgeCountBetween_def (L : LoopedGraph V) (C₁ C₂ : Finset V) [DecidableRel L.Adj] :
    L.edgeCountBetween C₁ C₂ = ((C₁ ×ˢ C₂).filter fun p ↦ L.Adj p.1 p.2).card := by
  classical
  rw [edgeCountBetween]
  congr 1
  ext ⟨x₁, x₂⟩
  simp

/-- Symmetry of `LoopedGraph.edgeCountBetween`: `e(C₁, C₂) = e(C₂, C₁)`. -/
theorem edgeCountBetween_comm (L : LoopedGraph V) (C₁ C₂ : Finset V) :
    L.edgeCountBetween C₁ C₂ = L.edgeCountBetween C₂ C₁ := by
  classical
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · rintro ⟨x₁, x₂⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, L.adj_symm hp.2⟩
  · rintro ⟨a₁, a₂⟩ _ ⟨b₁, b₂⟩ _ h
    exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  · rintro ⟨x₂, x₁⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨(x₁, x₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1.2, hp.1.1⟩,
      L.adj_symm hp.2⟩, rfl⟩

/-- `L.edgeCountBetween C₁ C₂` equals the sum of `(L.neighborFinsetIn C₁ v).card` over `v ∈ C₂`.
-/
theorem edgeCountBetween_eq_sum_neighborFinsetIn (L : LoopedGraph V) (C₁ C₂ : Finset V) :
    L.edgeCountBetween C₁ C₂ = ∑ v ∈ C₂, (L.neighborFinsetIn C₁ v).card := by
  classical
  rw [edgeCountBetween_def, Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [neighborFinsetIn_def, Finset.card_filter]

/-- `L.edgeCountBetween C₁ C₂ = 0` if and only if no vertex of `C₁` is adjacent to any vertex of
`C₂`. -/
theorem edgeCountBetween_eq_zero_iff (L : LoopedGraph V) (C₁ C₂ : Finset V) :
    L.edgeCountBetween C₁ C₂ = 0 ↔ ∀ x₁ ∈ C₁, ∀ x₂ ∈ C₂, ¬ L.Adj x₁ x₂ := by
  classical
  rw [edgeCountBetween_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Prod.forall]
  simp only [Finset.mem_product, and_imp]
  exact ⟨fun h x₁ hx₁ x₂ hx₂ ↦ h x₁ x₂ hx₁ hx₂, fun h x₁ x₂ hx₁ hx₂ ↦ h x₁ hx₁ x₂ hx₂⟩

/-- Neighborhood variance bound for a looped `(n, d, lam)`-graph: for `0 < n` and `C₁ : Finset V`,
letting `c = C₁.card / n`,
`∑ v : V, (|N_{C₁}(v)| - c * d) ^ 2 ≤ lam ^ 2 * (c * n * (1 - c))`. -/
theorem IsNdlGraph.sum_sq_neighborFinsetIn_sub_le [Fintype V] [DecidableEq V]
    {L : LoopedGraph V} {n d : ℕ} {lam : ℝ} (hL : L.IsNdlGraph n d lam) (hn : 0 < n)
    (C₁ : Finset V) :
    ∑ v : V, (((L.neighborFinsetIn C₁ v).card : ℝ) - ((C₁.card : ℝ) / (n : ℝ)) * (d : ℝ)) ^ 2 ≤
      lam ^ 2 * (((C₁.card : ℝ) / (n : ℝ)) * (n : ℝ) * (1 - (C₁.card : ℝ) / (n : ℝ))) := by
  classical
  let c : ℝ := (C₁.card : ℝ) / (n : ℝ)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hcardV : (Fintype.card V : ℝ) = (n : ℝ) := by exact_mod_cast hL.card_eq
  let f : V → ℝ := fun v ↦ (if v ∈ C₁ then (1 : ℝ) else 0) - c
  have hsum_ind : ∑ v : V, (if v ∈ C₁ then (1 : ℝ) else 0) = (C₁.card : ℝ) := by
    simp [Finset.sum_ite_mem]
  have hf_sum : ∑ v : V, f v = 0 := by
    simp only [f, Finset.sum_sub_distrib, hsum_ind, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcardV]
    dsimp only [c]; field_simp [hn_ne]; ring
  have hf_dot : f ⬝ᵥ f = c * (n : ℝ) * (1 - c) := by
    have hpt : ∀ v : V, f v * f v =
        (if v ∈ C₁ then (1 : ℝ) else 0) - 2 * c * (if v ∈ C₁ then (1 : ℝ) else 0) + c ^ 2 :=
      fun v ↦ by dsimp only [f]; split_ifs <;> ring
    simp only [dotProduct, hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsum_ind, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardV]
    dsimp only [c]; field_simp [hn_ne]; ring
  have hAf : ∀ v : V, (L.adjMatrix ℝ *ᵥ f) v =
      ((L.neighborFinsetIn C₁ v).card : ℝ) - c * (d : ℝ) := fun v ↦ by
    have hmul : (L.adjMatrix ℝ *ᵥ f) v =
        (∑ u : V, L.adjMatrix ℝ v u * if u ∈ C₁ then (1 : ℝ) else 0) -
          c * ∑ u : V, L.adjMatrix ℝ v u := by
      simp only [Matrix.mulVec, dotProduct, f, mul_sub, Finset.sum_sub_distrib]
      congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
    have hN : ∑ u : V, L.adjMatrix ℝ v u * (if u ∈ C₁ then (1 : ℝ) else 0) =
        ((L.neighborFinsetIn C₁ v).card : ℝ) := by
      have hite : ∀ u : V, L.adjMatrix ℝ v u * (if u ∈ C₁ then (1 : ℝ) else 0) =
          if u ∈ C₁ then (if L.Adj u v then (1 : ℝ) else 0) else 0 := fun u ↦ by
        by_cases hu : u ∈ C₁
        · by_cases hadj : L.Adj u v
          · simp [hu, hadj, L.adj_symm hadj]
          · have hadj' : ¬ L.Adj v u := fun hvu ↦ hadj (L.adj_symm hvu)
            simp [hu, hadj, hadj']
        · simp [hu]
      simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter, neighborFinsetIn_def,
        Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp
    rw [hmul, hN, hL.isRegularOfDegree.sum_adjMatrix_row ℝ v]
  have hAf_dot : (L.adjMatrix ℝ *ᵥ f) ⬝ᵥ (L.adjMatrix ℝ *ᵥ f) =
      ∑ v : V, (((L.neighborFinsetIn C₁ v).card : ℝ) - c * (d : ℝ)) ^ 2 := by
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [hAf v, sq]
  have hbound := hL.dotProduct_adjMatrix_mulVec_self_le hf_sum
  rwa [hAf_dot, hf_dot] at hbound

/-- **Expander Mixing Lemma for looped `(n, d, lam)`-graphs**: for any vertex subsets
`C₁ C₂ : Finset V`,
`|(L.edgeCountBetween C₁ C₂ : ℝ) - (d / n) * C₁.card * C₂.card| ≤ lam * √(C₁.card * C₂.card)`.
-/
theorem IsNdlGraph.abs_edgeCountBetween_sub_le [Fintype V] [DecidableEq V]
    {L : LoopedGraph V} {n d : ℕ} {lam : ℝ} (hL : L.IsNdlGraph n d lam) (C₁ C₂ : Finset V) :
    |(L.edgeCountBetween C₁ C₂ : ℝ) - ((d : ℝ) / (n : ℝ)) * (C₁.card : ℝ) * (C₂.card : ℝ)| ≤
      lam * Real.sqrt ((C₁.card : ℝ) * (C₂.card : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hEmpty : IsEmpty V := Fintype.card_eq_zero_iff.mp hL.card_eq
    rw [Finset.eq_empty_of_isEmpty C₁, Finset.eq_empty_of_isEmpty C₂]
    simp [edgeCountBetween_eq_sum_neighborFinsetIn]
  · let c : ℝ := (C₁.card : ℝ) / (n : ℝ)
    have hdiff_eq : (L.edgeCountBetween C₁ C₂ : ℝ) -
        ((d : ℝ) / (n : ℝ)) * (C₁.card : ℝ) * (C₂.card : ℝ) =
        ∑ v ∈ C₂, (((L.neighborFinsetIn C₁ v).card : ℝ) - c * (d : ℝ)) := by
      rw [L.edgeCountBetween_eq_sum_neighborFinsetIn, Nat.cast_sum, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul]
      dsimp only [c]; ring
    have htri : |(L.edgeCountBetween C₁ C₂ : ℝ) -
        ((d : ℝ) / (n : ℝ)) * (C₁.card : ℝ) * (C₂.card : ℝ)| ≤
        ∑ v ∈ C₂, |((L.neighborFinsetIn C₁ v).card : ℝ) - c * (d : ℝ)| :=
      hdiff_eq ▸ Finset.abs_sum_le_sum_abs _ C₂
    have hcs_sq : (∑ v ∈ C₂, |((L.neighborFinsetIn C₁ v).card : ℝ) - c * (d : ℝ)|) ^ 2 ≤
        (C₂.card : ℝ) * ∑ v ∈ C₂, (((L.neighborFinsetIn C₁ v).card : ℝ) - c * (d : ℝ)) ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq C₂ (fun _ ↦ (1 : ℝ))
        (fun v ↦ |((L.neighborFinsetIn C₁ v).card : ℝ) - c * (d : ℝ)|)
      simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] using hcs
    have hsum_sub : ∑ v ∈ C₂, (((L.neighborFinsetIn C₁ v).card : ℝ) - c * (d : ℝ)) ^ 2 ≤
        ∑ v : V, (((L.neighborFinsetIn C₁ v).card : ℝ) - c * (d : ℝ)) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    have hc_nonneg : 0 ≤ c := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hcn_eq : c * (n : ℝ) = (C₁.card : ℝ) := by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      dsimp only [c]; field_simp [hn_ne]
    have hcn_le : c * (n : ℝ) * (1 - c) ≤ (C₁.card : ℝ) := by
      rw [hcn_eq]; nlinarith [Nat.cast_nonneg (α := ℝ) C₁.card]
    have hsq_bound :
        (∑ v ∈ C₂, |((L.neighborFinsetIn C₁ v).card : ℝ) - c * (d : ℝ)|) ^ 2 ≤
          (lam * Real.sqrt ((C₁.card : ℝ) * (C₂.card : ℝ))) ^ 2 := by
      calc (∑ v ∈ C₂, |((L.neighborFinsetIn C₁ v).card : ℝ) - c * (d : ℝ)|) ^ 2
          ≤ (C₂.card : ℝ) * ∑ v ∈ C₂, (((L.neighborFinsetIn C₁ v).card : ℝ) - c * (d : ℝ)) ^ 2 :=
            hcs_sq
        _ ≤ (C₂.card : ℝ) * ∑ v : V, (((L.neighborFinsetIn C₁ v).card : ℝ) - c * (d : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsum_sub (Nat.cast_nonneg _)
        _ ≤ (C₂.card : ℝ) * (lam ^ 2 * (c * (n : ℝ) * (1 - c))) :=
            mul_le_mul_of_nonneg_left (hL.sum_sq_neighborFinsetIn_sub_le hn C₁) (Nat.cast_nonneg _)
        _ ≤ (C₂.card : ℝ) * (lam ^ 2 * (C₁.card : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcn_le (sq_nonneg lam))
              (Nat.cast_nonneg _)
        _ = (lam * Real.sqrt ((C₁.card : ℝ) * (C₂.card : ℝ))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]; ring
    exact htri.trans (le_of_sq_le_sq (by simpa only [sq] using hsq_bound)
      (mul_nonneg hL.nonneg (Real.sqrt_nonneg _)))

end NdlAndExpanderMixing

/-! ### 3. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

variable {V : Type*}

private lemma adjEigenvalues_eq_neg_of_mulVec_eq_sum_sub [Fintype V] [DecidableEq V]
    {L : LoopedGraph V} {d : ℕ} (hreg : L.IsRegularOfDegree d) (a : ℝ) (hda : (d : ℝ) + a ≠ 0)
    (hmul : ∀ (g : V → ℝ) (u : V), (L.adjMatrix ℝ *ᵥ g) u = (∑ w : V, g w) - a * g u)
    {i : Fin (Fintype.card V)} (hi : 0 < (i : ℕ)) :
    L.adjEigenvalues i = -a := by
  have : Nonempty V := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt (lt_of_lt_of_le hi i.isLt.le))
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hi_ne : i ≠ i₀ := fun h ↦ hi.ne' (congrArg Fin.val h)
  let b := L.adjEigenbasis
  have hb_ne_zero : ∀ j : Fin (Fintype.card V), b j ≠ 0 := fun j h0 ↦ by
    have hnorm := b.orthonormal.1 j
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  by_contra hne
  have hshift : L.adjEigenvalues i + a ≠ 0 := fun h ↦ hne (by linarith)
  let s : ℝ := ∑ w : V, (b i).ofLp w
  have hconst : ∀ u : V, (L.adjEigenvalues i + a) * (b i).ofLp u = s := fun u ↦ by
    have hu := congrFun (L.adjMatrix_mulVec_adjEigenbasis i) u
    rw [hmul] at hu
    simp only [Pi.smul_apply, smul_eq_mul] at hu
    dsimp only [s, b]; linarith
  have hs_ne : s ≠ 0 := fun hs0 ↦ hb_ne_zero i <| WithLp.ofLp_injective 2 <| funext fun u ↦ by
    have hu := hconst u
    rw [hs0] at hu
    exact (mul_eq_zero.mp hu).resolve_left hshift
  have horth : inner ℝ (b i₀) (b i) = 0 := b.orthonormal.2 hi_ne.symm
  have hsum0 : ∑ u : V, (b i₀).ofLp u = 0 := by
    have h0 : (L.adjEigenvalues i + a) * inner ℝ (b i₀) (b i) = 0 := by rw [horth, mul_zero]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Finset.mul_sum] at h0
    have hrew : ∑ u : V, (L.adjEigenvalues i + a) * ((b i).ofLp u * (b i₀).ofLp u) =
        s * ∑ u : V, (b i₀).ofLp u := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [← mul_assoc, hconst u]
    rw [hrew] at h0
    exact (mul_eq_zero.mp h0).resolve_left hs_ne
  apply hb_ne_zero i₀
  apply WithLp.ofLp_injective 2
  funext u
  have hu := congrFun (L.adjMatrix_mulVec_adjEigenbasis i₀) u
  rw [hmul, hsum0, hreg.adjEigenvalues_zero_eq] at hu
  simp only [Pi.smul_apply, smul_eq_mul, zero_sub] at hu
  exact (mul_eq_zero.mp (by linarith : ((d : ℝ) + a) * (b i₀).ofLp u = 0)).resolve_left hda

/-- The fully looped complete graph on a finite vertex set `V` is a `(|V|, |V|, 0)`-graph. -/
theorem isNdlGraph_top_withLoops_univ [Fintype V] [DecidableEq V] :
    (withLoops (⊤ : SimpleGraph V) Set.univ).IsNdlGraph (Fintype.card V) (Fintype.card V) 0 := by
  let L := withLoops (⊤ : SimpleGraph V) Set.univ
  have hadj : ∀ u v : V, L.Adj u v := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; simp [L]
    · simp [L, withLoops_adj_of_ne _ _ huv, huv]
  have hreg : L.IsRegularOfDegree (Fintype.card V) := fun v ↦ by
    have hnf : L.neighborFinset v = Finset.univ := by ext w; simp [hadj]
    rw [degree_def, hnf, Finset.card_univ]
  refine ⟨rfl, hreg, le_rfl, fun i hi ↦ ?_⟩
  have hcard_ne : ((Fintype.card V : ℕ) : ℝ) + 0 ≠ 0 := by
    have hpos : 0 < Fintype.card V := Nat.zero_lt_of_lt (lt_of_lt_of_le hi i.isLt.le)
    positivity
  have hmul : ∀ (g : V → ℝ) (u : V), (L.adjMatrix ℝ *ᵥ g) u = (∑ w : V, g w) - 0 * g u :=
    fun g u ↦ by
      simp only [Matrix.mulVec, dotProduct, zero_mul, sub_zero]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [L.adjMatrix_apply_of_adj (hadj u w), one_mul]
  rw [adjEigenvalues_eq_neg_of_mulVec_eq_sum_sub hreg 0 hcard_ne hmul hi, neg_zero, abs_zero]

/-- The loopless complete graph on a finite vertex set `V` is a `(|V|, |V| - 1, 1)`-graph. -/
theorem isNdlGraph_top_toLoopedGraph [Fintype V] [DecidableEq V] :
    (toLoopedGraph (⊤ : SimpleGraph V)).IsNdlGraph (Fintype.card V) (Fintype.card V - 1) 1 := by
  let L := toLoopedGraph (⊤ : SimpleGraph V)
  have hreg : L.IsRegularOfDegree (Fintype.card V - 1) := fun v ↦ by
    have hnf : L.neighborFinset v = Finset.univ.erase v := by ext w; simp [L, ne_comm]
    rw [degree_def, hnf, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  refine ⟨rfl, hreg, zero_le_one, fun i hi ↦ ?_⟩
  have hda : (((Fintype.card V - 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  have hmul : ∀ (g : V → ℝ) (u : V), (L.adjMatrix ℝ *ᵥ g) u = (∑ w : V, g w) - 1 * g u :=
    fun g u ↦ by
      have hsum : ∑ w : V, L.adjMatrix ℝ u w * g w = ∑ w ∈ Finset.univ.erase u, g w := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
          L.adjMatrix_apply_of_not_adj (by simp [L]), zero_mul, zero_add]
        exact Finset.sum_congr rfl fun w hw ↦ by
          rw [L.adjMatrix_apply_of_adj (by simp [L, (Finset.mem_erase.mp hw).1.symm]), one_mul]
      rw [Matrix.mulVec, dotProduct, hsum, one_mul, eq_sub_iff_add_eq, add_comm]
      exact Finset.add_sum_erase Finset.univ g (Finset.mem_univ u)
  rw [adjEigenvalues_eq_neg_of_mulVec_eq_sum_sub hreg 1 hda hmul hi, abs_neg, abs_one]

/-- Non-vacuity witness: there exists a nontrivial `(3, 2, 1)`-graph on `Fin 3` (with
`0 < lam < d < n`). -/
theorem exists_nontrivial_isNdlGraph : ∃ L : LoopedGraph (Fin 3), L.IsNdlGraph 3 2 1 :=
  ⟨toLoopedGraph (⊤ : SimpleGraph (Fin 3)),
    by simpa using isNdlGraph_top_toLoopedGraph (V := Fin 3)⟩

/-- The fully looped edgeless graph on a finite vertex set `V` is a `(|V|, 1, 1)`-graph. -/
theorem isNdlGraph_bot_withLoops_univ [Fintype V] [DecidableEq V] :
    (withLoops (⊥ : SimpleGraph V) Set.univ).IsNdlGraph (Fintype.card V) 1 1 := by
  let L := withLoops (⊥ : SimpleGraph V) Set.univ
  have hreg : L.IsRegularOfDegree 1 := fun v ↦ by
    have hnf : L.neighborFinset v = {v} := by
      ext w; simp [L, withLoops_adj, eq_comm]
    rw [degree_def, hnf, Finset.card_singleton]
  exact ⟨rfl, hreg, zero_le_one, fun i _ ↦ by simpa using hreg.abs_adjEigenvalues_le i⟩

/-- Sharpness witness: on `Fin 2`, the `1`-regular fully looped edgeless graph is not a
`(2, 1, lam)`-graph for any `lam < 1`. -/
theorem not_isNdlGraph_bot_withLoops_univ_fin_two {lam : ℝ} (hlam : lam < 1) :
    ¬ (withLoops (⊥ : SimpleGraph (Fin 2)) Set.univ).IsNdlGraph 2 1 lam := by
  intro hL
  let L := withLoops (⊥ : SimpleGraph (Fin 2)) Set.univ
  let f : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  have hf_sum : ∑ v : Fin 2, f v = 0 := by simp [f, Fin.sum_univ_two]
  have hrow : ∀ v w : Fin 2, L.adjMatrix ℝ v w = if v = w then 1 else 0 := fun v w ↦ by
    by_cases hvw : v = w
    · subst hvw; simp [L]
    · simp [L, withLoops_adj_of_ne _ _ hvw, hvw]
  have hAf : L.adjMatrix ℝ *ᵥ f = f := by
    ext v
    fin_cases v <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hrow, f]
  have hf_dot : f ⬝ᵥ f = 2 := by
    simp [dotProduct, Fin.sum_univ_two, f]
    norm_num
  have hbound := hL.dotProduct_adjMatrix_mulVec_self_le hf_sum
  rw [hAf, hf_dot] at hbound
  have hnn : 0 ≤ lam := hL.nonneg
  nlinarith

/-- Non-triviality of the spectral gap condition: there exists a `1`-regular looped graph on
`Fin 2` that fails `IsNdlGraph 2 1 0`. -/
theorem exists_regular_not_isNdlGraph :
    ∃ L : LoopedGraph (Fin 2), L.IsRegularOfDegree 1 ∧ ¬ L.IsNdlGraph 2 1 0 :=
  ⟨withLoops (⊥ : SimpleGraph (Fin 2)) Set.univ,
    (isNdlGraph_bot_withLoops_univ (V := Fin 2)).isRegularOfDegree,
    not_isNdlGraph_bot_withLoops_univ_fin_two zero_lt_one⟩

end Witnesses

end LoopedGraph

end PaperLib.SimpleGraph
