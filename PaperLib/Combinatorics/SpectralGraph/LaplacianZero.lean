module

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Basic.Complex.Basic

import PaperLib.Combinatorics.SimpleGraph.DistancePower
import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Graph Laplacian Zero Dynamics, Shortest-Path Relative Degree, and Neighborhood Domination

This module develops four interrelated themes in spectral and combinatorial graph theory, building
directly on `PaperLib.Combinatorics.Digraph.WeightedLaplacian`,
`Mathlib.Combinatorics.SimpleGraph.LapMatrix`, `Mathlib.Combinatorics.SimpleGraph.Metric`, and
`PaperLib.Combinatorics.SimpleGraph.DistancePower`:

1. **Simple-graph and weighted-digraph Laplacian bridge**: identifies the adjacency matrix
   `G.adjMatrix R` of a simple graph as a nonnegative weight matrix whose weighted out-degree is
   `G.degree`, whose out-Laplacian `Matrix.outLaplacian` equals `G.lapMatrix R`, and whose strong
   connectivity coincides with `G.Preconnected`, together with displacement-form consensus
   identities for `-A.outLaplacian` and `-G.lapMatrix R`.
2. **Absence of nonnegative real Laplacian invariant zeros**: via a discrete minimum principle
   along directed support paths, proves that for any strongly connected nonnegative weight matrix
   `A : Matrix V V ℝ`, scalar `μ ≥ 0`, and actuator/sensor vertices `v_a, v_m : V`, any solution
   to `(μ • 1 + A.outLaplacian) *ᵥ x = g • Pi.single v_a 1` with `x v_m = 0` must satisfy `x = 0`
   (and `g = 0`). Extends this to complex shifts `μ` with `0 ≤ μ.re` and real state vectors, and
   specializes to connected simple graphs `G.lapMatrix`.
3. **Shortest-path characterization of Laplacian powers**: proves over any ring `R` that
   `((-G.lapMatrix R) ^ k) v u = 0` whenever `k < G.edist u v`, and that at exact distance
   `k = G.edist u v`, `((-G.lapMatrix R) ^ k) v u = ((G.adjMatrix R) ^ k) v u` counts the
   shortest walks between `v` and `u`. Deduces strict positivity over strictly ordered rings,
   nonvanishing over characteristic-zero rings (including `ℝ` and `ℂ`), and the path-length bound
   `G.dist u v + 1 ≤ Fintype.card V`.
4. **Closed-neighborhood domination and adjacency-matrix characterization**: introduces
   `SimpleGraph.NeighborDominates G v_m v_τ` ($N_G(v_\tau) \subseteq N_G[v_m]$), proves it is a
   preorder invariant under graph isomorphism, establishes equivalence with universal shortest-path
   domination (`∀ v_a ≠ v_τ, G.dist v_a v_m ≤ G.dist v_a v_τ` on connected graphs, and the
   unconditional `edist` version), and proves the algebraic adjacency characterization
   `e_{v_τ}ᵀ A (I + A) e_{v_m} = e_{v_τ}ᵀ A² e_{v_τ}` over any characteristic-zero semiring,
   accompanied by explicit `Fin 3` and `Fin 2` non-vacuity and sharpness witnesses.

## Main declarations

- **Weighted-digraph bridge**: `SimpleGraph.isNonnegWeightMatrix_adjMatrix`,
  `SimpleGraph.outWeight_adjMatrix`, `SimpleGraph.outLaplacian_adjMatrix`,
  `SimpleGraph.supportDigraph_adjMatrix_adj`, `SimpleGraph.isStronglyConnected_adjMatrix_iff`,
  `SimpleGraph.map_lapMatrix`, `Matrix.neg_outLaplacian_mulVec_apply`,
  `SimpleGraph.neg_lapMatrix_mulVec_apply`.
- **Laplacian invariant-zero exclusion**:
  `Matrix.eq_zero_of_outLaplacian_zeroDynamics_of_nonneg`,
  `Matrix.gain_eq_zero_of_outLaplacian_zeroDynamics_of_nonneg`,
  `Matrix.eq_zero_of_outLaplacian_complex_zeroDynamics_real_state_of_nonneg_re`,
  `SimpleGraph.Connected.eq_zero_of_lapMatrix_zeroDynamics_of_nonneg`,
  `SimpleGraph.Connected.eq_zero_of_lapMatrix_complex_zeroDynamics_real_state_of_nonneg_re`.
- **Shortest-path Laplacian powers**:
  `SimpleGraph.neg_lapMatrix_pow_apply_eq_zero_of_lt_edist`,
  `SimpleGraph.lapMatrix_pow_apply_eq_zero_of_lt_edist`,
  `SimpleGraph.neg_lapMatrix_pow_apply_eq_adjMatrix_pow_of_edist_eq`,
  `SimpleGraph.Reachable.neg_lapMatrix_pow_dist_eq_adjMatrix_pow`,
  `SimpleGraph.Reachable.lapMatrix_pow_dist_eq`,
  `SimpleGraph.Reachable.neg_lapMatrix_pow_dist_pos`,
  `SimpleGraph.Reachable.neg_lapMatrix_pow_dist_ne_zero`,
  `SimpleGraph.Reachable.lapMatrix_pow_dist_ne_zero`,
  `SimpleGraph.Reachable.dist_add_one_le_card`.
- **Closed-neighborhood domination**: `SimpleGraph.NeighborDominates`,
  `SimpleGraph.neighborDominates_def`, `SimpleGraph.neighborDominates_iff`,
  `SimpleGraph.neighborDominates_iff_neighborFinset_subset`,
  `SimpleGraph.instDecidableNeighborDominates`, `SimpleGraph.neighborDominates_self`,
  `SimpleGraph.NeighborDominates.trans`, `SimpleGraph.Iso.neighborDominates_iff`,
  `SimpleGraph.neighborDominates_iff_forall_edist_le`,
  `SimpleGraph.Connected.neighborDominates_iff_forall_dist_le`,
  `SimpleGraph.adjMatrix_sq_diag`, `SimpleGraph.adjMatrix_mul_one_add_apply`,
  `SimpleGraph.neighborDominates_iff_adjMatrix_mul_one_add_apply`,
  `SimpleGraph.neighborDominates_iff_adjMatrix_mul_one_add`.
- **Witnesses**: `SimpleGraph.neighborDominates_pathGraph_three_one_zero`,
  `SimpleGraph.neighborDominates_pathGraph_three_two_zero`,
  `SimpleGraph.not_neighborDominates_pathGraph_three_zero_one`,
  `SimpleGraph.neg_lapMatrix_pow_pathGraph_three_witness`,
  `SimpleGraph.zeroDynamics_pathGraph_three_neg_shift_witness`,
  `SimpleGraph.zeroDynamics_bot_fin_two_witness`.

## References

* Anh Tung Nguyen, André M. H. Teixeira, Alexander Medvedev, *A Single-Adversary-Single-Detector
  Zero-Sum Game in Networked Control Systems*, arXiv:2205.14001 (2022) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open scoped Matrix

/-! ### 1. Bridge Between `SimpleGraph.lapMatrix` and `Matrix.outLaplacian` -/

namespace Matrix

section Displacement

variable {V R : Type*} [Fintype V] [DecidableEq V] [NonUnitalNonAssocRing R]

/-- Displacement consensus form of the negated out-Laplacian action:
`-(A.outLaplacian *ᵥ x) i = ∑ j, A i j * (x j - x i)`. -/
theorem neg_outLaplacian_mulVec_apply (A : Matrix V V R) (x : V → R) (i : V) :
    -(A.outLaplacian *ᵥ x) i = ∑ j, A i j * (x j - x i) := by
  rw [outLaplacian_mulVec_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_neg, neg_sub]

end Displacement

end Matrix

namespace SimpleGraph

section Bridge

variable {V R : Type*}

/-- The adjacency matrix `G.adjMatrix R` is a nonnegative weight matrix over any preorder with
`0 ≤ 1`. -/
theorem isNonnegWeightMatrix_adjMatrix [Zero R] [One R] [Preorder R] [ZeroLEOneClass R]
    (G : SimpleGraph V) [DecidableRel G.Adj] : (G.adjMatrix R).IsNonnegWeightMatrix := by
  intro i j
  simp only [adjMatrix_apply]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

/-- The support digraph of `G.adjMatrix R` has the same adjacency relation as `G`. -/
theorem supportDigraph_adjMatrix_adj [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    (G.adjMatrix R).supportDigraph.Adj i j ↔ G.Adj i j := by
  simp only [Matrix.supportDigraph_adj, adjMatrix_apply]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Strong connectivity of `G.adjMatrix R` is equivalent to preconnectedness of `G`. -/
theorem isStronglyConnected_adjMatrix_iff [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix R).IsStronglyConnected ↔ G.Preconnected := by
  rw [Matrix.isStronglyConnected_iff, Preconnected]
  have hadj : (G.adjMatrix R).supportDigraph.Adj = G.Adj := by
    ext i j
    exact G.supportDigraph_adjMatrix_adj i j
  simp_rw [hadj, reachable_iff_reflTransGen]

/-- The weighted out-degree of vertex `v` in `G.adjMatrix R` equals its graph degree
`G.degree v`. -/
@[simp]
theorem outWeight_adjMatrix [Fintype V] [AddCommMonoidWithOne R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.adjMatrix R).outWeight v = (G.degree v : R) := by
  rw [Matrix.outWeight_def, G.degree_eq_sum_if_adj]
  rfl

/-- The out-Laplacian of `G.adjMatrix R` equals the graph Laplacian `G.lapMatrix R`. -/
@[simp]
theorem outLaplacian_adjMatrix [Fintype V] [DecidableEq V] [AddCommGroupWithOne R]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix R).outLaplacian = G.lapMatrix R := by
  rw [Matrix.outLaplacian_def, lapMatrix, degMatrix]
  congr 1
  ext i j
  simp [Matrix.diagonal_apply, outWeight_adjMatrix]

/-- Applying a ring homomorphism entrywise to `G.lapMatrix R` yields `G.lapMatrix S`. -/
@[simp]
theorem map_lapMatrix {S : Type*} [Fintype V] [DecidableEq V] [NonAssocRing R] [NonAssocRing S]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : R →+* S) :
    (G.lapMatrix R).map f = G.lapMatrix S := by
  ext i j
  simp only [Matrix.map_apply, lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply,
    adjMatrix_apply, map_sub]
  congr 1
  · split_ifs <;> simp
  · split_ifs <;> simp

/-- Displacement consensus form of the negated graph Laplacian action:
`-(G.lapMatrix R *ᵥ x) i = ∑ j ∈ G.neighborFinset i, (x j - x i)`. -/
theorem neg_lapMatrix_mulVec_apply [Fintype V] [DecidableEq V] [NonAssocRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → R) (i : V) :
    -(G.lapMatrix R *ᵥ x) i = ∑ j ∈ G.neighborFinset i, (x j - x i) := by
  rw [lapMatrix_mulVec_apply', ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ neg_sub _ _

end Bridge

end SimpleGraph

/-! ### 2. Absence of Nonnegative Real Laplacian Invariant Zeros -/

namespace Matrix

section ZeroDynamics

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Row-wise expansion of `(μ • 1 + A.outLaplacian) *ᵥ x` at index `i`. -/
private lemma shift_outLaplacian_mulVec_apply (A : Matrix V V ℝ) (μ : ℝ) (x : V → ℝ) (i : V) :
    ((μ • (1 : Matrix V V ℝ) + A.outLaplacian) *ᵥ x) i =
      μ * x i + ∑ j, A i j * (x i - x j) := by
  rw [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    outLaplacian_mulVec_apply]

/-- Minimum-principle impossibility when the input gain `g` is strictly positive. -/
private lemma false_of_outLaplacian_zeroDynamics_pos_gain {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (hConn : A.IsStronglyConnected)
    {μ g : ℝ} (hμ : 0 ≤ μ) (hg : 0 < g) {x : V → ℝ} {v_a v_m : V}
    (h_eq : (μ • (1 : Matrix V V ℝ) + A.outLaplacian) *ᵥ x = g • Pi.single v_a (1 : ℝ))
    (hx_m : x v_m = 0) : False := by
  obtain ⟨i₀, -, hi₀_min⟩ := Finset.exists_min_image Finset.univ x ⟨v_m, Finset.mem_univ v_m⟩
  set m : ℝ := x i₀
  have hm_le : ∀ j : V, m ≤ x j := fun j ↦ hi₀_min j (Finset.mem_univ j)
  have hm_nonpos : m ≤ 0 := hx_m ▸ hm_le v_m
  have hstep : ∀ i : V, x i = m → i ≠ v_a ∧ ∀ j : V, A.supportDigraph.Adj i j → x j = m := by
    intro i hi
    have hrow := congrFun h_eq i
    rw [shift_outLaplacian_mulVec_apply, hi, Pi.smul_apply, smul_eq_mul] at hrow
    have hμm : μ * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ hm_nonpos
    have hterm_nonpos : ∀ j ∈ Finset.univ, A i j * (m - x j) ≤ 0 := fun j _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hA i j) (sub_nonpos.mpr (hm_le j))
    have hsum_nonpos : ∑ j, A i j * (m - x j) ≤ 0 := Finset.sum_nonpos hterm_nonpos
    have hrhs_nonneg : 0 ≤ g * (Pi.single v_a (1 : ℝ) : V → ℝ) i := by
      by_cases hia : i = v_a
      · subst hia; simp [hg.le]
      · simp [Pi.single_eq_of_ne hia]
    have hrhs_zero : g * (Pi.single v_a (1 : ℝ) : V → ℝ) i = 0 := by linarith
    have hsum_zero : ∑ j, A i j * (m - x j) = 0 := by linarith
    refine ⟨?_, ?_⟩
    · intro hia
      subst hia
      rw [Pi.single_eq_same, mul_one] at hrhs_zero
      exact hg.ne' hrhs_zero
    · intro j hij
      have hterm_zero : A i j * (m - x j) = 0 := by
        have hpos_sum : ∑ k ∈ Finset.univ, -(A i k * (m - x k)) = 0 := by
          rw [Finset.sum_neg_distrib, hsum_zero, neg_zero]
        have hneg_zero :=
          (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦ neg_nonneg.mpr (hterm_nonpos k hk)).mp
            hpos_sum j (Finset.mem_univ j)
        linarith
      have hdiff : m - x j = 0 := (mul_eq_zero.mp hterm_zero).resolve_left hij.ne'
      linarith
  have hreach : x v_a = m := by
    have hprop : ∀ j : V, Relation.ReflTransGen A.supportDigraph.Adj i₀ j → x j = m := by
      intro j hj
      induction hj with
      | refl => rfl
      | tail _ hab ih => exact (hstep _ ih).2 _ hab
    exact hprop v_a (hConn i₀ v_a)
  exact (hstep v_a hreach).1 rfl

/-- Minimum-principle nonnegativity for homogeneous shifted out-Laplacian equations with `0 < μ`. -/
private lemma nonneg_of_outLaplacian_homog_pos_shift {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) {μ : ℝ} (hμ : 0 < μ) {x : V → ℝ} {v_m : V}
    (h_eq : (μ • (1 : Matrix V V ℝ) + A.outLaplacian) *ᵥ x = 0) (hx_m : x v_m = 0) :
    ∀ i : V, 0 ≤ x i := by
  obtain ⟨i₀, -, hi₀_min⟩ := Finset.exists_min_image Finset.univ x ⟨v_m, Finset.mem_univ v_m⟩
  have hle : ∀ j : V, x i₀ ≤ x j := fun j ↦ hi₀_min j (Finset.mem_univ j)
  have hnonpos : x i₀ ≤ 0 := hx_m ▸ hle v_m
  have hrow := congrFun h_eq i₀
  rw [shift_outLaplacian_mulVec_apply, Pi.zero_apply] at hrow
  have hμx : μ * x i₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ.le hnonpos
  have hsum : ∑ j, A i₀ j * (x i₀ - x j) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hA i₀ j) (sub_nonpos.mpr (hle j))
  have hμx_zero : μ * x i₀ = 0 := by linarith
  have hx₀ : x i₀ = 0 := (mul_eq_zero.mp hμx_zero).resolve_left hμ.ne'
  intro i
  linarith [hle i]

/-- **Absence of nonnegative real out-Laplacian invariant zeros**: for any strongly connected
nonnegative weight matrix `A : Matrix V V ℝ`, nonnegative shift `0 ≤ μ`, and vertices `v_a, v_m`,
any solution `(x, g)` to `(μ • 1 + A.outLaplacian) *ᵥ x = g • Pi.single v_a 1` with `x v_m = 0`
must have `x = 0`. -/
theorem eq_zero_of_outLaplacian_zeroDynamics_of_nonneg {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (hConn : A.IsStronglyConnected)
    {μ g : ℝ} (hμ : 0 ≤ μ) {x : V → ℝ} {v_a v_m : V}
    (h_eq : (μ • (1 : Matrix V V ℝ) + A.outLaplacian) *ᵥ x = g • Pi.single v_a (1 : ℝ))
    (hx_m : x v_m = 0) : x = 0 := by
  rcases lt_trichotomy g 0 with hg_neg | rfl | hg_pos
  · have hneg_eq :
        (μ • (1 : Matrix V V ℝ) + A.outLaplacian) *ᵥ (-x) = (-g) • Pi.single v_a (1 : ℝ) := by
      rw [mulVec_neg, h_eq, neg_smul]
    exact False.elim (false_of_outLaplacian_zeroDynamics_pos_gain hA hConn hμ (neg_pos.mpr hg_neg)
      (v_m := v_m) hneg_eq (by simp [hx_m]))
  · rw [zero_smul] at h_eq
    rcases eq_or_lt_of_le hμ with rfl | hμ_pos
    · rw [zero_smul, zero_add] at h_eq
      have hconst := (outLaplacian_mulVec_eq_zero_iff_forall_eq hA hConn).mp h_eq
      ext i
      rw [hconst i v_m, hx_m, Pi.zero_apply]
    · have hge := nonneg_of_outLaplacian_homog_pos_shift hA hμ_pos h_eq hx_m
      have hle := nonneg_of_outLaplacian_homog_pos_shift hA hμ_pos (x := -x) (v_m := v_m)
        (by rw [mulVec_neg, h_eq, neg_zero]) (by simp [hx_m])
      ext i
      rw [Pi.zero_apply]
      have hli : 0 ≤ -x i := hle i
      linarith [hge i]
  · exact False.elim (false_of_outLaplacian_zeroDynamics_pos_gain hA hConn hμ hg_pos h_eq hx_m)

/-- Under the hypotheses of `Matrix.eq_zero_of_outLaplacian_zeroDynamics_of_nonneg`, the scalar
input gain `g` also vanishes. -/
theorem gain_eq_zero_of_outLaplacian_zeroDynamics_of_nonneg {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (hConn : A.IsStronglyConnected)
    {μ g : ℝ} (hμ : 0 ≤ μ) {x : V → ℝ} {v_a v_m : V}
    (h_eq : (μ • (1 : Matrix V V ℝ) + A.outLaplacian) *ᵥ x = g • Pi.single v_a (1 : ℝ))
    (hx_m : x v_m = 0) : g = 0 := by
  have hx0 : x = 0 := eq_zero_of_outLaplacian_zeroDynamics_of_nonneg hA hConn hμ h_eq hx_m
  subst hx0
  rw [mulVec_zero] at h_eq
  have hval := congrFun h_eq v_a
  simpa using hval.symm

/-- Complex-shift real-state exclusion for out-Laplacian zero dynamics: if `A : Matrix V V ℝ` is
nonnegative and strongly connected, `0 ≤ μ.re`, and a real state vector `x : V → ℝ` satisfies
`(μ • 1 + A.outLaplacian.map Complex.ofReal) *ᵥ (Complex.ofReal ∘ x) = g • Pi.single v_a 1` with
`x v_m = 0`, then `x = 0`. -/
theorem eq_zero_of_outLaplacian_complex_zeroDynamics_real_state_of_nonneg_re {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (hConn : A.IsStronglyConnected)
    {μ g : ℂ} (hμ : 0 ≤ μ.re) {x : V → ℝ} {v_a v_m : V}
    (h_eq : (μ • (1 : Matrix V V ℂ) + A.outLaplacian.map Complex.ofReal) *ᵥ
      (fun i ↦ (x i : ℂ)) = g • Pi.single v_a (1 : ℂ))
    (hx_m : x v_m = 0) : x = 0 := by
  rw [add_mulVec, smul_mulVec, one_mulVec] at h_eq
  have hre : (μ.re • (1 : Matrix V V ℝ) + A.outLaplacian) *ᵥ x = g.re • Pi.single v_a (1 : ℝ) := by
    rw [add_mulVec, smul_mulVec, one_mulVec]
    ext i
    have hi := congrArg Complex.re (congrFun h_eq i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Matrix.map_apply,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.re_sum] at hi ⊢
    rw [hi]
    by_cases hia : i = v_a
    · subst hia; simp
    · simp [hia]
  exact eq_zero_of_outLaplacian_zeroDynamics_of_nonneg hA hConn hμ hre hx_m

end ZeroDynamics

end Matrix

namespace SimpleGraph

section GraphZeroDynamics

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Absence of nonnegative real graph-Laplacian invariant zeros**: on a connected finite simple
graph `G`, for any `0 ≤ μ` and actuator/sensor vertices `v_a, v_m : V`, any solution `(x, g)` to
`(μ • 1 + G.lapMatrix ℝ) *ᵥ x = g • Pi.single v_a 1` with `x v_m = 0` satisfies `x = 0`. -/
theorem Connected.eq_zero_of_lapMatrix_zeroDynamics_of_nonneg {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {μ g : ℝ} (hμ : 0 ≤ μ) {x : V → ℝ} {v_a v_m : V}
    (h_eq : (μ • (1 : Matrix V V ℝ) + G.lapMatrix ℝ) *ᵥ x = g • Pi.single v_a (1 : ℝ))
    (hx_m : x v_m = 0) : x = 0 := by
  rw [← G.outLaplacian_adjMatrix] at h_eq
  exact Matrix.eq_zero_of_outLaplacian_zeroDynamics_of_nonneg G.isNonnegWeightMatrix_adjMatrix
    ((G.isStronglyConnected_adjMatrix_iff (R := ℝ)).mpr hG.preconnected) hμ h_eq hx_m

/-- Complex-shift real-state exclusion for the Laplacian matrix of a connected finite simple graph:
if `0 ≤ μ.re` and `(μ • 1 + G.lapMatrix ℂ) *ᵥ (fun i ↦ (x i : ℂ)) = g • Pi.single v_a 1` with
`x v_m = 0`, then `x = 0`. -/
theorem Connected.eq_zero_of_lapMatrix_complex_zeroDynamics_real_state_of_nonneg_re
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {μ g : ℂ} (hμ : 0 ≤ μ.re)
    {x : V → ℝ} {v_a v_m : V}
    (h_eq : (μ • (1 : Matrix V V ℂ) + G.lapMatrix ℂ) *ᵥ (fun i ↦ (x i : ℂ)) =
      g • Pi.single v_a (1 : ℂ))
    (hx_m : x v_m = 0) : x = 0 := by
  have hmap : G.lapMatrix ℂ = (G.adjMatrix ℝ).outLaplacian.map Complex.ofReal := by
    rw [G.outLaplacian_adjMatrix, ← G.map_lapMatrix Complex.ofRealHom]
    rfl
  rw [hmap] at h_eq
  exact Matrix.eq_zero_of_outLaplacian_complex_zeroDynamics_real_state_of_nonneg_re
    G.isNonnegWeightMatrix_adjMatrix
    ((G.isStronglyConnected_adjMatrix_iff (R := ℝ)).mpr hG.preconnected) hμ h_eq hx_m

end GraphZeroDynamics

/-! ### 3. Shortest-Path Characterization of Laplacian Powers and Relative Degree -/

section LaplacianPowers

variable {V R : Type*} [Fintype V] [DecidableEq V]

/-- Simultaneous induction on `k` characterizing `((-G.lapMatrix R) ^ k) v u` strictly below and
precisely at `G.edist u v`. -/
private lemma neg_lapMatrix_pow_edist_spec [Ring R] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) :
    (∀ u v : V, (k : ℕ∞) < G.edist u v → ((-G.lapMatrix R) ^ k) v u = 0) ∧
    (∀ u v : V, G.edist u v = (k : ℕ∞) →
      ((-G.lapMatrix R) ^ k) v u = ((G.adjMatrix R) ^ k) v u) := by
  induction k with
  | zero =>
    refine ⟨fun u v hlt ↦ ?_, fun u v heq ↦ ?_⟩
    · have hvu : v ≠ u := fun h ↦ by subst h; simp at hlt
      simp [pow_zero, Matrix.one_apply_ne hvu]
    · simp [pow_zero]
  | succ k ih =>
    have hmul : ∀ u v : V,
        ((-G.lapMatrix R) ^ (k + 1)) v u =
          (∑ w ∈ G.neighborFinset v, ((-G.lapMatrix R) ^ k) w u) -
            (G.degree v : R) * ((-G.lapMatrix R) ^ k) v u := fun u v ↦ by
      rw [pow_succ', show -G.lapMatrix R = G.adjMatrix R - G.degMatrix R by
        simp [lapMatrix], Matrix.sub_mul, Matrix.sub_apply, G.adjMatrix_mul_apply,
        degMatrix, Matrix.diagonal_mul]
    refine ⟨fun u v hlt ↦ ?_, fun u v heq ↦ ?_⟩
    · rw [hmul]
      have hk_lt : (k : ℕ∞) < G.edist u v :=
        lt_trans (Nat.cast_lt.mpr (Nat.lt_succ_self k)) hlt
      rw [ih.1 u v hk_lt, mul_zero, sub_zero]
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      have hwk : (k : ℕ∞) < G.edist u w := by
        by_contra hle
        push Not at hle
        have htri : G.edist u v ≤ ((k + 1 : ℕ) : ℕ∞) := by
          calc
            G.edist u v ≤ G.edist u w + G.edist w v := G.edist_triangle
            _ = G.edist u w + 1 := by rw [edist_eq_one_iff_adj.mpr hadj.symm]
            _ ≤ (k : ℕ∞) + 1 := add_le_add_left hle 1
            _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; rfl
        exact hlt.not_ge htri
      exact ih.1 u w hwk
    · rw [hmul]
      have hk_lt : (k : ℕ∞) < G.edist u v := by
        rw [heq]; exact Nat.cast_lt.mpr (Nat.lt_succ_self k)
      rw [ih.1 u v hk_lt, mul_zero, sub_zero, pow_succ', G.adjMatrix_mul_apply]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      have hge : (k : ℕ∞) ≤ G.edist u w := by
        by_contra hlt_w
        push Not at hlt_w
        have htri : G.edist u v ≤ (k : ℕ∞) := by
          have hstep : G.edist u w + 1 ≤ (k : ℕ∞) := Order.add_one_le_of_lt hlt_w
          calc
            G.edist u v ≤ G.edist u w + G.edist w v := G.edist_triangle
            _ = G.edist u w + 1 := by rw [edist_eq_one_iff_adj.mpr hadj.symm]
            _ ≤ (k : ℕ∞) := hstep
        rw [heq] at htri
        exact (Nat.lt_succ_self k).not_ge (Nat.cast_le.mp htri)
      rcases eq_or_lt_of_le hge with hkw | hkw
      · exact ih.2 u w hkw.symm
      · rw [ih.1 u w hkw,
          G.adjMatrix_pow_apply_eq_zero_of_lt_edist (by rwa [edist_comm])]

/-- Entrywise scaling relating `((-M) ^ k)` and `M ^ k` over any ring `R`. -/
private lemma neg_pow_apply [Ring R] (M : Matrix V V R) (k : ℕ) (v u : V) :
    ((-M) ^ k) v u = (-1 : R) ^ k * (M ^ k) v u := by
  have hsmul : (-M) ^ k = ((-1 : R) ^ k) • (M ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, pow_succ, ih, Matrix.smul_mul, Matrix.mul_neg, smul_neg, ← neg_smul,
        mul_neg_one]
  rw [hsmul, Matrix.smul_apply, smul_eq_mul]

/-- If `k < G.edist u v`, then the `(v, u)`-entry of `(-G.lapMatrix R) ^ k` vanishes over any
ring `R`. -/
theorem neg_lapMatrix_pow_apply_eq_zero_of_lt_edist [Ring R] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} {u v : V} (h : (k : ℕ∞) < G.edist u v) :
    ((-G.lapMatrix R) ^ k) v u = 0 :=
  (G.neg_lapMatrix_pow_edist_spec k).1 u v h

/-- If `k < G.edist u v`, then the `(v, u)`-entry of `(G.lapMatrix R) ^ k` vanishes over any
ring `R`. -/
theorem lapMatrix_pow_apply_eq_zero_of_lt_edist [Ring R] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} {u v : V} (h : (k : ℕ∞) < G.edist u v) :
    ((G.lapMatrix R) ^ k) v u = 0 := by
  have hneg : G.lapMatrix R = -(-G.lapMatrix R) := (neg_neg _).symm
  rw [hneg, neg_pow_apply, G.neg_lapMatrix_pow_apply_eq_zero_of_lt_edist h, mul_zero]

/-- At the exact extended distance `G.edist u v = k`, the `(v, u)`-entry of `(-G.lapMatrix R) ^ k`
coincides with the `(v, u)`-entry of `(G.adjMatrix R) ^ k` over any ring `R`. -/
theorem neg_lapMatrix_pow_apply_eq_adjMatrix_pow_of_edist_eq [Ring R] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} {u v : V} (h : G.edist u v = (k : ℕ∞)) :
    ((-G.lapMatrix R) ^ k) v u = ((G.adjMatrix R) ^ k) v u :=
  (G.neg_lapMatrix_pow_edist_spec k).2 u v h

/-- For reachable vertices `u, v`, `((-G.lapMatrix R) ^ (G.dist u v)) v u` equals
`((G.adjMatrix R) ^ (G.dist u v)) v u` over any ring `R`. -/
theorem Reachable.neg_lapMatrix_pow_dist_eq_adjMatrix_pow [Ring R] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (h : G.Reachable u v) :
    ((-G.lapMatrix R) ^ (G.dist u v)) v u = ((G.adjMatrix R) ^ (G.dist u v)) v u :=
  G.neg_lapMatrix_pow_apply_eq_adjMatrix_pow_of_edist_eq h.coe_dist_eq_edist.symm

/-- For reachable vertices `u, v`, `((G.lapMatrix R) ^ (G.dist u v)) v u` equals
`(-1) ^ (G.dist u v) * ((G.adjMatrix R) ^ (G.dist u v)) v u` over any ring `R`. -/
theorem Reachable.lapMatrix_pow_dist_eq [Ring R] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (h : G.Reachable u v) :
    ((G.lapMatrix R) ^ (G.dist u v)) v u =
      (-1 : R) ^ (G.dist u v) * ((G.adjMatrix R) ^ (G.dist u v)) v u := by
  have hneg : G.lapMatrix R = -(-G.lapMatrix R) := (neg_neg _).symm
  rw [hneg, neg_pow_apply, h.neg_lapMatrix_pow_dist_eq_adjMatrix_pow]

/-- There is at least one walk of length `G.dist u v` from `v` to `u` whenever `G.Reachable u v`. -/
private lemma card_finsetWalkLength_dist_pos {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (h : G.Reachable u v) : 0 < (G.finsetWalkLength (G.dist u v) v u).card := by
  obtain ⟨p, hp⟩ := h.symm.exists_walk_length_eq_dist
  exact Finset.card_pos.mpr ⟨p, mem_finsetWalkLength_iff.mpr (by simpa [dist_comm] using hp)⟩

/-- For reachable vertices `u, v`, `((-G.lapMatrix R) ^ (G.dist u v)) v u` is strictly positive
over any strictly ordered ring `R` (in particular `ℝ`). -/
theorem Reachable.neg_lapMatrix_pow_dist_pos [Ring R] [PartialOrder R] [IsStrictOrderedRing R]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (h : G.Reachable u v) :
    0 < ((-G.lapMatrix R) ^ (G.dist u v)) v u := by
  rw [h.neg_lapMatrix_pow_dist_eq_adjMatrix_pow, G.adjMatrix_pow_apply_eq_card_walk,
    card_set_walk_length_eq]
  exact Nat.cast_pos.mpr (card_finsetWalkLength_dist_pos h)

/-- For reachable vertices `u, v`, `((-G.lapMatrix R) ^ (G.dist u v)) v u` is nonzero over any
characteristic-zero ring `R` (in particular both `ℝ` and `ℂ`). -/
theorem Reachable.neg_lapMatrix_pow_dist_ne_zero [Ring R] [CharZero R] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (h : G.Reachable u v) :
    ((-G.lapMatrix R) ^ (G.dist u v)) v u ≠ 0 := by
  rw [h.neg_lapMatrix_pow_dist_eq_adjMatrix_pow, G.adjMatrix_pow_apply_eq_card_walk,
    card_set_walk_length_eq]
  exact Nat.cast_ne_zero.mpr (card_finsetWalkLength_dist_pos h).ne'

/-- For reachable vertices `u, v`, `((G.lapMatrix R) ^ (G.dist u v)) v u` is nonzero over any
characteristic-zero ring `R`. -/
theorem Reachable.lapMatrix_pow_dist_ne_zero [Ring R] [CharZero R] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (h : G.Reachable u v) :
    ((G.lapMatrix R) ^ (G.dist u v)) v u ≠ 0 := by
  rw [h.lapMatrix_pow_dist_eq, ← h.neg_lapMatrix_pow_dist_eq_adjMatrix_pow]
  intro hzero
  have hsq : (-1 : R) ^ (G.dist u v) * (-1 : R) ^ (G.dist u v) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hcancel : ((-G.lapMatrix R) ^ (G.dist u v)) v u = 0 := by
    have hmul := congrArg ((-1 : R) ^ (G.dist u v) * ·) hzero
    rw [← mul_assoc, hsq, one_mul, mul_zero] at hmul
    exact hmul
  exact h.neg_lapMatrix_pow_dist_ne_zero hcancel

end LaplacianPowers

section DistCardBound

variable {V : Type*} [Fintype V]

/-- On a finite vertex type, any shortest walk between reachable vertices is a simple path, so
`G.dist u v + 1 ≤ Fintype.card V`. -/
theorem Reachable.dist_add_one_le_card {G : SimpleGraph V} {u v : V} (h : G.Reachable u v) :
    G.dist u v + 1 ≤ Fintype.card V := by
  obtain ⟨p, hp_path, hp_len⟩ := h.exists_path_of_dist
  calc
    G.dist u v + 1 = p.length + 1 := by rw [hp_len]
    _ = p.support.length := p.length_support.symm
    _ ≤ Fintype.card V := hp_path.support_nodup.length_le_card

end DistCardBound

/-! ### 4. Closed-Neighborhood Domination and Adjacency Algebraic Characterization -/

section NeighborDomination

variable {V W : Type*}

/-- Vertex `v_m` *neighbor-dominates* `v_τ` in `G` if every neighbor of `v_τ` belongs to the closed
neighborhood of `v_m`: `N_G(v_τ) ⊆ {v_m} ∪ N_G(v_m)`. -/
def NeighborDominates (G : SimpleGraph V) (v_m v_τ : V) : Prop :=
  ∀ w, G.Adj v_τ w → w = v_m ∨ G.Adj v_m w

/-- Definitional unfolding of `SimpleGraph.NeighborDominates`. -/
theorem neighborDominates_def (G : SimpleGraph V) (v_m v_τ : V) :
    G.NeighborDominates v_m v_τ ↔ ∀ w, G.Adj v_τ w → w = v_m ∨ G.Adj v_m w := Iff.rfl

/-- Set-theoretic characterization of `SimpleGraph.NeighborDominates`:
`N_G(v_τ) ⊆ insert v_m (N_G(v_m))`. -/
theorem neighborDominates_iff {G : SimpleGraph V} {v_m v_τ : V} :
    G.NeighborDominates v_m v_τ ↔ G.neighborSet v_τ ⊆ insert v_m (G.neighborSet v_m) := Iff.rfl

/-- Finite-set characterization of `SimpleGraph.NeighborDominates` in terms of `neighborFinset`. -/
theorem neighborDominates_iff_neighborFinset_subset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v_m v_τ : V} :
    G.NeighborDominates v_m v_τ ↔ G.neighborFinset v_τ ⊆ insert v_m (G.neighborFinset v_m) := by
  simp only [neighborDominates_def, Finset.subset_iff, mem_neighborFinset, Finset.mem_insert]

/-- Decidability of `SimpleGraph.NeighborDominates` on a finite decidable simple graph. -/
instance instDecidableNeighborDominates [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v_m v_τ : V) : Decidable (G.NeighborDominates v_m v_τ) :=
  inferInstanceAs (Decidable (∀ w, G.Adj v_τ w → w = v_m ∨ G.Adj v_m w))

/-- Every vertex neighbor-dominates itself. -/
@[simp]
theorem neighborDominates_self (G : SimpleGraph V) (v : V) : G.NeighborDominates v v :=
  fun _ hw ↦ Or.inr hw

/-- Closed-neighborhood domination is transitive. -/
theorem NeighborDominates.trans {G : SimpleGraph V} {u v w : V}
    (huv : G.NeighborDominates u v) (hvw : G.NeighborDominates v w) :
    G.NeighborDominates u w := by
  intro x hwx
  rcases hvw x hwx with rfl | hvx
  · rcases huv w hwx.symm with rfl | huw
    · exact Or.inr hwx
    · rcases hvw u huw.symm with rfl | hvu
      · exact Or.inl rfl
      · exact Or.inr hvu.symm
  · exact huv x hvx

/-- Graph isomorphisms preserve and reflect `SimpleGraph.NeighborDominates`. -/
theorem Iso.neighborDominates_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {v_m v_τ : V} : H.NeighborDominates (e v_m) (e v_τ) ↔ G.NeighborDominates v_m v_τ := by
  refine ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩
  · rcases h (e w) (e.map_rel_iff.mpr hw) with heq | hadj
    · exact Or.inl (e.injective heq)
    · exact Or.inr (e.map_rel_iff.mp hadj)
  · rcases h (e.symm w) (by simpa using e.symm.map_rel_iff.mpr hw) with heq | hadj
    · exact Or.inl (by simpa using congrArg e heq)
    · exact Or.inr (by simpa using e.map_rel_iff.mpr hadj)

/-- Unconditional extended-distance characterization of closed-neighborhood domination:
`G.NeighborDominates v_m v_τ` holds iff every `v_a ≠ v_τ` satisfies
`G.edist v_a v_m ≤ G.edist v_a v_τ`. -/
theorem neighborDominates_iff_forall_edist_le {G : SimpleGraph V} {v_m v_τ : V} :
    G.NeighborDominates v_m v_τ ↔ ∀ v_a : V, v_a ≠ v_τ → G.edist v_a v_m ≤ G.edist v_a v_τ := by
  refine ⟨fun hdom v_a hne ↦ ?_, fun hdist w hadj ↦ ?_⟩
  · by_cases hreach : G.Reachable v_a v_τ
    · obtain ⟨p, hp⟩ := hreach.symm.exists_walk_length_eq_edist
      cases p with
      | nil => exact False.elim (hne rfl)
      | @cons _ w _ hadj q =>
        rw [edist_comm (u := v_a) (v := v_m), edist_comm (u := v_a) (v := v_τ), ← hp]
        rcases hdom w hadj with rfl | hmw
        · calc
            G.edist w v_a ≤ (q.length : ℕ∞) := q.edist_le
            _ ≤ ((Walk.cons hadj q).length : ℕ∞) := by simp
        · exact (Walk.cons hmw q).edist_le
    · rw [edist_eq_top_of_not_reachable hreach]
      exact le_top
  · have hle : G.edist w v_m ≤ 1 := by
      calc
        G.edist w v_m ≤ G.edist w v_τ := hdist w hadj.ne.symm
        _ = 1 := edist_eq_one_iff_adj.mpr hadj.symm
    rcases edist_le_one_iff_adj_or_eq.mp hle with hwm | rfl
    · exact Or.inr hwm.symm
    · exact Or.inl rfl

/-- On a connected simple graph, `G.NeighborDominates v_m v_τ` is equivalent to universal
shortest-path domination: `∀ v_a ≠ v_τ, G.dist v_a v_m ≤ G.dist v_a v_τ`. -/
theorem Connected.neighborDominates_iff_forall_dist_le {G : SimpleGraph V} (hG : G.Connected)
    {v_m v_τ : V} :
    G.NeighborDominates v_m v_τ ↔ ∀ v_a : V, v_a ≠ v_τ → G.dist v_a v_m ≤ G.dist v_a v_τ := by
  rw [neighborDominates_iff_forall_edist_le]
  refine forall₂_congr fun v_a _ ↦ ?_
  rw [← (hG v_a v_m).coe_dist_eq_edist, ← (hG v_a v_τ).coe_dist_eq_edist, Nat.cast_le]

end NeighborDomination

section AdjacencyDomination

variable {V R : Type*} [Fintype V] [DecidableEq V]

/-- Diagonal entries of `(G.adjMatrix R) ^ 2` equal the vertex degrees `G.degree v`. -/
theorem adjMatrix_sq_diag [Semiring R] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ((G.adjMatrix R) ^ 2) v v = (G.degree v : R) := by
  rw [sq, G.adjMatrix_mul_self_apply_self]

/-- Entry `(v_τ, v_m)` of `G.adjMatrix R * (1 + G.adjMatrix R)` counts the intersection
`G.neighborFinset v_τ ∩ insert v_m (G.neighborFinset v_m)`. -/
theorem adjMatrix_mul_one_add_apply [Semiring R] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v_τ v_m : V) :
    (G.adjMatrix R * (1 + G.adjMatrix R)) v_τ v_m =
      ((G.neighborFinset v_τ ∩ insert v_m (G.neighborFinset v_m)).card : R) := by
  rw [G.adjMatrix_mul_apply]
  have hsum :
      ∑ u ∈ G.neighborFinset v_τ, (1 + G.adjMatrix R) u v_m =
        ∑ u ∈ G.neighborFinset v_τ,
          if u ∈ insert v_m (G.neighborFinset v_m) then (1 : R) else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Matrix.add_apply, Matrix.one_apply, adjMatrix_apply, Finset.mem_insert,
      mem_neighborFinset]
    by_cases huv : u = v_m
    · subst huv; simp
    · simp [huv, adj_comm]
  rw [hsum, Finset.sum_boole, Finset.filter_mem_eq_inter]

/-- Entrywise adjacency-matrix characterization of closed-neighborhood domination over any
characteristic-zero semiring `R`. -/
theorem neighborDominates_iff_adjMatrix_mul_one_add_apply [Semiring R] [CharZero R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v_m v_τ : V) :
    G.NeighborDominates v_m v_τ ↔
      (G.adjMatrix R * (1 + G.adjMatrix R)) v_τ v_m = ((G.adjMatrix R) ^ 2) v_τ v_τ := by
  rw [G.adjMatrix_mul_one_add_apply, G.adjMatrix_sq_diag, ← G.card_neighborFinset_eq_degree,
    Nat.cast_inj, neighborDominates_iff_neighborFinset_subset]
  refine ⟨fun hsub ↦ by rw [Finset.inter_eq_left.mpr hsub], fun hcard ↦ ?_⟩
  have heq :
      G.neighborFinset v_τ ∩ insert v_m (G.neighborFinset v_m) = G.neighborFinset v_τ :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left hcard.ge
  exact Finset.inter_eq_left.mp heq

/-- Bilinear adjacency-matrix characterization of closed-neighborhood domination:
`G.NeighborDominates v_m v_τ` holds iff
`e_{v_τ}ᵀ (A (I + A)) e_{v_m} = e_{v_τ}ᵀ A² e_{v_τ}` over any characteristic-zero semiring `R`. -/
theorem neighborDominates_iff_adjMatrix_mul_one_add [Semiring R] [CharZero R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v_m v_τ : V) :
    G.NeighborDominates v_m v_τ ↔
      dotProduct (Pi.single v_τ (1 : R))
        ((G.adjMatrix R * (1 + G.adjMatrix R)) *ᵥ Pi.single v_m (1 : R)) =
      dotProduct (Pi.single v_τ (1 : R))
        (((G.adjMatrix R) ^ 2) *ᵥ Pi.single v_τ (1 : R)) := by
  rw [neighborDominates_iff_adjMatrix_mul_one_add_apply (R := R)]
  simp [Matrix.mulVec_single]

end AdjacencyDomination

/-! ### 5. Concrete `Fin 3` and `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness on `P_3`: the center vertex `1` neighbor-dominates endpoint `0`. -/
theorem neighborDominates_pathGraph_three_one_zero :
    (pathGraph 3).NeighborDominates 1 0 := by
  decide

/-- Non-adjacent twin positive witness on `P_3`: endpoint `2` neighbor-dominates endpoint `0`. -/
theorem neighborDominates_pathGraph_three_two_zero :
    (pathGraph 3).NeighborDominates 2 0 := by
  decide

/-- Negative witness on `P_3`: endpoint `0` does not neighbor-dominate the center vertex `1`. -/
theorem not_neighborDominates_pathGraph_three_zero_one :
    ¬ (pathGraph 3).NeighborDominates 0 1 := by
  decide

/-- Shortest-path Laplacian power witness on `P_3` between endpoints `0` and `2` (`edist = 2`):
entries at powers `0` and `1` vanish while the entry at power `2` equals `1`. -/
theorem neg_lapMatrix_pow_pathGraph_three_witness :
    ((-(pathGraph 3).lapMatrix ℝ) ^ 0) 2 0 = 0 ∧
    ((-(pathGraph 3).lapMatrix ℝ) ^ 1) 2 0 = 0 ∧
    ((-(pathGraph 3).lapMatrix ℝ) ^ 2) 2 0 = 1 := by
  have hed : (pathGraph 3).edist 0 2 = 2 := by simp [edist_pathGraph]
  have h0 : ((-(pathGraph 3).lapMatrix ℝ) ^ 0) 2 0 = 0 :=
    (pathGraph 3).neg_lapMatrix_pow_apply_eq_zero_of_lt_edist (by rw [hed]; decide)
  have h1 : ((-(pathGraph 3).lapMatrix ℝ) ^ 1) 2 0 = 0 :=
    (pathGraph 3).neg_lapMatrix_pow_apply_eq_zero_of_lt_edist (by rw [hed]; decide)
  have h2 : ((-(pathGraph 3).lapMatrix ℝ) ^ 2) 2 0 = 1 := by
    rw [(pathGraph 3).neg_lapMatrix_pow_apply_eq_adjMatrix_pow_of_edist_eq hed, sq,
      (pathGraph 3).adjMatrix_mul_apply]
    have hnb : (pathGraph 3).neighborFinset 2 = {1} := by decide
    rw [hnb, Finset.sum_singleton, adjMatrix_apply]
    have h10 : (pathGraph 3).Adj 1 0 := by decide
    simp [h10]
  exact ⟨h0, h1, h2⟩

/-- Sharpness witness for nonnegativity of `μ`: on `P_3`, at the negative shift `μ = -1`, the
nonzero vector `![1, 0, -1]` satisfies `((-1) • 1 + L) *ᵥ x = 0 • e_1` and `x 1 = 0`. -/
theorem zeroDynamics_pathGraph_three_neg_shift_witness :
    ∃ x : Fin 3 → ℝ,
      ((-1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (pathGraph 3).lapMatrix ℝ) *ᵥ x =
        (0 : ℝ) • Pi.single (1 : Fin 3) (1 : ℝ) ∧
      x 1 = 0 ∧ x ≠ 0 := by
  refine ⟨![(1 : ℝ), 0, -1], ?_, rfl, ?_⟩
  · ext i
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, lapMatrix_mulVec_apply', zero_smul, Pi.zero_apply]
    fin_cases i
    · have h0 : (pathGraph 3).neighborFinset 0 = {1} := by decide
      dsimp only
      change -1 * ![1, 0, -1] (0 : Fin 3) +
        ∑ u ∈ (pathGraph 3).neighborFinset 0, (![1, 0, -1] (0 : Fin 3) - ![1, 0, -1] u) = 0
      rw [h0]; norm_num
    · have h1 : (pathGraph 3).neighborFinset 1 = {0, 2} := by decide
      dsimp only
      change -1 * ![1, 0, -1] (1 : Fin 3) +
        ∑ u ∈ (pathGraph 3).neighborFinset 1, (![1, 0, -1] (1 : Fin 3) - ![1, 0, -1] u) = 0
      rw [h1]; norm_num
    · have h2 : (pathGraph 3).neighborFinset 2 = {1} := by decide
      dsimp only
      change -1 * ![1, 0, -1] (2 : Fin 3) +
        ∑ u ∈ (pathGraph 3).neighborFinset 2, (![1, 0, -1] (2 : Fin 3) - ![1, 0, -1] u) = 0
      rw [h2]; norm_num
  · intro hx
    have h0 := congrFun hx 0
    norm_num at h0

/-- Sharpness witness for connectivity: on the disconnected edgeless graph `⊥ : SimpleGraph (Fin 2)`
at `μ = 0`, the nonzero vector `![0, 1]` satisfies `(0 • 1 + L) *ᵥ x = 0 • e_0` and `x 0 = 0`. -/
theorem zeroDynamics_bot_fin_two_witness :
    ∃ x : Fin 2 → ℝ,
      ((0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (⊥ : SimpleGraph (Fin 2)).lapMatrix ℝ) *ᵥ x =
        (0 : ℝ) • Pi.single (0 : Fin 2) (1 : ℝ) ∧
      x 0 = 0 ∧ x ≠ 0 := by
  refine ⟨![(0 : ℝ), 1], ?_, rfl, ?_⟩
  · simp
  · intro hx
    have h1 := congrFun hx 1
    norm_num at h1

end Witnesses

end SimpleGraph
