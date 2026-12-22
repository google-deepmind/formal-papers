module

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Energy

/-!
# Graph Energy, Spectral Radius, Classical Energy Bounds, and Neighbor-Degree Spectral Bounds

This module develops spectral moments, graph energy, spectral radius, classical graph energy bounds
(McClelland, rank-sensitive Cauchy–Schwarz, and Caporossi–Cvetković–Gutman–Hansen), and the
Bhunia–Bera–Paul neighbor-degree-sum upper bound for the adjacency spectral radius of finite simple
graphs on top of `PaperLib.Combinatorics.SimpleGraph.Spectrum`,
`TauCeti.Analysis.Matrix.Spectrum`, `TauCeti.Analysis.Matrix.Eigenvalues.Basic`, and
`TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm`.

## Main declarations

- **Second spectral moment and adjacency rank**:
  `SimpleGraph.trace_adjMatrix_sq_eq_sum_degrees`,
  `SimpleGraph.trace_adjMatrix_sq_eq_two_mul_card_edgeFinset`,
  `SimpleGraph.sum_adjEigenvalues_sq_eq_sum_degrees`,
  `SimpleGraph.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset`,
  `SimpleGraph.rank_adjMatrix_eq_card_filter_adjEigenvalues_ne_zero`.
- **Graph energy and spectral radius**:
  `SimpleGraph.energy_eq_zero_iff_card_edgeFinset_eq_zero`,
  `SimpleGraph.energy_eq_zero_iff_eq_bot`, `SimpleGraph.energy_pos_iff_card_edgeFinset_pos`,
  `SimpleGraph.Iso.energy_eq`, `SimpleGraph.spectralRadius`, `SimpleGraph.spectralRadius_def`,
  `SimpleGraph.spectralRadius_nonneg`, `SimpleGraph.abs_adjEigenvalues_le_spectralRadius`,
  `SimpleGraph.l2_opNorm_adjMatrix_eq_spectralRadius`,
  `SimpleGraph.spectralRadius_eq_zero_iff_card_edgeFinset_eq_zero`,
  `SimpleGraph.spectralRadius_pos_iff_card_edgeFinset_pos`, `SimpleGraph.spectralRadius_bot`,
  `SimpleGraph.spectralRadius_eq_adjEigenvalues_zero`.
- **Classical graph energy bounds**:
  `SimpleGraph.energy_le_sqrt_two_mul_card_edgeFinset_mul_rank`,
  `SimpleGraph.energy_le_sqrt_two_mul_card_edgeFinset_mul_card`,
  `SimpleGraph.sqrt_two_mul_card_edgeFinset_mul_rank_lt_of_rank_lt`,
  `SimpleGraph.two_mul_sqrt_card_edgeFinset_le_energy`.
- **Neighbor-degree sum and spectral-radius bound**:
  `SimpleGraph.neighborDegreeSum`, `SimpleGraph.neighborDegreeSum_def`,
  `SimpleGraph.neighborDegreeSum_bot`, `SimpleGraph.maxNeighborDegreeSum`,
  `SimpleGraph.maxNeighborDegreeSum_def`, `SimpleGraph.maxNeighborDegreeSum_bot`,
  `SimpleGraph.neighborDegreeSum_le_maxNeighborDegreeSum`,
  `SimpleGraph.maxNeighborDegreeSum_eq_zero_iff_card_edgeFinset_eq_zero`,
  `SimpleGraph.maxNeighborDegreeSum_pos_iff_card_edgeFinset_pos`,
  `SimpleGraph.sum_adjMatrix_sq_apply_eq_neighborDegreeSum`,
  `SimpleGraph.adjEigenvalues_sq_le_maxNeighborDegreeSum`,
  `SimpleGraph.spectralRadius_le_sqrt_maxNeighborDegreeSum`,
  `SimpleGraph.l2_opNorm_adjMatrix_le_sqrt_maxNeighborDegreeSum`.
- **Non-vacuity and sharpness witnesses**:
  `SimpleGraph.energy_top_fin_two`, `SimpleGraph.spectralRadius_top_fin_two`,
  `SimpleGraph.maxNeighborDegreeSum_top_fin_two`, `SimpleGraph.energy_bot_fin_two`,
  `SimpleGraph.spectralRadius_bot_fin_two`, `SimpleGraph.maxNeighborDegreeSum_bot_fin_two`.
-/

@[expose] public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Second Spectral Moment and Adjacency Rank -/

section SpectralMomentsAndRank

variable {V : Type*} [Fintype V]

/-- Over any semiring `R`, the trace of the squared adjacency matrix `(G.adjMatrix R) ^ 2` equals
the sum of vertex degrees of `G`. -/
theorem trace_adjMatrix_sq_eq_sum_degrees [DecidableEq V] (G : SimpleGraph V) (R : Type*)
    [Semiring R] [DecidableRel G.Adj] :
    ((G.adjMatrix R) ^ 2).trace = ∑ v : V, (G.degree v : R) := by
  rw [sq, Matrix.trace]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simpa only [Matrix.diag_apply] using G.adjMatrix_mul_self_apply_self v

/-- Over any semiring `R`, the trace of `(G.adjMatrix R) ^ 2` equals `2 * #G.edgeFinset`. -/
theorem trace_adjMatrix_sq_eq_two_mul_card_edgeFinset [DecidableEq V] (G : SimpleGraph V)
    (R : Type*) [Semiring R] [DecidableRel G.Adj] :
    ((G.adjMatrix R) ^ 2).trace = 2 * (G.edgeFinset.card : R) := by
  rw [trace_adjMatrix_sq_eq_sum_degrees, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges,
    Nat.cast_mul, Nat.cast_ofNat]

/-- The sum of squares of the real adjacency eigenvalues of `G` equals the sum of vertex degrees
of `G`. -/
theorem sum_adjEigenvalues_sq_eq_sum_degrees [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 2 = ∑ v : V, (G.degree v : ℝ) := by
  have hsum :
      ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 2 =
        ∑ v : V, G.isHermitian_adjMatrix_real.eigenvalues v ^ 2 := by
    refine Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))) _ _
      fun i ↦ ?_
    rw [adjEigenvalues_def, G.isHermitian_adjMatrix_real.eigenvalues_apply_equivOfCardEq]
  have htr :
      ((G.adjMatrix ℝ) ^ 2).trace = ∑ v : V, G.isHermitian_adjMatrix_real.eigenvalues v ^ 2 := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      G.isHermitian_adjMatrix_real.trace_pow_eq_sum_eigenvalues_pow 2
  rw [hsum, ← htr, trace_adjMatrix_sq_eq_sum_degrees]

/-- The sum of squares of the real adjacency eigenvalues of `G` equals `2 * #G.edgeFinset`. -/
theorem sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 2 = 2 * (G.edgeFinset.card : ℝ) := by
  rw [sum_adjEigenvalues_sq_eq_sum_degrees, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges,
    Nat.cast_mul, Nat.cast_ofNat]

/-- The rank of `G.adjMatrix ℝ` equals the number of indices `i` with `G.adjEigenvalues i ≠ 0`. -/
theorem rank_adjMatrix_eq_card_filter_adjEigenvalues_ne_zero [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidablePred fun i : Fin (Fintype.card V) ↦ G.adjEigenvalues i ≠ 0] :
    (G.adjMatrix ℝ).rank =
      (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ G.adjEigenvalues i ≠ 0).card := by
  rw [G.isHermitian_adjMatrix_real.rank_eq_card_non_zero_eigenvalues₀, Fintype.card_subtype]
  congr 1
  ext i
  simp [adjEigenvalues_def]

end SpectralMomentsAndRank

/-! ### 2. Graph Energy and Spectral Radius -/

section EnergyAndSpectralRadius

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The graph energy of a finite simple graph vanishes if and only if all its real adjacency
eigenvalues vanish. -/
private lemma energy_eq_zero_iff_forall_adjEigenvalues_eq_zero (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.energy = 0 ↔ ∀ i : Fin (Fintype.card V), G.adjEigenvalues i = 0 := by
  rw [energy_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  simp

/-- The graph energy of a finite simple graph vanishes if and only if `G` has no edges. -/
theorem energy_eq_zero_iff_card_edgeFinset_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.energy = 0 ↔ G.edgeFinset.card = 0 := by
  rw [energy_eq_zero_iff_forall_adjEigenvalues_eq_zero]
  have hsq :
      (∀ i : Fin (Fintype.card V), G.adjEigenvalues i = 0) ↔
        ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 2 = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
    simp
  rw [hsq, sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset]
  norm_num

/-- The graph energy of a finite simple graph vanishes if and only if `G = ⊥`. -/
theorem energy_eq_zero_iff_eq_bot (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.energy = 0 ↔ G = ⊥ := by
  rw [energy_eq_zero_iff_card_edgeFinset_eq_zero, Finset.card_eq_zero, edgeFinset_eq_empty]

/-- The graph energy of a finite simple graph is strictly positive if and only if `G` has at least
one edge. -/
theorem energy_pos_iff_card_edgeFinset_pos (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 < G.energy ↔ 0 < G.edgeFinset.card := by
  rw [lt_iff_le_and_ne, and_iff_right G.energy_nonneg, ne_comm, Nat.pos_iff_ne_zero, not_iff_not]
  exact G.energy_eq_zero_iff_card_edgeFinset_eq_zero

/-- Isomorphic finite simple graphs have equal graph energy. -/
theorem Iso.energy_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    G.energy = H.energy := by
  rw [energy_def, energy_def, e.adjEigenvalues_eq]
  exact Fintype.sum_equiv (finCongr (Fintype.card_congr e.toEquiv)) _ _ fun _ ↦ rfl

/-- The **spectral radius** `ρ(G) = ‖G.adjEigenvalues‖ = maxᵢ |λᵢ(G)|` of a finite simple graph
`G`. -/
noncomputable def spectralRadius (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ‖G.adjEigenvalues‖

/-- Definitional expansion of `SimpleGraph.spectralRadius`. -/
theorem spectralRadius_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.spectralRadius = ‖G.adjEigenvalues‖ :=
  rfl

/-- The spectral radius of any finite simple graph is nonnegative. -/
theorem spectralRadius_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] : 0 ≤ G.spectralRadius :=
  norm_nonneg _

/-- Every real adjacency eigenvalue of `G` has absolute value at most `G.spectralRadius`. -/
theorem abs_adjEigenvalues_le_spectralRadius (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    |G.adjEigenvalues i| ≤ G.spectralRadius := by
  simpa only [Real.norm_eq_abs, spectralRadius_def] using norm_le_pi_norm G.adjEigenvalues i

open scoped Matrix.Norms.L2Operator in
/-- Under `Matrix.Norms.L2Operator`, the Euclidean operator norm of `G.adjMatrix ℝ` equals
`G.spectralRadius`. -/
theorem l2_opNorm_adjMatrix_eq_spectralRadius (G : SimpleGraph V) [DecidableRel G.Adj] :
    ‖G.adjMatrix ℝ‖ = G.spectralRadius := by
  have hnorm :
      ‖G.isHermitian_adjMatrix_real.eigenvalues‖ = ‖G.adjEigenvalues‖ := by
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun v ↦ ?_
      have hev :
          G.isHermitian_adjMatrix_real.eigenvalues v =
            G.adjEigenvalues ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm v) :=
        by
          rw [adjEigenvalues_def, ← G.isHermitian_adjMatrix_real.eigenvalues_apply_equivOfCardEq,
            Equiv.apply_symm_apply]
      rw [hev]
      exact norm_le_pi_norm G.adjEigenvalues _
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
      rw [adjEigenvalues_def, ← G.isHermitian_adjMatrix_real.eigenvalues_apply_equivOfCardEq]
      exact norm_le_pi_norm G.isHermitian_adjMatrix_real.eigenvalues _
  rw [spectralRadius_def, ← hnorm]
  exact G.isHermitian_adjMatrix_real.l2_opNorm_eq_norm_eigenvalues

/-- The spectral radius of `G` vanishes if and only if `G` has no edges. -/
theorem spectralRadius_eq_zero_iff_card_edgeFinset_eq_zero (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.spectralRadius = 0 ↔ G.edgeFinset.card = 0 := by
  rw [spectralRadius_def, norm_eq_zero, funext_iff]
  simpa only [Pi.zero_apply] using
    (G.energy_eq_zero_iff_forall_adjEigenvalues_eq_zero.symm.trans
      G.energy_eq_zero_iff_card_edgeFinset_eq_zero)

/-- The spectral radius of `G` is strictly positive if and only if `G` has at least one edge. -/
theorem spectralRadius_pos_iff_card_edgeFinset_pos (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 < G.spectralRadius ↔ 0 < G.edgeFinset.card := by
  rw [lt_iff_le_and_ne, and_iff_right G.spectralRadius_nonneg, ne_comm, Nat.pos_iff_ne_zero,
    not_iff_not]
  exact G.spectralRadius_eq_zero_iff_card_edgeFinset_eq_zero

/-- The spectral radius of the edgeless graph `⊥` is `0`. -/
@[simp]
theorem spectralRadius_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).spectralRadius = 0 := by
  rw [spectralRadius_def, norm_eq_zero]
  ext i
  exact ((energy_eq_zero_iff_forall_adjEigenvalues_eq_zero (⊥ : SimpleGraph V)).mp energy_bot) i

/-- For a finite simple graph on a nonempty vertex set, the spectral radius equals the largest
real adjacency eigenvalue `G.adjEigenvalues ⟨0, Fintype.card_pos⟩`. -/
theorem spectralRadius_eq_adjEigenvalues_zero [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.spectralRadius = G.adjEigenvalues ⟨0, Fintype.card_pos⟩ := by
  classical
  have hρ_le_max : G.spectralRadius ≤ G.adjEigenvalues ⟨0, Fintype.card_pos⟩ := by
    have hspec :
        ∃ i : Fin (Fintype.card V), G.spectralRadius = |G.adjEigenvalues i| := by
      rw [spectralRadius_def, Pi.norm_def]
      obtain ⟨i, -, hi⟩ :=
        Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin (Fintype.card V)))
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp Fintype.card_pos))
          (fun k ↦ ‖G.adjEigenvalues k‖₊)
      refine ⟨i, ?_⟩
      simpa only [Real.norm_eq_abs, coe_nnNorm] using congrArg ((↑) : NNReal → ℝ) hi
    obtain ⟨i, hi⟩ := hspec
    set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    set v : EuclideanSpace ℝ V := G.isHermitian_adjMatrix_real.eigenvectorBasis (e i)
    set w : EuclideanSpace ℝ V := WithLp.toLp 2 (fun u : V ↦ |v.ofLp u|)
    have hv_norm : ∑ u : V, (v.ofLp u) ^ 2 = 1 := by
      have h1 := G.isHermitian_adjMatrix_real.eigenvectorBasis.norm_eq_one (e i)
      rw [EuclideanSpace.norm_eq] at h1
      have hsq := congrArg (· ^ 2) h1
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at hsq
      simpa only [Real.norm_eq_abs, sq_abs] using hsq
    have hw_norm : ‖w‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ u : V, ‖w.ofLp u‖ ^ 2 = 1 := by
        simpa only [w, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs] using hv_norm
      rw [hsum, Real.sqrt_one]
    have hmulv : (G.adjMatrix ℝ) *ᵥ v.ofLp = (G.adjEigenvalues i) • v.ofLp := by
      have h := G.isHermitian_adjMatrix_real.mulVec_eigenvectorBasis (e i)
      rwa [G.isHermitian_adjMatrix_real.eigenvalues_apply_equivOfCardEq, ← adjEigenvalues_def] at h
    have hinner_v :
        |G.adjEigenvalues i| = |inner ℝ v ((G.adjMatrix ℝ).toEuclideanLin v)| := by
      have hinner :
          inner ℝ v ((G.adjMatrix ℝ).toEuclideanLin v) = G.adjEigenvalues i := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
          WithLp.ofLp_toLp, hmulv, smul_dotProduct, smul_eq_mul, dotProduct]
        have hself : ∑ u : V, v.ofLp u * v.ofLp u = 1 := by
          simpa only [sq] using hv_norm
        rw [hself, mul_one]
      rw [hinner]
    have hquad_apply (y : EuclideanSpace ℝ V) :
        inner ℝ y ((G.adjMatrix ℝ).toEuclideanLin y) =
          ∑ u : V, ∑ x : V, (G.adjMatrix ℝ u x) * (y.ofLp u * y.ofLp x) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
        WithLp.ofLp_toLp, dotProduct_comm, dotProduct_mulVec_adjMatrix]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hadj : G.Adj u x <;> simp [adjMatrix_apply, hadj]
    have hle_w :
        |inner ℝ v ((G.adjMatrix ℝ).toEuclideanLin v)| ≤
          inner ℝ w ((G.adjMatrix ℝ).toEuclideanLin w) := by
      rw [hquad_apply v, hquad_apply w]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
      have hA_nonneg : 0 ≤ G.adjMatrix ℝ u x := by
        by_cases hadj : G.Adj u x <;> simp [adjMatrix_apply, hadj]
      simp only [w, abs_mul, abs_of_nonneg hA_nonneg]
      exact le_rfl
    have hw_rayleigh :
        inner ℝ w ((G.adjMatrix ℝ).toEuclideanLin w) ≤ G.adjEigenvalues ⟨0, Fintype.card_pos⟩ := by
      let b := G.isHermitian_adjMatrix_real.eigenvectorBasis
      let c : V → ℝ := fun u ↦ inner ℝ (b u) w
      have hw_repr : ∑ u : V, c u • b u = w := b.sum_repr' w
      have hquad :
          inner ℝ w ((G.adjMatrix ℝ).toEuclideanLin w) =
            ∑ u : V, G.isHermitian_adjMatrix_real.eigenvalues u * c u ^ 2 := by
        conv_lhs => rw [← hw_repr]
        simpa only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs] using
          G.isHermitian_adjMatrix_real.inner_toEuclideanLin_sum_smul_eigenvectorBasis c
      have hc_sum : ∑ u : V, c u ^ 2 = 1 := by
        have hparseval := b.repr.norm_map w
        rw [hw_norm, EuclideanSpace.norm_eq] at hparseval
        have hsq := congrArg (· ^ 2) hparseval
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at hsq
        simpa only [OrthonormalBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs, c] using hsq
      rw [hquad]
      calc
        ∑ u : V, G.isHermitian_adjMatrix_real.eigenvalues u * c u ^ 2
            ≤ ∑ u : V, G.adjEigenvalues ⟨0, Fintype.card_pos⟩ * c u ^ 2 := by
              refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              have hev :
                  G.isHermitian_adjMatrix_real.eigenvalues u =
                    G.adjEigenvalues (e.symm u) := by
                rw [adjEigenvalues_def,
                  ← G.isHermitian_adjMatrix_real.eigenvalues_apply_equivOfCardEq,
                  Equiv.apply_symm_apply]
              rw [hev]
              exact G.adjEigenvalues_antitone (Fin.zero_le (e.symm u))
        _ = G.adjEigenvalues ⟨0, Fintype.card_pos⟩ * ∑ u : V, c u ^ 2 :=
              (Finset.mul_sum _ _ _).symm
        _ = G.adjEigenvalues ⟨0, Fintype.card_pos⟩ := by rw [hc_sum, mul_one]
    exact (hi.trans hinner_v).le.trans (hle_w.trans hw_rayleigh)
  have hmax_le_ρ : G.adjEigenvalues ⟨0, Fintype.card_pos⟩ ≤ G.spectralRadius :=
    (le_abs_self _).trans (G.abs_adjEigenvalues_le_spectralRadius ⟨0, Fintype.card_pos⟩)
  exact le_antisymm hρ_le_max hmax_le_ρ

end EnergyAndSpectralRadius

/-! ### 3. Classical Graph Energy Bounds -/

section ClassicalEnergyBounds

variable {V : Type*} [Fintype V]

/-- **Rank-sensitive Cauchy–Schwarz upper bound for graph energy** (Bhunia et al.):
`E(G) ≤ √(2 * #E(G) * rank A(G))`. -/
theorem energy_le_sqrt_two_mul_card_edgeFinset_mul_rank [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.energy ≤ Real.sqrt (2 * (G.edgeFinset.card : ℝ) * ((G.adjMatrix ℝ).rank : ℝ)) := by
  classical
  let S : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun i ↦ G.adjEigenvalues i ≠ 0
  have hE : G.energy = ∑ i ∈ S, |G.adjEigenvalues i| := by
    rw [energy_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : G.adjEigenvalues i = 0 <;> simp [hi]
  have hsq_sum :
      ∑ i ∈ S, |G.adjEigenvalues i| ^ 2 = 2 * (G.edgeFinset.card : ℝ) := by
    rw [← G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : G.adjEigenvalues i = 0 <;> simp [hi]
  have hcs :
      G.energy ^ 2 ≤ (S.card : ℝ) * (2 * (G.edgeFinset.card : ℝ)) := by
    rw [hE, ← hsq_sum]
    exact sq_sum_le_card_mul_sum_sq
  have hcard : (S.card : ℝ) = ((G.adjMatrix ℝ).rank : ℝ) := by
    exact_mod_cast (G.rank_adjMatrix_eq_card_filter_adjEigenvalues_ne_zero).symm
  rw [hcard, mul_comm] at hcs
  exact Real.le_sqrt_of_sq_le hcs

/-- **McClelland's upper bound (1971)** for graph energy:
`E(G) ≤ √(2 * #E(G) * |V|)`. -/
theorem energy_le_sqrt_two_mul_card_edgeFinset_mul_card [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.energy ≤ Real.sqrt (2 * (G.edgeFinset.card : ℝ) * (Fintype.card V : ℝ)) := by
  classical
  refine G.energy_le_sqrt_two_mul_card_edgeFinset_mul_rank.trans ?_
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hle : (G.adjMatrix ℝ).rank ≤ Fintype.card V := by
    rw [G.rank_adjMatrix_eq_card_filter_adjEigenvalues_ne_zero]
    exact (Finset.card_filter_le _ _).trans (by simp)
  exact_mod_cast hle

/-- Strict improvement of the rank-sensitive energy bound over McClelland's bound for singular
graphs with at least one edge: whenever `0 < #E(G)` and `rank A(G) < |V|`,
`√(2 * #E(G) * rank A(G)) < √(2 * #E(G) * |V|)`. -/
theorem sqrt_two_mul_card_edgeFinset_mul_rank_lt_of_rank_lt (G : SimpleGraph V)
    [DecidableRel G.Adj] (hm : 0 < G.edgeFinset.card)
    (hr : (G.adjMatrix ℝ).rank < Fintype.card V) :
    Real.sqrt (2 * (G.edgeFinset.card : ℝ) * ((G.adjMatrix ℝ).rank : ℝ)) <
      Real.sqrt (2 * (G.edgeFinset.card : ℝ) * (Fintype.card V : ℝ)) := by
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  have h2m : (0 : ℝ) < 2 * (G.edgeFinset.card : ℝ) := by positivity
  exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hr) h2m

/-- **Caporossi–Cvetković–Gutman–Hansen lower bound** for graph energy:
`2 * √(#E(G)) ≤ E(G)`. -/
theorem two_mul_sqrt_card_edgeFinset_le_energy [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * Real.sqrt (G.edgeFinset.card : ℝ) ≤ G.energy := by
  have hsq_le : (2 * Real.sqrt (G.edgeFinset.card : ℝ)) ^ 2 ≤ G.energy ^ 2 := by
    have hsplit :
        (∑ i : Fin (Fintype.card V), G.adjEigenvalues i) ^ 2 =
          ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 2 +
            ∑ i : Fin (Fintype.card V),
              ∑ j ∈ Finset.univ.erase i, G.adjEigenvalues i * G.adjEigenvalues j := by
      rw [sq, Finset.sum_mul_sum]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans Finset.sum_add_distrib
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
    have hcross :
        ∑ i : Fin (Fintype.card V),
            ∑ j ∈ Finset.univ.erase i, G.adjEigenvalues i * G.adjEigenvalues j =
          -(2 * (G.edgeFinset.card : ℝ)) := by
      rw [G.sum_adjEigenvalues_eq_zero, zero_pow two_ne_zero,
        G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset] at hsplit
      linarith
    have habs_cross :
        2 * (G.edgeFinset.card : ℝ) ≤
          ∑ i : Fin (Fintype.card V),
            ∑ j ∈ Finset.univ.erase i, |G.adjEigenvalues i| * |G.adjEigenvalues j| := by
      calc
        2 * (G.edgeFinset.card : ℝ)
            = |-(2 * (G.edgeFinset.card : ℝ))| := by
                rw [abs_neg, abs_of_nonneg (by positivity)]
        _ = |∑ i : Fin (Fintype.card V),
              ∑ j ∈ Finset.univ.erase i, G.adjEigenvalues i * G.adjEigenvalues j| := by
                rw [hcross]
        _ ≤ ∑ i : Fin (Fintype.card V),
              |∑ j ∈ Finset.univ.erase i, G.adjEigenvalues i * G.adjEigenvalues j| :=
                Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin (Fintype.card V),
              ∑ j ∈ Finset.univ.erase i, |G.adjEigenvalues i * G.adjEigenvalues j| :=
                Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin (Fintype.card V),
              ∑ j ∈ Finset.univ.erase i, |G.adjEigenvalues i| * |G.adjEigenvalues j| := by
                refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                exact abs_mul _ _
    have hE_sq :
        G.energy ^ 2 =
          2 * (G.edgeFinset.card : ℝ) +
            ∑ i : Fin (Fintype.card V),
              ∑ j ∈ Finset.univ.erase i, |G.adjEigenvalues i| * |G.adjEigenvalues j| := by
      rw [energy_def, sq, Finset.sum_mul_sum, ← G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans Finset.sum_add_distrib
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← sq, sq_abs]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hE_sq]
    linarith
  have hlhs_nonneg : 0 ≤ 2 * Real.sqrt (G.edgeFinset.card : ℝ) := by positivity
  nlinarith [sq_nonneg (G.energy - 2 * Real.sqrt (G.edgeFinset.card : ℝ)), G.energy_nonneg]

end ClassicalEnergyBounds

/-! ### 4. Neighbor-Degree Sum and Spectral-Radius Bound -/

section NeighborDegreeBound

variable {V : Type*} [Fintype V]

/-- The **neighbor-degree sum** `s_G(v) = ∑ u ∈ N_G(v), deg_G(u)` of a vertex `v` in a finite
simple graph `G`, counting the number of length-`2` walks starting at `v`. -/
def neighborDegreeSum (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  ∑ u ∈ G.neighborFinset v, G.degree u

/-- Definitional expansion of `SimpleGraph.neighborDegreeSum`. -/
theorem neighborDegreeSum_def (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.neighborDegreeSum v = ∑ u ∈ G.neighborFinset v, G.degree u :=
  rfl

/-- Every vertex in the edgeless graph `⊥` has neighbor-degree sum `0`. -/
@[simp]
theorem neighborDegreeSum_bot [DecidableRel (⊥ : SimpleGraph V).Adj] (v : V) :
    (⊥ : SimpleGraph V).neighborDegreeSum v = 0 := by
  simp [neighborDegreeSum_def]

/-- The maximum neighbor-degree sum `max_{v ∈ V} ∑_{u ~ v} deg_G(u)` of a finite simple graph `G`
(defaulting to `0` on an empty vertex type). -/
def maxNeighborDegreeSum (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.sup G.neighborDegreeSum

/-- Definitional expansion of `SimpleGraph.maxNeighborDegreeSum`. -/
theorem maxNeighborDegreeSum_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.maxNeighborDegreeSum = Finset.univ.sup G.neighborDegreeSum :=
  rfl

/-- The maximum neighbor-degree sum of the edgeless graph `⊥` is `0`. -/
@[simp]
theorem maxNeighborDegreeSum_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).maxNeighborDegreeSum = 0 := by
  simp [maxNeighborDegreeSum_def]

/-- Every vertex's neighbor-degree sum is bounded above by `G.maxNeighborDegreeSum`. -/
theorem neighborDegreeSum_le_maxNeighborDegreeSum (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    G.neighborDegreeSum v ≤ G.maxNeighborDegreeSum :=
  Finset.le_sup (f := G.neighborDegreeSum) (Finset.mem_univ v)

/-- The maximum neighbor-degree sum of `G` vanishes if and only if `G` has no edges. -/
theorem maxNeighborDegreeSum_eq_zero_iff_card_edgeFinset_eq_zero (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.maxNeighborDegreeSum = 0 ↔ G.edgeFinset.card = 0 := by
  rw [maxNeighborDegreeSum_def, ← Nat.bot_eq_zero, Finset.sup_eq_bot_iff, Nat.bot_eq_zero,
    Finset.card_eq_zero, edgeFinset_eq_empty]
  constructor
  · intro h
    ext v u
    simp only [bot_adj, iff_false]
    intro huv
    have hv0 : G.neighborDegreeSum v = 0 := h v (Finset.mem_univ v)
    rw [neighborDegreeSum_def, Finset.sum_eq_zero_iff] at hv0
    have hdeg0 : G.degree u = 0 := hv0 u ((G.mem_neighborFinset v u).mpr huv)
    have hpos : 0 < G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv.symm⟩
    omega
  · rintro rfl v _
    exact neighborDegreeSum_bot v

/-- The maximum neighbor-degree sum of `G` is strictly positive if and only if `G` has at least
one edge. -/
theorem maxNeighborDegreeSum_pos_iff_card_edgeFinset_pos (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 < G.maxNeighborDegreeSum ↔ 0 < G.edgeFinset.card := by
  rw [Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero, not_iff_not]
  exact G.maxNeighborDegreeSum_eq_zero_iff_card_edgeFinset_eq_zero

/-- Over any semiring `R`, the `v`-th row sum of `(G.adjMatrix R) ^ 2` equals the neighbor-degree
sum `G.neighborDegreeSum v`. -/
theorem sum_adjMatrix_sq_apply_eq_neighborDegreeSum [DecidableEq V] (G : SimpleGraph V)
    (R : Type*) [Semiring R] [DecidableRel G.Adj] (v : V) :
    ∑ w : V, ((G.adjMatrix R) ^ 2) v w = (G.neighborDegreeSum v : R) := by
  rw [sq, neighborDegreeSum_def, Nat.cast_sum]
  calc
    ∑ w : V, (G.adjMatrix R * G.adjMatrix R) v w
        = ∑ w : V, ∑ u ∈ G.neighborFinset v, G.adjMatrix R u w := by
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            exact G.adjMatrix_mul_apply (G.adjMatrix R) v w
    _ = ∑ u ∈ G.neighborFinset v, ∑ w : V, G.adjMatrix R u w := Finset.sum_comm
    _ = ∑ u ∈ G.neighborFinset v, (G.degree u : R) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
          simp [adjMatrix_apply, Finset.sum_boole]

/-- **Bhunia–Bera–Paul eigenvalue square bound**: every real adjacency eigenvalue `λᵢ(G)` of a
finite simple graph satisfies `λᵢ(G) ^ 2 ≤ G.maxNeighborDegreeSum`. -/
theorem adjEigenvalues_sq_le_maxNeighborDegreeSum [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : Fin (Fintype.card V)) :
    G.adjEigenvalues i ^ 2 ≤ (G.maxNeighborDegreeSum : ℝ) := by
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  set x : V → ℝ := ⇑(G.isHermitian_adjMatrix_real.eigenvectorBasis (e i))
  have hx_ne : x ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.mpr
      (G.isHermitian_adjMatrix_real.eigenvectorBasis.orthonormal.ne_zero (e i))
  have hmul : (G.adjMatrix ℝ) *ᵥ x = (G.adjEigenvalues i) • x := by
    have h := G.isHermitian_adjMatrix_real.mulVec_eigenvectorBasis (e i)
    rwa [G.isHermitian_adjMatrix_real.eigenvalues_apply_equivOfCardEq, ← adjEigenvalues_def] at h
  have hmul2 : ((G.adjMatrix ℝ) ^ 2) *ᵥ x = (G.adjEigenvalues i ^ 2) • x := by
    rw [sq, ← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_smul, hmul, smul_smul, sq]
  have hnonempty : (Finset.univ : Finset V).Nonempty := by
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hx_ne
    exact ⟨v, Finset.mem_univ v⟩
  obtain ⟨v, -, hv_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset V) (fun u ↦ |x u|) hnonempty
  have hv_pos : 0 < |x v| := by
    obtain ⟨u, hu⟩ := Function.ne_iff.mp hx_ne
    exact (abs_pos.mpr hu).trans_le (hv_max u (Finset.mem_univ u))
  have hA2_nonneg : ∀ w : V, 0 ≤ ((G.adjMatrix ℝ) ^ 2) v w := fun w ↦ by
    rw [sq, G.adjMatrix_mul_apply]
    refine Finset.sum_nonneg fun u _ ↦ ?_
    by_cases hadj : G.Adj u w <;> simp [adjMatrix_apply, hadj]
  have hbound :
      G.adjEigenvalues i ^ 2 * |x v| ≤ (G.neighborDegreeSum v : ℝ) * |x v| := by
    calc
      G.adjEigenvalues i ^ 2 * |x v|
          = |G.adjEigenvalues i ^ 2 * x v| := by
              rw [abs_mul, abs_of_nonneg (sq_nonneg (G.adjEigenvalues i))]
      _ = |(((G.adjMatrix ℝ) ^ 2) *ᵥ x) v| := by
            rw [hmul2, Pi.smul_apply, smul_eq_mul]
      _ = |∑ w : V, ((G.adjMatrix ℝ) ^ 2) v w * x w| := by
            simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ w : V, |((G.adjMatrix ℝ) ^ 2) v w * x w| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ w : V, ((G.adjMatrix ℝ) ^ 2) v w * |x w| := by
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (hA2_nonneg w)]
      _ ≤ ∑ w : V, ((G.adjMatrix ℝ) ^ 2) v w * |x v| :=
            Finset.sum_le_sum fun w _ ↦
              mul_le_mul_of_nonneg_left (hv_max w (Finset.mem_univ w)) (hA2_nonneg w)
      _ = (∑ w : V, ((G.adjMatrix ℝ) ^ 2) v w) * |x v| := (Finset.sum_mul _ _ _).symm
      _ = (G.neighborDegreeSum v : ℝ) * |x v| := by
            rw [G.sum_adjMatrix_sq_apply_eq_neighborDegreeSum ℝ v]
  have hle_v : G.adjEigenvalues i ^ 2 ≤ (G.neighborDegreeSum v : ℝ) :=
    le_of_mul_le_mul_right hbound hv_pos
  exact hle_v.trans (Nat.cast_le.mpr (G.neighborDegreeSum_le_maxNeighborDegreeSum v))

/-- **Bhunia–Bera–Paul spectral-radius upper bound**:
`ρ(G) ≤ √(max_{v ∈ V} ∑_{u ~ v} deg_G(u))`. -/
theorem spectralRadius_le_sqrt_maxNeighborDegreeSum [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.spectralRadius ≤ Real.sqrt (G.maxNeighborDegreeSum : ℝ) := by
  rw [spectralRadius_def]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  exact Real.le_sqrt_of_sq_le
    (by simpa only [sq_abs] using G.adjEigenvalues_sq_le_maxNeighborDegreeSum i)

open scoped Matrix.Norms.L2Operator in
/-- Operator-norm form of the Bhunia–Bera–Paul bound: under `Matrix.Norms.L2Operator`,
`‖G.adjMatrix ℝ‖ ≤ √(G.maxNeighborDegreeSum)`. -/
theorem l2_opNorm_adjMatrix_le_sqrt_maxNeighborDegreeSum [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ‖G.adjMatrix ℝ‖ ≤ Real.sqrt (G.maxNeighborDegreeSum : ℝ) := by
  rw [G.l2_opNorm_adjMatrix_eq_spectralRadius]
  exact G.spectralRadius_le_sqrt_maxNeighborDegreeSum

end NeighborDegreeBound

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- On `K₂ = (⊤ : SimpleGraph (Fin 2))`, the maximum neighbor-degree sum equals `1`, matching
`ρ(K₂)² = 1` with equality in `spectralRadius_le_sqrt_maxNeighborDegreeSum`. -/
theorem maxNeighborDegreeSum_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).maxNeighborDegreeSum = 1 := by
  decide

/-- On `K₂ = (⊤ : SimpleGraph (Fin 2))`, the spectral radius equals `1`, attaining equality in
`spectralRadius_le_sqrt_maxNeighborDegreeSum`. -/
theorem spectralRadius_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).spectralRadius = 1 := by
  have hle : (⊤ : SimpleGraph (Fin 2)).spectralRadius ≤ 1 := by
    simpa only [maxNeighborDegreeSum_top_fin_two, Nat.cast_one, Real.sqrt_one] using
      (⊤ : SimpleGraph (Fin 2)).spectralRadius_le_sqrt_maxNeighborDegreeSum
  have hsum :
      ∑ i : Fin (Fintype.card (Fin 2)), (⊤ : SimpleGraph (Fin 2)).adjEigenvalues i ^ 2 = 2 := by
    rw [(⊤ : SimpleGraph (Fin 2)).sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset]
    have hcard : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
    rw [hcard]
    norm_num
  have hge : 1 ≤ (⊤ : SimpleGraph (Fin 2)).spectralRadius := by
    have h2 :
        (2 : ℝ) ≤ 2 * (⊤ : SimpleGraph (Fin 2)).spectralRadius ^ 2 := by
      calc
        (2 : ℝ) = ∑ i : Fin (Fintype.card (Fin 2)),
            (⊤ : SimpleGraph (Fin 2)).adjEigenvalues i ^ 2 := hsum.symm
        _ ≤ ∑ _i : Fin (Fintype.card (Fin 2)),
              (⊤ : SimpleGraph (Fin 2)).spectralRadius ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              ((⊤ : SimpleGraph (Fin 2)).abs_adjEigenvalues_le_spectralRadius i) 2
        _ = 2 * (⊤ : SimpleGraph (Fin 2)).spectralRadius ^ 2 := by
            simp
    nlinarith [(⊤ : SimpleGraph (Fin 2)).spectralRadius_nonneg]
  exact le_antisymm hle hge

/-- On `K₂ = (⊤ : SimpleGraph (Fin 2))`, the graph energy equals `2`, simultaneously attaining
equality in both McClelland's upper bound `√(2 * 1 * 2) = 2` and the Caporossi–Cvetković–Gutman–
Hansen lower bound `2 * √1 = 2`. -/
theorem energy_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).energy = 2 := by
  have hcard : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
  have hlo : 2 ≤ (⊤ : SimpleGraph (Fin 2)).energy := by
    simpa only [hcard, Nat.cast_one, Real.sqrt_one, mul_one] using
      (⊤ : SimpleGraph (Fin 2)).two_mul_sqrt_card_edgeFinset_le_energy
  have hhi : (⊤ : SimpleGraph (Fin 2)).energy ≤ 2 := by
    have h := (⊤ : SimpleGraph (Fin 2)).energy_le_sqrt_two_mul_card_edgeFinset_mul_card
    rw [hcard, Fintype.card_fin] at h
    have h4 : Real.sqrt (2 * ((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) = 2 := by
      rw [show (2 : ℝ) * ((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) = 2 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    exact h.trans_eq h4
  exact le_antisymm hhi hlo

/-- On the edgeless two-vertex graph `⊥ : SimpleGraph (Fin 2)`, the graph energy is `0`. -/
theorem energy_bot_fin_two : (⊥ : SimpleGraph (Fin 2)).energy = 0 :=
  energy_bot

/-- On the edgeless two-vertex graph `⊥ : SimpleGraph (Fin 2)`, the spectral radius is `0`. -/
theorem spectralRadius_bot_fin_two : (⊥ : SimpleGraph (Fin 2)).spectralRadius = 0 :=
  spectralRadius_bot

/-- On the edgeless two-vertex graph `⊥ : SimpleGraph (Fin 2)`, the maximum neighbor-degree sum
is `0`. -/
theorem maxNeighborDegreeSum_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).maxNeighborDegreeSum = 0 :=
  maxNeighborDegreeSum_bot

end Witnesses

end SimpleGraph
