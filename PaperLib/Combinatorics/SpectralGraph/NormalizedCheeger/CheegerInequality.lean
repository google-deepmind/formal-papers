/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues

/-!
# Complete-Graph Laplacian Spectrum and Algebraic Connectivity

Upstream `TauCeti` (`TauCeti.Combinatorics.WeightedGraph.Cheeger`,
`TauCeti.Combinatorics.WeightedGraph.SpectralGap`, and
`TauCeti.Combinatorics.SimpleGraph.LapMatrix.Normalized`) supersedes the unweighted normalized
Cheeger inequalities (`ν₂(G) ≤ 2 h(G)`, discrete coarea, Chung's lower bounds
`1 - √(1 - h(G)²) ≤ ν₂(G)` and `h(G)² / 2 ≤ ν₂(G)`) and the complete-graph normalized spectral
gap `ν₂(K_V) = |V| / (|V| - 1)` in full weighted-graph generality.

This module retains the complementary complete-graph combinatorial Laplacian spectrum and
algebraic connectivity evaluations over `TauCeti`'s canonical `SimpleGraph.lapEigenvalues` and
`SimpleGraph.algebraicConnectivity` (`TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues`):

- `PaperLib.SimpleGraph.lapEigenvalues_top_of_add_one_lt`: every non-final combinatorial
  Laplacian eigenvalue of the complete graph `⊤` on `V` equals `Fintype.card V`.
- `PaperLib.SimpleGraph.completeGraph_algebraicConnectivity`: `a(K_V) = |V|` for every
  nontrivial finite vertex type `V`.
- `PaperLib.SimpleGraph.completeGraph_algebraicConnectivity_fin_two` and
  `PaperLib.SimpleGraph.completeGraph_algebraicConnectivity_fin_three`: concrete witnesses on
  `K₂` and `K₃`.

## References

- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, vol. 184, Springer, 1998,
  DOI 10.1007/978-1-4612-0619-4.
- F. R. K. Chung, *Spectral Graph Theory*, CBMS Regional Conference Series in Mathematics,
  vol. 92, AMS, 1997, DOI 10.1090/cbms/092.
- B. Nica, *A Brief Introduction to Spectral Graph Theory*, EMS Textbooks in Mathematics,
  EMS Press, 2018, DOI 10.4171/188.
* M. Rajesh Kannan, Rahul Roy, *On the $l_\infty$-analog of Algebraic Connectivity*,
  arXiv:2507.22015 (2025) (source licensed under CC BY 4.0).
-/

public section

open Matrix

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Complete-Graph Combinatorial Laplacian Eigenvalues and Algebraic Connectivity -/

section CompleteGraphs

/-- Every non-final combinatorial Laplacian eigenvalue of the complete graph `⊤` on a finite
vertex type `V` equals `Fintype.card V`. -/
theorem lapEigenvalues_top_of_add_one_lt {V : Type*} [Fintype V] [DecidableEq V]
    {i : Fin (Fintype.card V)} (hi : i.val + 1 < Fintype.card V) :
    (⊤ : SimpleGraph V).lapEigenvalues i = Fintype.card V := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hcc : Fintype.card (⊤ : SimpleGraph V).ConnectedComponent = 1 := by
    rw [← Nat.card_eq_fintype_card, SimpleGraph.card_connectedComponent_eq_one_iff]
    exact connected_top
  have hpos : 0 < (⊤ : SimpleGraph V).lapEigenvalues i :=
    ((⊤ : SimpleGraph V).lapEigenvalues_pos_iff i).mpr (by omega)
  let hH := (⊤ : SimpleGraph V).isHermitian_lapMatrix (R := ℝ)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let u : V → ℝ := ⇑(hH.eigenvectorBasis (e i))
  have hu_ne : u ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.mpr (hH.eigenvectorBasis.orthonormal.ne_zero (e i))
  have hu_eig :
      (⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ u = (⊤ : SimpleGraph V).lapEigenvalues i • u := by
    have h := hH.mulVec_eigenvectorBasis (e i)
    simp only [Matrix.IsHermitian.eigenvalues, e, Equiv.symm_apply_apply] at h
    rwa [← SimpleGraph.lapEigenvalues_def] at h
  have hu_sum : ∑ v : V, u v = 0 := by
    have hL1 : (⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ (1 : V → ℝ) = 0 := by
      rw [SimpleGraph.lapMatrix_top, Matrix.sub_mulVec, Matrix.natCast_mulVec]
      ext v
      simp [Matrix.mulVec, dotProduct]
    have h1 : (1 : V → ℝ) ⬝ᵥ ((⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ u) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        ((⊤ : SimpleGraph V).isSymm_lapMatrix (R := ℝ)).eq, hL1, zero_dotProduct]
    rw [hu_eig, dotProduct_smul, smul_eq_mul] at h1
    have h1u : (1 : V → ℝ) ⬝ᵥ u = ∑ v : V, u v := by simp [dotProduct]
    rw [h1u] at h1
    exact (mul_eq_zero.mp h1).resolve_left hpos.ne'
  have htop_mul : (⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ u = (Fintype.card V : ℝ) • u := by
    rw [SimpleGraph.lapMatrix_top, Matrix.sub_mulVec, Matrix.natCast_mulVec]
    have hJ : (Matrix.of (1 : V → V → ℝ)) *ᵥ u = 0 := by
      ext v
      simpa [Matrix.mulVec, dotProduct] using hu_sum
    rw [hJ, sub_zero]
  have hsmul : (⊤ : SimpleGraph V).lapEigenvalues i • u = (Fintype.card V : ℝ) • u :=
    hu_eig.symm.trans htop_mul
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hu_ne
  have hv_eq := congrFun hsmul v
  simp only [Pi.smul_apply, smul_eq_mul] at hv_eq
  exact mul_right_cancel₀ hv hv_eq

/-- The algebraic connectivity (Fiedler value) of the complete graph `⊤` on a nontrivial finite
vertex set `V` equals `Fintype.card V`. -/
theorem completeGraph_algebraicConnectivity {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] :
    (⊤ : SimpleGraph V).algebraicConnectivity = Fintype.card V := by
  have hV : 2 ≤ Fintype.card V := Fintype.one_lt_card
  rw [SimpleGraph.algebraicConnectivity_of_two_le (⊤ : SimpleGraph V) hV]
  exact lapEigenvalues_top_of_add_one_lt (by dsimp; omega)

/-- On `Fin 2`, the complete graph `K₂` has algebraic connectivity `2`. -/
theorem completeGraph_algebraicConnectivity_fin_two :
    (⊤ : SimpleGraph (Fin 2)).algebraicConnectivity = 2 := by
  simpa using completeGraph_algebraicConnectivity (V := Fin 2)

/-- On `Fin 3`, the complete graph `K₃` has algebraic connectivity `3`. -/
theorem completeGraph_algebraicConnectivity_fin_three :
    (⊤ : SimpleGraph (Fin 3)).algebraicConnectivity = 3 := by
  simpa using completeGraph_algebraicConnectivity (V := Fin 3)

end CompleteGraphs

end PaperLib.SimpleGraph
