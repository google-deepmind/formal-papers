module

public import PaperLib.Combinatorics.SpectralGraph.LaplacianEnergyLike.Spectrum
public import PaperLib.Combinatorics.SpectralGraph.GeneralizedCospectral

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Ascending Laplacian Eigenvalues and Laplacian Cospectrality

This module develops the ascending real combinatorial Laplacian eigenvalue ordering
`SimpleGraph.lapEigenvaluesAsc` ($0 = \mu_0(G) \le \mu_1(G) \le \cdots \le \mu_{|V|-1}(G)$),
determinant and characteristic polynomial product factorizations for adjacency and combinatorial
Laplacian matrices, the Laplacian spectrum multiset `SimpleGraph.lapSpectrumMultiset`, and the
Laplacian cospectrality relation `SimpleGraph.AreLapCospectral` together with its basic spectral
invariants and equivalence with adjacency cospectrality on regular graphs (see e.g.
Cvetković–Rowlinson–Simić, *An Introduction to the Theory of Graph Spectra*, 2009;
Brouwer–Haemers, *Spectra of Graphs*, 2012).

## Main declarations

- **Ascending Laplacian eigenvalues and factorizations**:
  `SimpleGraph.lapEigenvaluesAsc`, `SimpleGraph.lapEigenvaluesAsc_def`,
  `SimpleGraph.lapEigenvaluesAsc_apply`, `SimpleGraph.lapEigenvaluesAsc_monotone`,
  `SimpleGraph.lapEigenvaluesAsc_nonneg`, `SimpleGraph.lapEigenvaluesAsc_zero_eq_zero`,
  `SimpleGraph.IsRegularOfDegree.lapEigenvaluesAsc_eq_sub_adjEigenvalues`,
  `SimpleGraph.det_sub_adjMatrix_eq_prod`,
  `SimpleGraph.IsRegularOfDegree.det_sub_adjMatrix_eq_mul_prod_tail`,
  `SimpleGraph.charpoly_lapMatrix_real_eq_prod`, `SimpleGraph.det_sub_lapMatrix_eq_prod`,
  `SimpleGraph.det_sub_lapMatrix_eq_mul_prod_tail`.
- **Laplacian spectrum multiset and cospectrality**:
  `SimpleGraph.lapSpectrumMultiset`, `SimpleGraph.lapSpectrumMultiset_def`,
  `SimpleGraph.lapSpectrumMultiset_eq_map_lapEigenvaluesAsc`,
  `SimpleGraph.card_lapSpectrumMultiset`, `SimpleGraph.AreLapCospectral`,
  `SimpleGraph.areLapCospectral_def`, `SimpleGraph.AreLapCospectral.refl`,
  `SimpleGraph.AreLapCospectral.symm`, `SimpleGraph.AreLapCospectral.trans`,
  `SimpleGraph.Iso.areLapCospectral`, `SimpleGraph.areLapCospectral_iff_lapSpectrumMultiset_eq`,
  `SimpleGraph.AreLapCospectral.card_eq`, `SimpleGraph.AreLapCospectral.card_edgeFinset_eq`,
  `SimpleGraph.AreLapCospectral.regDegree_eq`, `SimpleGraph.AreCospectral.regDegree_eq`,
  `SimpleGraph.IsRegularOfDegree.areCospectral_iff_areLapCospectral`.
- **Concrete spectral witnesses**:
  `SimpleGraph.areLapCospectral_cycleGraph_four_completeBipartiteGraph_two_two`,
  `SimpleGraph.not_areLapCospectral_completeBipartiteGraph_one_four_cycleGraph_four_sum_bot`,
  `SimpleGraph.charpoly_lapMatrix_top_fin_three`,
  `SimpleGraph.lapSpectrumMultiset_top_fin_three`,
  `SimpleGraph.lapEigenvaluesAsc_top_fin_three_zero`,
  `SimpleGraph.lapEigenvaluesAsc_top_fin_three_one`,
  `SimpleGraph.lapEigenvaluesAsc_top_fin_three_two`.

## References

* Indranil Mukherjee, Suvra Kanti Chakraborty, Arpita Das, *Spectra of T-vertex and T-edge
  neighbourhood corona of Two Graphs*, arXiv:2509.12342 (2025) (source licensed under CC BY
  4.0).
-/

public section

open scoped Matrix Polynomial

namespace SimpleGraph

private lemma matrix_scalar_eq_smul_one {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (x : R) :
    Matrix.scalar n x = x • (1 : Matrix n n R) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

section LapEigenvaluesAsc

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The real combinatorial Laplacian eigenvalues $0 = \mu_0(G) \le \mu_1(G) \le \dots \le
\mu_{|V|-1}(G)$ of a finite simple graph `G`, indexed in ascending (nondecreasing) order by
`Fin (Fintype.card V)`. -/
noncomputable def lapEigenvaluesAsc (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fin (Fintype.card V) → ℝ :=
  fun i ↦ PaperLib.SimpleGraph.lapMatrixEigenvalues G i.rev

/-- Definitional expansion of `SimpleGraph.lapEigenvaluesAsc`. -/
theorem lapEigenvaluesAsc_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lapEigenvaluesAsc = fun i ↦ PaperLib.SimpleGraph.lapMatrixEigenvalues G i.rev := by
  rfl

/-- Pointwise evaluation of `SimpleGraph.lapEigenvaluesAsc`. -/
@[simp, grind =]
theorem lapEigenvaluesAsc_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    G.lapEigenvaluesAsc i = PaperLib.SimpleGraph.lapMatrixEigenvalues G i.rev := by
  rfl

/-- The ascending Laplacian eigenvalue tuple `G.lapEigenvaluesAsc` is monotone. -/
theorem lapEigenvaluesAsc_monotone (G : SimpleGraph V) [DecidableRel G.Adj] :
    Monotone G.lapEigenvaluesAsc :=
  fun _ _ hij ↦
    PaperLib.SimpleGraph.lapMatrixEigenvalues_antitone G (Fin.rev_le_rev.mpr hij)

/-- Every entry of `G.lapEigenvaluesAsc` is nonnegative. -/
theorem lapEigenvaluesAsc_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    0 ≤ G.lapEigenvaluesAsc i :=
  PaperLib.SimpleGraph.lapMatrixEigenvalues_nonneg G i.rev

/-- On any nonempty finite vertex type, the smallest Laplacian eigenvalue
`G.lapEigenvaluesAsc ⟨0, Fintype.card_pos⟩` equals `0`. -/
theorem lapEigenvaluesAsc_zero_eq_zero [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lapEigenvaluesAsc ⟨0, Fintype.card_pos⟩ = 0 := by
  rw [lapEigenvaluesAsc_apply]
  convert PaperLib.SimpleGraph.last_lapEigenvalue_eq_zero G using 2
  ext
  simp

/-- For an `r`-regular finite simple graph `G`, the `i`-th smallest Laplacian eigenvalue equals
`r` minus the `i`-th largest adjacency eigenvalue: `μᵢ(G) = r - λᵢ(G)`. -/
theorem IsRegularOfDegree.lapEigenvaluesAsc_eq_sub_adjEigenvalues {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) (i : Fin (Fintype.card V)) :
    G.lapEigenvaluesAsc i = (r : ℝ) - G.adjEigenvalues i := by
  rw [lapEigenvaluesAsc_apply,
    PaperLib.SimpleGraph.IsRegularOfDegree.lapMatrixEigenvalues_eq_sub_adjEigenvalues_rev hG,
    Fin.rev_rev]

/-- Determinant factorization `det (x • 1 - A(G)) = ∏ i, (x - λᵢ(G))` over `ℝ`. -/
theorem det_sub_adjMatrix_eq_prod (G : SimpleGraph V) [DecidableRel G.Adj] (x : ℝ) :
    (x • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).det =
      ∏ i : Fin (Fintype.card V), (x - G.adjEigenvalues i) := by
  rw [← matrix_scalar_eq_smul_one, ← Matrix.eval_charpoly, G.charpoly_adjMatrix_real_eq_prod,
    Polynomial.eval_prod]
  simp

/-- For an `r`-regular finite simple graph on a nonempty vertex type, splitting off the trivial
eigenvalue `λ₀(G) = r` gives `det (x • 1 - A(G)) = (x - r) * ∏ j, (x - λ_{j+1}(G))`. -/
theorem IsRegularOfDegree.det_sub_adjMatrix_eq_mul_prod_tail [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) (x : ℝ) :
    (x • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).det =
      (x - (r : ℝ)) *
        ∏ j : Fin (Fintype.card V - 1), (x - G.adjEigenvalues ⟨j.val + 1, by omega⟩) := by
  have hm : Fintype.card V - 1 + 1 = Fintype.card V := Nat.sub_add_cancel Fintype.card_pos
  rw [G.det_sub_adjMatrix_eq_prod, ← Equiv.prod_comp (finCongr hm), Fin.prod_univ_succ]
  have h0 : G.adjEigenvalues (finCongr hm 0) = (r : ℝ) := by
    rw [show finCongr hm 0 = ⟨0, Fintype.card_pos⟩ from Fin.ext rfl]
    have hsub := hG.lapEigenvaluesAsc_eq_sub_adjEigenvalues ⟨0, Fintype.card_pos⟩
    linarith [G.lapEigenvaluesAsc_zero_eq_zero]
  rw [h0]
  congr 1

/-- Monic linear factorization of `(G.lapMatrix ℝ).charpoly` over `ℝ` in terms of
`G.lapEigenvaluesAsc`. -/
theorem charpoly_lapMatrix_real_eq_prod (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).charpoly =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (G.lapEigenvaluesAsc i)) := by
  let hH := G.isHermitian_lapMatrix (R := ℝ)
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  rw [hH.charpoly_eq]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  have h1 :
      (∏ v : V, (Polynomial.X - Polynomial.C (hH.eigenvalues v))) =
        ∏ k : Fin (Fintype.card V),
          (Polynomial.X - Polynomial.C (PaperLib.SimpleGraph.lapMatrixEigenvalues G k)) :=
    Fintype.prod_equiv e.symm _ _ fun v ↦ by
      simp [PaperLib.SimpleGraph.lapMatrixEigenvalues_def, Matrix.IsHermitian.eigenvalues, e]
  rw [h1]
  exact Fintype.prod_equiv Fin.revPerm _ _ fun i ↦ by simp

/-- Determinant factorization `det (x • 1 - L(G)) = ∏ i, (x - μᵢ(G))` over `ℝ`. -/
theorem det_sub_lapMatrix_eq_prod (G : SimpleGraph V) [DecidableRel G.Adj] (x : ℝ) :
    (x • (1 : Matrix V V ℝ) - G.lapMatrix ℝ).det =
      ∏ i : Fin (Fintype.card V), (x - G.lapEigenvaluesAsc i) := by
  rw [← matrix_scalar_eq_smul_one, ← Matrix.eval_charpoly, G.charpoly_lapMatrix_real_eq_prod,
    Polynomial.eval_prod]
  simp

/-- On a nonempty finite vertex type, splitting off `μ₀(G) = 0` yields
`det (x • 1 - L(G)) = x * ∏ j, (x - μ_{j+1}(G))`. -/
theorem det_sub_lapMatrix_eq_mul_prod_tail [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : ℝ) :
    (x • (1 : Matrix V V ℝ) - G.lapMatrix ℝ).det =
      x * ∏ j : Fin (Fintype.card V - 1), (x - G.lapEigenvaluesAsc ⟨j.val + 1, by omega⟩) := by
  have hm : Fintype.card V - 1 + 1 = Fintype.card V := Nat.sub_add_cancel Fintype.card_pos
  rw [G.det_sub_lapMatrix_eq_prod, ← Equiv.prod_comp (finCongr hm), Fin.prod_univ_succ]
  have h0 : G.lapEigenvaluesAsc (finCongr hm 0) = 0 := by
    rw [show finCongr hm 0 = ⟨0, Fintype.card_pos⟩ from Fin.ext rfl]
    exact G.lapEigenvaluesAsc_zero_eq_zero
  rw [h0, sub_zero]
  congr 1

/-- The real combinatorial Laplacian spectrum of a finite simple graph `G`, recorded as the
multiset of real roots of `(G.lapMatrix ℝ).charpoly`. -/
noncomputable def lapSpectrumMultiset (G : SimpleGraph V) [DecidableRel G.Adj] : Multiset ℝ :=
  (G.lapMatrix ℝ).charpoly.roots

/-- Definitional expansion of `SimpleGraph.lapSpectrumMultiset`. -/
theorem lapSpectrumMultiset_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lapSpectrumMultiset = (G.lapMatrix ℝ).charpoly.roots := by
  rfl

/-- `G.lapSpectrumMultiset` coincides with the multiset of entries of `G.lapEigenvaluesAsc`. -/
theorem lapSpectrumMultiset_eq_map_lapEigenvaluesAsc (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lapSpectrumMultiset = Multiset.map G.lapEigenvaluesAsc Finset.univ.val := by
  have hroots :
      (G.lapMatrix ℝ).charpoly.roots =
        Multiset.map (PaperLib.SimpleGraph.lapMatrixEigenvalues G) Finset.univ.val := by
    simpa [PaperLib.SimpleGraph.lapMatrixEigenvalues_def] using
      (G.isHermitian_lapMatrix (R := ℝ)).roots_charpoly_eq_eigenvalues₀
  rw [lapSpectrumMultiset_def, hroots,
    show G.lapEigenvaluesAsc = (PaperLib.SimpleGraph.lapMatrixEigenvalues G) ∘ Fin.revPerm from rfl,
    ← Multiset.map_map, Multiset.map_univ_val_equiv Fin.revPerm]

/-- The cardinality (counting multiplicity) of `G.lapSpectrumMultiset` equals `Fintype.card V`. -/
@[simp, grind =]
theorem card_lapSpectrumMultiset (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lapSpectrumMultiset.card = Fintype.card V := by
  rw [lapSpectrumMultiset_eq_map_lapEigenvaluesAsc, Multiset.card_map]
  simp

end LapEigenvaluesAsc

section LapCospectrality

variable {V W U : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U]

/-- Two finite simple graphs are **Laplacian cospectral** ($L$-cospectral) if their real
combinatorial Laplacian characteristic polynomials coincide. -/
def AreLapCospectral (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] : Prop :=
  (G.lapMatrix ℝ).charpoly = (H.lapMatrix ℝ).charpoly

/-- Definitional expansion of `SimpleGraph.AreLapCospectral`. -/
theorem areLapCospectral_def (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] :
    G.AreLapCospectral H ↔ (G.lapMatrix ℝ).charpoly = (H.lapMatrix ℝ).charpoly :=
  Iff.rfl

/-- Reflexivity of `SimpleGraph.AreLapCospectral`. -/
theorem AreLapCospectral.refl (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.AreLapCospectral G := by
  rw [areLapCospectral_def]

/-- Symmetry of `SimpleGraph.AreLapCospectral`. -/
@[symm]
theorem AreLapCospectral.symm {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (h : G.AreLapCospectral H) : H.AreLapCospectral G := by
  rw [areLapCospectral_def] at h ⊢
  exact h.symm

/-- Transitivity of `SimpleGraph.AreLapCospectral`. -/
@[trans]
theorem AreLapCospectral.trans {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel K.Adj]
    (hGH : G.AreLapCospectral H) (hHK : H.AreLapCospectral K) : G.AreLapCospectral K := by
  rw [areLapCospectral_def] at hGH hHK ⊢
  exact hGH.trans hHK

/-- Isomorphic finite simple graphs are Laplacian cospectral. -/
theorem Iso.areLapCospectral {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) : G.AreLapCospectral H := by
  have hmat : Matrix.reindex e.toEquiv e.toEquiv (G.lapMatrix ℝ) = H.lapMatrix ℝ := by
    refine Matrix.ext fun u v ↦ ?_
    simp only [Matrix.reindex_apply, Matrix.sub_apply, SimpleGraph.lapMatrix,
      SimpleGraph.degMatrix, Matrix.diagonal_apply, Matrix.submatrix_apply,
      SimpleGraph.adjMatrix_apply]
    by_cases huv : u = v
    · subst huv
      have hdeg : G.degree (e.toEquiv.symm u) = H.degree u := e.symm.degree_eq u
      simp [SimpleGraph.irrefl, hdeg]
    · have hne : e.toEquiv.symm u ≠ e.toEquiv.symm v := e.toEquiv.symm.injective.ne huv
      have hadj : G.Adj (e.toEquiv.symm u) (e.toEquiv.symm v) ↔ H.Adj u v := e.symm.map_adj_iff
      simp [hne, huv, hadj]
  rw [areLapCospectral_def, ← hmat, Matrix.charpoly_reindex]

/-- Two finite simple graphs are Laplacian cospectral if and only if their real Laplacian spectrum
multisets coincide. -/
theorem areLapCospectral_iff_lapSpectrumMultiset_eq (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    G.AreLapCospectral H ↔ G.lapSpectrumMultiset = H.lapSpectrumMultiset := by
  refine ⟨fun h ↦ by rw [lapSpectrumMultiset_def, lapSpectrumMultiset_def, h], fun h ↦ ?_⟩
  rw [areLapCospectral_def]
  calc
    (G.lapMatrix ℝ).charpoly
        = (G.lapSpectrumMultiset.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod := by
          rw [G.charpoly_lapMatrix_real_eq_prod, G.lapSpectrumMultiset_eq_map_lapEigenvaluesAsc,
            Multiset.map_map]
          rfl
    _ = (H.lapSpectrumMultiset.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod := by rw [h]
    _ = (H.lapMatrix ℝ).charpoly := by
          rw [H.charpoly_lapMatrix_real_eq_prod, H.lapSpectrumMultiset_eq_map_lapEigenvaluesAsc,
            Multiset.map_map]
          rfl

/-- Laplacian-cospectral finite simple graphs have the same number of vertices. -/
theorem AreLapCospectral.card_eq {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (h : G.AreLapCospectral H) : Fintype.card V = Fintype.card W := by
  simpa [Matrix.charpoly_natDegree_eq_dim] using
    congrArg Polynomial.natDegree ((areLapCospectral_def G H).mp h)

/-- Laplacian-cospectral finite simple graphs have the same number of edges. -/
theorem AreLapCospectral.card_edgeFinset_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.AreLapCospectral H) :
    G.edgeFinset.card = H.edgeFinset.card := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have hW : IsEmpty W :=
      Fintype.card_eq_zero_iff.mp (h.card_eq.symm.trans Fintype.card_eq_zero)
    simp [Finset.eq_empty_of_isEmpty G.edgeFinset, Finset.eq_empty_of_isEmpty H.edgeFinset]
  · have hW : Nonempty W := Fintype.card_pos_iff.mp (h.card_eq ▸ Fintype.card_pos)
    have htr : (G.lapMatrix ℝ).trace = (H.lapMatrix ℝ).trace := by
      rw [Matrix.trace_eq_neg_charpoly_coeff, Matrix.trace_eq_neg_charpoly_coeff,
        (areLapCospectral_def G H).mp h, h.card_eq]
    rw [PaperLib.SimpleGraph.trace_lapMatrix_real_eq_two_mul_card_edgeFinset G,
      PaperLib.SimpleGraph.trace_lapMatrix_real_eq_two_mul_card_edgeFinset H] at htr
    exact Nat.cast_injective (R := ℝ) (by linarith)

/-- If two regular graphs on nonempty vertex types are Laplacian cospectral, their regularity
degrees are equal. -/
theorem AreLapCospectral.regDegree_eq [Nonempty V] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {r₁ r₂ : ℕ}
    (hG : G.IsRegularOfDegree r₁) (hH : H.IsRegularOfDegree r₂) (h : G.AreLapCospectral H) :
    r₁ = r₂ := by
  have h1 : Fintype.card V * r₁ = 2 * G.edgeFinset.card := by
    simpa [hG.degree_eq] using G.sum_degrees_eq_twice_card_edges
  have h2 : Fintype.card W * r₂ = 2 * H.edgeFinset.card := by
    simpa [hH.degree_eq] using H.sum_degrees_eq_twice_card_edges
  rw [← h.card_eq, ← h.card_edgeFinset_eq, ← h1] at h2
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos h2.symm

/-- If two regular graphs on nonempty vertex types are adjacency cospectral, their regularity
degrees are equal. -/
theorem AreCospectral.regDegree_eq [Nonempty V] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {r₁ r₂ : ℕ}
    (hG : G.IsRegularOfDegree r₁) (hH : H.IsRegularOfDegree r₂) (h : G.AreCospectral H) :
    r₁ = r₂ := by
  have h1 : Fintype.card V * r₁ = 2 * G.edgeFinset.card := by
    simpa [hG.degree_eq] using G.sum_degrees_eq_twice_card_edges
  have h2 : Fintype.card W * r₂ = 2 * H.edgeFinset.card := by
    simpa [hH.degree_eq] using H.sum_degrees_eq_twice_card_edges
  rw [← h.card_eq, ← h.card_edgeFinset_eq, ← h1] at h2
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos h2.symm

private lemma isRegularOfDegree_charpoly_lapMatrix_eq {X : Type*} [Fintype X] [DecidableEq X]
    {K : SimpleGraph X} [DecidableRel K.Adj] {r : ℕ} (hK : K.IsRegularOfDegree r) :
    (K.lapMatrix ℝ).charpoly =
      (-1 : ℝ[X]) ^ Fintype.card X *
        ((K.adjMatrix ℝ).charpoly).comp (Polynomial.C (r : ℝ) - Polynomial.X) := by
  refine Polynomial.funext fun x ↦ ?_
  rw [Matrix.eval_charpoly, matrix_scalar_eq_smul_one, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_X, Matrix.eval_charpoly, matrix_scalar_eq_smul_one]
  have hmat :
      x • (1 : Matrix X X ℝ) - K.lapMatrix ℝ =
        -(((r : ℝ) - x) • (1 : Matrix X X ℝ) - K.adjMatrix ℝ) := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hK u]
    · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, huv]
  rw [hmat, Matrix.det_neg]

private lemma isRegularOfDegree_charpoly_adjMatrix_eq {X : Type*} [Fintype X] [DecidableEq X]
    {K : SimpleGraph X} [DecidableRel K.Adj] {r : ℕ} (hK : K.IsRegularOfDegree r) :
    (K.adjMatrix ℝ).charpoly =
      (-1 : ℝ[X]) ^ Fintype.card X *
        ((K.lapMatrix ℝ).charpoly).comp (Polynomial.C (r : ℝ) - Polynomial.X) := by
  refine Polynomial.funext fun x ↦ ?_
  rw [Matrix.eval_charpoly, matrix_scalar_eq_smul_one, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_X, Matrix.eval_charpoly, matrix_scalar_eq_smul_one]
  have hmat :
      x • (1 : Matrix X X ℝ) - K.adjMatrix ℝ =
        -(((r : ℝ) - x) • (1 : Matrix X X ℝ) - K.lapMatrix ℝ) := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hK u]
    · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, huv]
  rw [hmat, Matrix.det_neg]

/-- Two regular finite simple graphs are adjacency cospectral if and only if they are Laplacian
cospectral. -/
theorem IsRegularOfDegree.areCospectral_iff_areLapCospectral {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] {r₁ r₂ : ℕ}
    (hG : G.IsRegularOfDegree r₁) (hH : H.IsRegularOfDegree r₂) :
    G.AreCospectral H ↔ G.AreLapCospectral H := by
  rcases isEmpty_or_nonempty V with hV | hV
  · constructor
    · intro h
      have hW : IsEmpty W :=
        Fintype.card_eq_zero_iff.mp (h.card_eq.symm.trans Fintype.card_eq_zero)
      rw [areLapCospectral_def, Matrix.charpoly_isEmpty, Matrix.charpoly_isEmpty]
    · intro h
      have hW : IsEmpty W :=
        Fintype.card_eq_zero_iff.mp (h.card_eq.symm.trans Fintype.card_eq_zero)
      rw [areCospectral_def, Matrix.charpoly_isEmpty, Matrix.charpoly_isEmpty]
  · constructor
    · intro h
      have hr : r₁ = r₂ := h.regDegree_eq hG hH
      rw [areLapCospectral_def, isRegularOfDegree_charpoly_lapMatrix_eq hG,
        isRegularOfDegree_charpoly_lapMatrix_eq hH, h.card_eq, hr, (areCospectral_def G H).mp h]
    · intro h
      have hr : r₁ = r₂ := h.regDegree_eq hG hH
      rw [areCospectral_def, isRegularOfDegree_charpoly_adjMatrix_eq hG,
        isRegularOfDegree_charpoly_adjMatrix_eq hH, h.card_eq, hr,
        (areLapCospectral_def G H).mp h]

end LapCospectrality

section Witnesses

private def cycleFourIsoCompleteBipartiteTwoTwo :
    cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2) where
  toEquiv :=
    { toFun := fun | 0 => .inl 0 | 1 => .inr 0 | 2 => .inl 1 | 3 => .inr 1
      invFun := fun | .inl 0 => 0 | .inr 0 => 1 | .inl 1 => 2 | .inr 1 => 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := by rintro (i | i) <;> fin_cases i <;> rfl }
  map_rel_iff' := by intro a b; fin_cases a <;> fin_cases b <;> decide

/-- The `4`-cycle `C_4` and the complete bipartite graph `K_{2,2}` are Laplacian cospectral. -/
theorem areLapCospectral_cycleGraph_four_completeBipartiteGraph_two_two :
    (cycleGraph 4).AreLapCospectral (completeBipartiteGraph (Fin 2) (Fin 2)) :=
  cycleFourIsoCompleteBipartiteTwoTwo.areLapCospectral

/-- Although `K_{1,4}` and `C_4 ⊕g K_1` are adjacency cospectral, they are not Laplacian
cospectral (demonstrating that regularity cannot be omitted from
`IsRegularOfDegree.areCospectral_iff_areLapCospectral`). -/
theorem not_areLapCospectral_completeBipartiteGraph_one_four_cycleGraph_four_sum_bot :
    ¬ (completeBipartiteGraph (Fin 1) (Fin 4)).AreLapCospectral
      (cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))) := by
  intro h
  have heval := congrArg (Polynomial.eval (1 : ℝ)) ((areLapCospectral_def _ _).mp h)
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly, matrix_scalar_eq_smul_one,
    matrix_scalar_eq_smul_one] at heval
  have hlhs :
      ((1 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 4) (Fin 1 ⊕ Fin 4) ℝ) -
        (completeBipartiteGraph (Fin 1) (Fin 4)).lapMatrix ℝ).det = 0 := by
    refine Matrix.det_zero_of_row_eq (by simp : (Sum.inr (0 : Fin 4) : Fin 1 ⊕ Fin 4) ≠ .inr 1) ?_
    have hdeg (k : Fin 4) : (completeBipartiteGraph (Fin 1) (Fin 4)).degree (.inr k) = 1 := by
      fin_cases k <;> decide
    ext j
    rcases j with j | j
    · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
    · fin_cases j <;> simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hdeg]
  have hrhs_mat :
      (1 : ℝ) • (1 : Matrix (Fin 4 ⊕ Fin 1) (Fin 4 ⊕ Fin 1) ℝ) -
        (cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))).lapMatrix ℝ =
      Matrix.fromBlocks
        ((1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) - (cycleGraph 4).lapMatrix ℝ)
        0 0 ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    ext (i | i) (j | j)
    · by_cases hij : i = j
      · subst hij
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.diagonal_apply, ↓reduceIte,
          SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, sub_zero, mul_one,
          Matrix.fromBlocks_apply₁₁]
        congr 2
        simp only [SimpleGraph.degree, SimpleGraph.neighborFinset_def, Set.toFinset_card]
        let e : (cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))).neighborSet (.inl i) ≃
            (cycleGraph 4).neighborSet i :=
          { toFun := fun ⟨w, hw⟩ ↦ match w with
              | .inl x => ⟨x, by simpa using hw⟩
              | .inr _ => False.elim (by simp at hw)
            invFun := fun ⟨x, hx⟩ ↦ ⟨.inl x, by simpa using hx⟩
            left_inv := fun ⟨w, hw⟩ ↦ match w with
              | .inl _ => rfl
              | .inr _ => False.elim (by simp at hw)
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        convert Fintype.card_congr e
      · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hij]
    · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
    · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
    · obtain rfl := Fin.eq_zero i
      obtain rfl := Fin.eq_zero j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.diagonal_apply, ↓reduceIte,
        SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, sub_zero, mul_one,
        Matrix.fromBlocks_apply₂₂]
      have h0 : ∀ inst,
          @SimpleGraph.degree _ (cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))) (.inr 0) inst = 0 :=
        fun _ ↦ by
          rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          rintro (x | x) hx <;> simp [mem_neighborFinset] at hx
      rw [h0]; norm_num
  have hc4 :
      ((1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) - (cycleGraph 4).lapMatrix ℝ).det = -3 := by
    have hd (k : Fin 4) : (cycleGraph 4).degree k = 2 := by fin_cases k <;> decide
    have h1 : (-3 : Fin 4) = 1 := by decide
    have h2 : (-2 : Fin 4) ≠ 1 := by decide
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.diagonal_apply,
      SimpleGraph.adjMatrix_apply, Matrix.det_fin_three, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.succAbove, hd]
    norm_num [cycleGraph_adj, h1, h2]
    simp [h1]
    norm_num
  rw [hlhs, hrhs_mat, Matrix.det_fromBlocks_zero₁₂, hc4] at heval
  norm_num at heval

/-- Explicit Laplacian characteristic polynomial `X * (X - 3) ^ 2` of the complete graph `K_3`. -/
theorem charpoly_lapMatrix_top_fin_three :
    ((⊤ : SimpleGraph (Fin 3)).lapMatrix ℝ).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C 3) ^ 2 := by
  refine Polynomial.funext fun x ↦ ?_
  rw [Matrix.eval_charpoly, matrix_scalar_eq_smul_one, Matrix.det_fin_three]
  have hd (k : Fin 3) : (⊤ : SimpleGraph (Fin 3)).degree k = 2 := by fin_cases k <;> decide
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply, hd, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  norm_num
  ring

/-- The Laplacian spectrum multiset of `K_3` is `{0, 3, 3}`. -/
theorem lapSpectrumMultiset_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).lapSpectrumMultiset = {0, 3, 3} := by
  rw [lapSpectrumMultiset_def, charpoly_lapMatrix_top_fin_three]
  have hnz : Polynomial.X * (Polynomial.X - Polynomial.C (3 : ℝ)) ^ 2 ≠ 0 :=
    mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero 3))
  rw [Polynomial.roots_mul hnz, Polynomial.roots_X, Polynomial.roots_pow,
    Polynomial.roots_X_sub_C]
  rfl

/-- The smallest ascending Laplacian eigenvalue of `K_3` is `0`. -/
theorem lapEigenvaluesAsc_top_fin_three_zero :
    (⊤ : SimpleGraph (Fin 3)).lapEigenvaluesAsc 0 = 0 :=
  (⊤ : SimpleGraph (Fin 3)).lapEigenvaluesAsc_zero_eq_zero

private lemma lapEigenvaluesAsc_top_fin_three_tail_eq :
    ({(⊤ : SimpleGraph (Fin 3)).lapEigenvaluesAsc 1,
      (⊤ : SimpleGraph (Fin 3)).lapEigenvaluesAsc 2} : Multiset ℝ) = {3, 3} := by
  have hmap := lapSpectrumMultiset_eq_map_lapEigenvaluesAsc (⊤ : SimpleGraph (Fin 3))
  have huniv : (Finset.univ : Finset (Fin (Fintype.card (Fin 3)))).val = 0 ::ₘ 1 ::ₘ 2 ::ₘ 0 := by
    decide
  rw [lapSpectrumMultiset_top_fin_three, huniv, Multiset.map_cons, Multiset.map_cons,
    Multiset.map_cons, Multiset.map_zero, lapEigenvaluesAsc_top_fin_three_zero] at hmap
  simpa using congrArg (Multiset.erase · (0 : ℝ)) hmap.symm

/-- The middle ascending Laplacian eigenvalue of `K_3` is `3`. -/
theorem lapEigenvaluesAsc_top_fin_three_one :
    (⊤ : SimpleGraph (Fin 3)).lapEigenvaluesAsc 1 = 3 := by
  have hmem : (⊤ : SimpleGraph (Fin 3)).lapEigenvaluesAsc 1 ∈ ({3, 3} : Multiset ℝ) := by
    rw [← lapEigenvaluesAsc_top_fin_three_tail_eq]; simp
  simpa using hmem

/-- The largest ascending Laplacian eigenvalue of `K_3` is `3`. -/
theorem lapEigenvaluesAsc_top_fin_three_two :
    (⊤ : SimpleGraph (Fin 3)).lapEigenvaluesAsc 2 = 3 := by
  have hmem : (⊤ : SimpleGraph (Fin 3)).lapEigenvaluesAsc 2 ∈ ({3, 3} : Multiset ℝ) := by
    rw [← lapEigenvaluesAsc_top_fin_three_tail_eq]; simp
  simpa using hmem

end Witnesses

end SimpleGraph
